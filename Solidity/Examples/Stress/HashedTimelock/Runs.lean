import Solidity.Calculus.FunContract
import Solidity.Examples.Stress.HashedTimelock

/-!
# What a run of `HashedTimelock` does to one swap

`box_run` reads a box theorem over the entry snapshot `old` as a fact about a
successful run of the call, from any state. By it, `refund` is a call by the
sender of one open swap whose deadline has passed, and the guardian's calls
change no swap's status. None of them changes a swap's sender, recipient or
deadline. Only these three functions have a theorem here. Runs are
deterministic: the callee of the payment does not call back.
`LifetimeMachine`'s bridge is for calls with no open argument; these have some.
-/

namespace Solidity.Examples.Stress.HashedTimelock.Runs

local instance : InContract := ⟨HashedTimelock⟩
open scoped Scoped

/-- What the calls take: a flag and two words, `id` outermost. No call
here uses the second word. -/
abbrev Params : Ctx := [.val .bool, .val .uint, .val .uint]

/-- A program from `Params` to `Params`. -/
abbrev Call := Prog HashedTimelock Params Params

/-- The program of a formula `[ P ] φ`. -/
def prog {Γ Δ : Ctx} : (φ : Fml HashedTimelock Γ) →
    (match φ with | .modal (Γ₁ := Γ₁) _ _ _ _ => Γ₁ = Δ | _ => False) → Prog HashedTimelock Γ Δ
  | .modal _ P _ _, h => h ▸ P

def refund : Call := prog cdlIn![uint id, uint p, bool b]{ [ refund(id); ] true } rfl
def setPaused : Call := prog cdlIn![uint id, uint p, bool b]{ [ setPaused(b); ] true } rfl
def setGuardian : Call := prog cdlIn![uint id, uint p, bool b]{ [ setGuardian(id); ] true } rfl

/-- **A box theorem over `old`, read on a run**: `φ` holds in the final state,
`old` the storage the run began with. -/
theorem box_run {P : Call} {P' : Prog HashedTimelock (.old :: Params) (.old :: Params)}
    {φ : Fml HashedTimelock (.old :: Params)} {x y z w : Var}
    (h : ⊨ᶠ Fml.all x .uint (.all y .uint (.all z .bool
      (.upd .box (.decl .nil w (.store (.app0 .storage))) (.modal .box P' .nil φ)))))
    (hw : P.wk (.drop .refl) = ⟨_, .drop .refl, P'⟩)
    {σ : State HashedTimelock Params} {o : Out HashedTimelock σ.H Params} (hr : P.run σ = .ok o) :
    holds (o.st.push (t := .old) σ.storage) φ := by
  obtain ⟨st, H, hp, ⟨b, p, id, ⟨⟩⟩, n, bal, tx⟩ := σ
  have h₁ := Upd.afterT.of_lands (h ⟨st, H, hp, (), n, bal, tx⟩ id p b)
    (Upd.lands_decl (Upd.lands_nil _) _ rfl)
  have hw' := Prog.run_wk P (.drop .refl) ⟨st, H, hp, (b, p, id, ()), n, bal, tx⟩
    (Δ := .old :: Params) (st, (b, p, id, ()))
  rw [hw, hr] at hw'
  have hR : Prog.run (⟨st, H, hp, (st, b, p, id, ()), n, bal, tx⟩ :
      State HashedTimelock (.old :: Params)) P' =
    .ok ⟨o.st.lift (.drop .refl) (st, o.st.env), o.ext⟩ := TWkRel.eq_lifted hw'
  change Modality.afterRunTR .box (holds · φ) (Prog.runFrames
    (⟨st, H, hp, (st, b, p, id, ()), n, bal, tx⟩ :
      State HashedTimelock (.old :: Params)) P' .nil) at h₁
  unfold Prog.runFrames at h₁
  rw [hR] at h₁
  exact h₁.1

/-- The term `t` of a formula `t = u` over one word. -/
def lhs : Fml HashedTimelock [.val .uint] → Tm HashedTimelock [.val .uint] (.val .uint)
  | .eq (p := .uint) t _ => t
  | _ => .app0 (.lit ⟨0, rfl⟩)

/-- What the storage `s` holds for the swap `k`, at the member `φ` names. -/
noncomputable def member (φ : Fml HashedTimelock [.val .uint]) (s : Storage HashedTimelock)
    (k : PrimTy.uint.Denote) : Option PrimTy.uint.Denote :=
  (lhs φ).denote (⟨s, [], Heap.empty, (k, ()), [], ⟨0, rfl⟩, {}⟩ :
    State HashedTimelock [.val .uint])

noncomputable abbrev status := member cdlIn![uint k]{ find(storage, swaps[k].status) = 0 }
noncomputable abbrev sender := member cdlIn![uint k]{ find(storage, swaps[k].sender) = 0 }
noncomputable abbrev recipient := member cdlIn![uint k]{ find(storage, swaps[k].recipient) = 0 }
noncomputable abbrev deadline := member cdlIn![uint k]{ find(storage, swaps[k].deadline) = 0 }

/-- Who may settle the swap `k`, and the time that parts them. -/
noncomputable def terms (s : Storage HashedTimelock) (k : PrimTy.uint.Denote) :=
  (sender s k, recipient s k, deadline s k)

/-- The deadline `d` has passed at `now`. -/
def Late (now : PrimTy.uint.Denote) (d : Option PrimTy.uint.Denote) : Prop :=
  ∃ t, d = some t ∧ t.1 ≤ now.1

theorem late_or : ⊨ᶠ dl!{ ¬ block.timestamp < find(storage, swaps[k].deadline) →
    find(storage, swaps[k].deadline) <= block.timestamp } := by sol_auto

/-- A state to read a storage and a transaction in. -/
def look (s : Storage HashedTimelock) (tx : TTx) : State HashedTimelock [] :=
  ⟨s, [], Heap.empty, (), [], ⟨0, rfl⟩, tx⟩

theorem late_of {s : Storage HashedTimelock} {tx : TTx} {k : PrimTy.uint.Denote}
    (h : ¬ holds ((look s tx).push (t := .val .uint) k)
      cdlIn![uint k]{ block.timestamp < find(storage, swaps[k].deadline) }) :
    Late tx.timestamp (deadline s k) := by
  have h := late_or (look s tx) k h
  change Op2.denote _ (.binop .le _) _ _ (deadline s k) (some tx.timestamp) = some true at h
  generalize deadline s k = d at h ⊢
  cases d with
  | none => cases h
  | some t => exact ⟨t, rfl, of_decide_eq_true (p := t.1 ≤ _) (Option.some.inj h)⟩

/-- `Status.Open` and `Status.Refunded`. -/
abbrev opened : Option PrimTy.uint.Denote := some ⟨1, rfl⟩
abbrev refunded : Option PrimTy.uint.Denote := some ⟨3, rfl⟩

theorem refund_step : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage } [ refund(id); ]
    ((find(old, swaps[id].status) = 1 ∧ find(storage, swaps[id].status) = 3 ∧
      msg.sender = find(old, swaps[id].sender) ∧
      ¬ block.timestamp < find(old, swaps[id].deadline)) ∧
      (∀ uint k; (¬ k = id → find(storage, swaps[k].status) = find(old, swaps[k].status)))) } := by
  sol_prove

theorem refund_terms : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage } [ refund(id); ]
    (∀ uint k; (find(storage, swaps[k].sender) = find(old, swaps[k].sender) ∧
      find(storage, swaps[k].recipient) = find(old, swaps[k].recipient) ∧
      find(storage, swaps[k].deadline) = find(old, swaps[k].deadline))) } := by
  sol_prove

theorem setPaused_step : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage }
    [ setPaused(b); ] (∀ uint k; (find(storage, swaps[k].status) = find(old, swaps[k].status) ∧
      find(storage, swaps[k].sender) = find(old, swaps[k].sender) ∧
      find(storage, swaps[k].recipient) = find(old, swaps[k].recipient) ∧
      find(storage, swaps[k].deadline) = find(old, swaps[k].deadline))) } := by
  sol_prove

theorem setGuardian_step : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage }
    [ setGuardian(id); ] (∀ uint k; (find(storage, swaps[k].status) = find(old, swaps[k].status) ∧
      find(storage, swaps[k].sender) = find(old, swaps[k].sender) ∧
      find(storage, swaps[k].recipient) = find(old, swaps[k].recipient) ∧
      find(storage, swaps[k].deadline) = find(old, swaps[k].deadline))) } := by
  sol_prove

variable {σ : State HashedTimelock Params} {o : Out HashedTimelock σ.H Params}

/-- The conjunction the box theorems end in, as an equation of `terms`. -/
theorem terms_eq {s t : Storage HashedTimelock} {k : PrimTy.uint.Denote}
    (h : sender t k = sender s k ∧ recipient t k = recipient s k ∧ deadline t k = deadline s k) :
    terms t k = terms s k := by
  unfold terms; rw [h.1, h.2.1, h.2.2]

/-- A run keeps the transaction, so the final `msg.sender` is the caller. -/
theorem tx_kept {P : Call} (hP : P.withinM .nonpayable = true) (hr : P.run σ = .ok o) :
    o.st.tx = σ.tx :=
  (Prog.run_frameM P hP 0 hr).1.tx

/-- A run that does not write `id` keeps it. -/
theorem id_kept {P : Call} (hP : P.withinM .nonpayable = true) (he : P.ext = .refl)
    (hw : (.val .uint, 2) ∉ P.writesAt 0) (hr : P.run σ = .ok o) :
    o.st.env.2.2.1 = σ.env.2.2.1 := by
  have h := (Prog.run_frameM P hP 0 hr).2 _ (Idx.there (.there .here)) (Nat.zero_le _) hw
  rw [he] at h
  exact h

/-- **`refund` settles at most the swap it names**: any swap `k` keeps its
status, or is the one named and goes from `Open` to `Refunded` in a call by its sender, its deadline
passed. The terms of every swap stay. -/
theorem refund_run (hr : refund.run σ = .ok o) (k : PrimTy.uint.Denote) :
    terms o.st.storage k = terms σ.storage k ∧ (status o.st.storage k = status σ.storage k ∨
      (k = σ.env.2.2.1 ∧ status σ.storage k = opened ∧ status o.st.storage k = refunded ∧
        some σ.tx.msgSender = sender σ.storage k ∧
        Late σ.tx.timestamp (deadline σ.storage k))) := by
  rw [← tx_kept (by decide +kernel) hr, ← id_kept (by decide +kernel) rfl (by decide +kernel) hr]
  refine ⟨terms_eq (box_run refund_terms rfl hr k), ?_⟩
  have h := box_run refund_step rfl hr
  by_cases hk : k = o.st.env.2.2.1
  · subst hk
    exact .inr ⟨rfl, (holds_eq ..).1 h.1.1, (holds_eq ..).1 h.1.2.1, (holds_eq ..).1 h.1.2.2.1,
      late_of h.1.2.2.2⟩
  · exact .inl ((holds_eq ..).1 (h.2 k fun e => hk (Option.some.inj ((holds_eq ..).1 e))))

theorem setPaused_run (hr : setPaused.run σ = .ok o) (k : PrimTy.uint.Denote) :
    terms o.st.storage k = terms σ.storage k ∧ status o.st.storage k = status σ.storage k :=
  have h := box_run setPaused_step rfl hr k
  ⟨terms_eq h.2, (holds_eq ..).1 h.1⟩

theorem setGuardian_run (hr : setGuardian.run σ = .ok o) (k : PrimTy.uint.Denote) :
    terms o.st.storage k = terms σ.storage k ∧ status o.st.storage k = status σ.storage k :=
  have h := box_run setGuardian_step rfl hr k
  ⟨terms_eq h.2, (holds_eq ..).1 h.1⟩

/-- info: 'Solidity.Examples.Stress.HashedTimelock.Runs.refund_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refund_run

end Solidity.Examples.Stress.HashedTimelock.Runs
