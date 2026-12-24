import Solidity.Examples.Benchmark.Defi.ERC4626.Shares
import Solidity.Examples.Benchmark.Defi.PaymentSplitter

/-!
# Payment splitter: the shares and the released payments sum to their totals

`Balanced` says that all entries of `_shares` sum to `_totalShares` and all entries of
`_released` to `_totalReleased` (`equals`, `Calculus/Sum/Spec.lean`), for the contract of
`Examples/Benchmark/Defi/PaymentSplitter.lean`.

* `initial`, `addPayee`: the initial storage satisfies it, `_addPayee` keeps it.
* `release_keeps`: `release` keeps it on every committed run.
* `release_credit`: under the second equality the unchecked credit does not wrap.
  `release_credit_always` needs no equality: the subtraction in `_pendingPayment` is
  checked, so the old entry plus the payment is the word it subtracted from. No store
  makes `release` commit and wrap. `broken` violates the equality and `release` commits
  on it, crediting up to the largest word.
* `release_frame`: `release` changes no other entry of `_released` and none of `_shares`.
* `constructor_keeps`, `constructor_initial`: the constructor's declared body.

**The transfer.** In `Prog.run` it changes `selfBalance` and `net` only, so the storage
after `release` is the one its two writes left. In the callback runs (`ExecP`,
`Semantics/Callback.lean`) with `J.pay` set, the callee may leave any storage in which the
invariant `J` holds. `release_keeps_callbacks` takes `Balanced` as `J`;
`release_frame_callbacks` needs the premise `CalleeFrames`. Both follow from the plain
run because the payment is last (`TailPays`).

`release_obligation` is a different statement and stays unknown.
-/
namespace Solidity.Examples.SumInvariants.PaymentSplitter
open MappingSum Operations
attribute [local semireducible] Path.append Path.index

/-! ## Accounting for any mapping and total -/
section General
variable {C : Contract} {m : MapSlot C} {name : Name} {hp : C.rootType name = some (.prim .uint)}
  {s t : Storage C} {v a : Word}
attribute [local irreducible] bsum
/-- The default storage satisfies the equality, whatever the two names. -/
theorem equals_initial : equals m (.ofRoot name hp) (Storage.init C) := by
  unfold equals; rw [MapSlot.initial]; unfold readWord Storage.find Storage.init
  dsimp only [SRef.ofRoot]; rw [SFields.dflt_get hp]; rfl
/-- A write below one root leaves the words below the others. -/
theorem read_off {T : Ty} {r : SRef C T} {x : SVal T} {q : SRef C (.prim .uint)} (hq : r.root ≠ q.root)
    (hs : s.save r x = some t) : readWord t q = readWord s q := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact hq
/-- An unchecked credit is exact when its integer result is a word. -/
theorem addW_exact {x : Int} (h : compoundT .addW .uint x a.val = some v)
    (h0 : 0 ≤ x) (hb : x + a.val < Semantics.uintBound) : v.val = x + a.val := by
  have h := Accounting.checked (x := (x + a.val) % Semantics.uintBound) h
  have := PrimTy.uint_nonneg a
  rw [h, Int.emod_eq_of_lt (by omega) hb]
/-- Under the equality, a checked increase of the total leaves room for the same
increase of any one entry: the entry is at most the sum. -/
theorem room_of_equals (hi : equals m (.ofRoot name hp) s)
    (hc : compoundT .add .uint (readWord s (.ofRoot name hp)) a.val = some v) (k : Word) :
    readWord s (m.cell k) + a.val < Semantics.uintBound := by
  have hv := Accounting.checked (x := readWord s (.ofRoot name hp) + a.val) hc
  have := m.le_sum s k; have := (word_bounds v).2; unfold equals at hi; omega
end General

/-! ## Continuation rules for guards, reads, pushes, calls and loops -/
section Rules
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {R : State C Γ → Prop}
/-- Weaken what holds after a step. -/
theorem weaken {P : TStep C Γ Δ} {Q S : State C Δ → Prop} (h : After σ P Q)
    (w : ∀ t, Q t → S t) : After σ P S := fun o hr => w _ (h o hr)
/-- Keep what a guard tested. -/
theorem guarded {c : Val C Γ .bool} (h : c.evalT σ = .ok true → R σ) : After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  cases v with
  | true => cases hr; exact h hv
  | false => cases hr
/-- Keep the value a local assignment evaluated. -/
theorem assignLocal {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p}
    (h : ∀ v, e.evalT σ = .ok v → R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- `i++` on a local changes only that local. -/
theorem counted {p : PrimTy} {op : IncDec} {i : Idx Γ (.val p)}
    (h : ∀ v, R (σ.setLocal i v)) : After σ (TRun.incDec op (.local i)) R := by
  intro o hr; obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, _, he⟩ := tbind_ok_inv hx; cases he; exact h v
/-- Keep the value a storage assignment evaluated. -/
theorem assignValue {p : PrimTy} {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} {e : Val C Γ p}
    (hl : l.resolveT σ = .ok r)
    (h : ∀ v t, e.evalT σ = .ok v → σ.storage.save r (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he
  obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h v t hv (TRes.ofOpt_ok ht)
/-- A push is one save at the array. -/
theorem pushed {E : Ty} {b : SPath C Γ (.array E)} {e : Option (Src C Γ E)} {r : SRef C (.array E)}
    (hb : b.resolveT σ = .ok r) (h : ∀ x t, σ.storage.save r x = some t → R (σ.withStorage t)) :
    After σ (TRun.push b e) R := by
  intro o hr; obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hb] at hr'; cases hr'
  have key : ∀ x : Option (SVal E), (if σ.storage.full r then .error .exhausted else do
      let st ← TRes.ofOpt (σ.storage.push r fun slot => some (x.getD slot))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H Γ)) = .ok o → R o.st := by
    intro x hr; split at hr
    · cases hr
    · obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
      obtain ⟨y, hy⟩ := Storage.push_save (TRes.ofOpt_ok ht); exact h y t hy
  cases e with
  | none => exact key none hr
  | some e => obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; exact key (some x.strip) hr
/-- Enter a call and keep what its frame leaves the caller. -/
theorem called {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → After (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ x : σ.H <+: u.H, Q (u.withEnv (ret.leaveT (TEnv.wk x Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he; exact h a ha x hx _
/-- Without callbacks a transfer leaves the storage: it books the payment in the balance and `net`. -/
theorem transferred {r a : Val C Γ .uint} (h : ∀ t : State C Γ, t.storage = σ.storage → R t) :
    After σ (TRun.transfer r a) R := by
  intro o hr; obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; obtain ⟨y, _, hr⟩ := tbind_ok_inv hr
  split at hr <;> cases hr; exact h _ rfl
/-- A loop keeps what its body keeps (`TLoop.run_induct`, through `RunInv.tkeeps_loop`). -/
theorem looped {Γ₁ : Ctx} {I : Storage C → Prop} {c : Val C Γ .bool} {ext : Ext Γ Γ₁} {body : TStep C Γ Γ₁}
    (hi : I σ.storage) (h : ∀ t, I t.storage → After t body fun u => I u.storage) :
    After σ (TRun.loop c ext body) fun u => I u.storage := by
  intro o hr
  let J : RunInv C := ⟨I, fun _ _ => True, by intros; trivial⟩
  have all : ∀ {H : HTy} {Γ : Ctx} (e : TEnv C H Γ), TEnv.All J.loc e := by
    intro H Γ e; induction Γ with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih e.2⟩
  exact (RunInv.tkeeps_loop (I := J) c ext (fun t o ht hr => ⟨h t ht.1 o hr, all _⟩) σ o ⟨hi, all _⟩ hr).1
/-- The word read at a resolved place. -/
theorem read_ok {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} {v : Word}
    (hl : l.resolveT σ = .ok r) (h : (Val.read l).evalT σ = .ok v) : v.val = readWord σ.storage r := by
  obtain ⟨r', hr', h⟩ := tbind_ok_inv h; rw [hl] at hr'; cases hr'
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hx]; cases x; rfl
/-- A checked sum or difference with a simple right operand. -/
theorem binop_ok {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint} {x : Val C Γ .uint}
    {y : Simple C Γ .uint} {v : Word} (hop : op = .add ∨ op = .sub)
    (h : (Val.binop op ha hq x (.simple y)).evalT σ = .ok v) :
    ∃ n : Word, x.evalT σ = .ok n ∧ compoundT op .uint n.val (y.evalT σ).val = some v := by
  obtain ⟨n, hn, h⟩ := tbind_ok_inv h; refine ⟨n, hn, ?_⟩
  rcases hop with rfl | rfl <;> exact TRes.ofOpt_ok h
/-- An entry a guard found zero reads as zero. -/
theorem zero_ok {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} {ha : BinOp.eqB.accepts .uint = true}
    {hq : BinOp.eqB.ret .uint = .bool} {h0 : PrimTy.uint.inRange 0 = true} (hl : l.resolveT σ = .ok r)
    (h : (Val.binop .eqB ha hq (.read l) (.simple (.lit 0 h0))).evalT σ = .ok true) :
    readWord σ.storage r = 0 := by
  obtain ⟨n, hn, h⟩ := tbind_ok_inv h; rw [← read_ok hl hn]; exact of_decide_eq_true (Except.ok.inj h)
end Rules

/-! ## The contract -/
open Solidity.Examples.Benchmark.Defi.PaymentSplitter
/-- `_shares`, `_released` and their totals. -/
abbrev shares : MapSlot PaymentSplitter := ⟨"_shares", rfl⟩
abbrev released : MapSlot PaymentSplitter := ⟨"_released", rfl⟩
abbrev totalShares : SRef PaymentSplitter (.prim .uint) := .ofRoot "_totalShares" rfl
abbrev totalReleased : SRef PaymentSplitter (.prim .uint) := .ofRoot "_totalReleased" rfl
/-- The two equalities: all shares sum to `_totalShares` and all released payments to `_totalReleased`. -/
def Balanced (s : Storage PaymentSplitter) : Prop :=
  equals shares totalShares s ∧ equals released totalReleased s
/-- Both equalities hold of the initial storage. -/
theorem initial : Balanced (Storage.init PaymentSplitter) := ⟨equals_initial, equals_initial⟩
/-- The writes of `_addPayee`: the array, an entry that was zero, then the checked total. -/
theorem Balanced.insert {s t u w : Storage PaymentSplitter} {T : Ty} {r : SRef PaymentSplitter T} {x : SVal T}
    {k a v : Word} (hi : Balanced s) (hr : r.root = "_payees") (hs : s.save r x = some t)
    (h0 : readWord s (shares.cell k) = 0) (ht : t.save (shares.cell k) (.prim a) = some u)
    (hc : compoundT .add .uint (readWord u totalShares) a.val = some v)
    (hu : u.save totalShares (.prim v) = some w) : Balanced w := by
  have off {n : Name} (h : "_payees" ≠ n) : r.root ≠ n := hr ▸ h
  have h0 := (read_off (q := shares.cell k) (off (show "_payees" ≠ "_shares" by decide)) hs).trans h0
  have hc := Accounting.checked (x := readWord u totalShares + a.val) hc
  constructor
  · exact (Moved.trans (k := k) (.entry rfl (by decide) (by omega) ht) (.supply (by decide) hc hu)
      (Int.add_right_neg _)).keeps ((Moved.off (k := k) (off (by decide)) (off (by decide)) hs).keeps hi.1)
  · exact (Moved.off (k := k) (by decide) (by decide) hu).keeps
      ((Moved.off (m := released) (p := totalReleased) (k := k) (r := shares.cell k)
        (show "_shares" ≠ "_released" by decide) (show "_shares" ≠ "_totalReleased" by decide) ht).keeps
      ((Moved.off (k := k) (off (by decide)) (off (by decide)) hs).keeps hi.2))
/-- The body of `_addPayee` in its frame; the third guard gives the zero entry. -/
local macro "addPayeeBody " h:ident : tactic => `(tactic|
  (apply seq; apply guarded; intro _; apply seq; apply guarded; intro _
   apply seq; apply guarded; intro hz
   apply seq; refine pushed (r := .ofRoot "_payees" rfl) rfl ?_; intro x t hs
   apply seq; refine assignValue rfl ?_; intro v u hv hu; cases hv
   apply seq; refine assignValue rfl ?_; intro w y hw hy
   apply MappingSum.done; obtain ⟨n, hn, hw⟩ := binop_ok (Or.inl rfl) hw; rw [read_ok rfl hn] at hw
   exact Balanced.insert $h rfl hs (zero_ok rfl hz) hu hw hy))
/-- `_addPayee` keeps both equalities. -/
theorem addPayee : Keeps Balanced sumCall[PaymentSplitter]{ _addPayee } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke hi ?_ fun _ h => MappingSum.done h
  intro s h; addPayeeBody h

/-! ## Callback runs of a program that pays last -/
section TailPays
variable {C : Contract} {Γ Δ Ξ : Ctx} {J : StateInv C}
/-- An outcome `o` of a callback run read off the run `r` without callbacks: one that commits
either has that run's storage, or `J` held where that run ended and holds of what the callee
left; one that leaves the contract with `J` broken does so where that run ended. -/
def OffRun (J : StateInv C) {H : HTy} (r : TRes (Out C H Δ)) : COut C H Δ → Prop
  | .ok o => ∃ o₀, r = .ok o₀ ∧ (o.st.storage = o₀.st.storage ∨ J.pay = true ∧ J.at o₀.st ∧ J.at o.st)
  | .halt _ => True
  | .violated => ∃ o₀, r = .ok o₀ ∧ ¬ J.at o₀.st
/-- Every callback run of `P` is read off its run. The rules below give this for a program
whose only payment is its last statement. -/
def TailPays (J : StateInv C) (P : Prog C Γ Δ) : Prop := ∀ σ o, ExecP J σ P o → OffRun J (Prog.run σ P) o
/-- A statement that hands control to nobody, before the payment. -/
theorem TailPays.cons {s : Stmt C Γ Δ} {P : Prog C Δ Ξ} (hs : s.callsBack J.pay = false) (h : TailPays J P) :
    TailPays J (.cons s P) := by
  have run : ∀ {σ o}, ExecS J σ s (.ok o) → s.run σ = .ok o := fun he => by
    have e := he.eq_run hs; cases hr : s.run _ <;> rw [hr] at e <;> cases e; rfl
  have next : ∀ {σ o₁ o₂}, s.run σ = .ok o₁ → Prog.run o₁.st P = .ok o₂ →
      Prog.run σ (.cons s P) = .ok (Out.cat o₁ o₂) := fun h₁ h₂ => by
    rw [Prog.run_cons_ok h₁, h₂]; rfl
  intro σ o he
  cases he with
  | @cons _ _ _ _ _ _ o₁ o h₁ h₂ =>
    have := h _ _ h₂
    cases o with
    | halt => trivial
    | _ => obtain ⟨o₀, hr, h⟩ := this; exact ⟨_, next (run h₁) hr, h⟩
  | halt => trivial
  | violated h₁ => have e := h₁.eq_run hs; cases hr : s.run σ <;> rw [hr] at e <;> cases e
/-- A last statement. -/
theorem TailPays.last {s : Stmt C Γ Δ} (h : ∀ σ o, ExecS J σ s o → OffRun J (s.run σ) o) :
    TailPays J (.cons s .nil) := by
  have lift : ∀ {σ o}, s.run σ = .ok o →
      Prog.run σ (.cons s .nil) = .ok (Out.cat o ⟨_, List.prefix_refl _⟩) := fun hr => by
    rw [Prog.run_cons_ok hr]; rfl
  intro σ o he
  cases he with
  | cons h₁ h₂ => cases h₂; obtain ⟨_, hr, h⟩ := h _ _ h₁; exact ⟨_, lift hr, h⟩
  | halt => trivial
  | violated h₁ => obtain ⟨_, hr, h⟩ := h _ _ h₁; exact ⟨_, lift hr, h⟩
/-- A last call whose body pays last. -/
theorem TailPays.call {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {body : Prog C (rs ++ ps) Γf} (h : TailPays J body) : TailPays J (.cons (.call f args ret body) .nil) := by
  refine .last fun σ o he => ?_
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have run : ∀ {o}, Prog.run (ret.enterT (σ.withEnv a)).st body = .ok o →
      Stmt.run σ (.call f args ret body) = .ok (TRun.callLeave ret body.ext σ (ret.enterT (σ.withEnv a)) o) := by
    intro o hr; change TRun.call args ret body.ext body.runR σ = _
    rw [TRun.call_eq, ha]; change TRun.callFrom ret body.ext body.runR σ _ = _
    rw [TRun.callFrom_eq, show body.runR _ = .ok o from hr]; rfl
  have := h _ _ hb
  cases o' with
  | halt => trivial
  | _ => obtain ⟨_, hr, h⟩ := this; exact ⟨_, run hr, h⟩
/-- The payment itself. -/
theorem TailPays.transfer {r a : Val C Γ .uint} : TailPays J (.cons (.transfer r a) .nil) := by
  refine .last fun σ o he => ?_
  cases he with
  | det => cases hr : Stmt.run σ (.transfer r a) with
    | error => trivial
    | ok => exact ⟨_, rfl, .inl rfl⟩
  | transferHalt => trivial
  | transferViolated _ hr hj => exact ⟨_, hr, hj⟩
  | transferResume hp hr hj hk => exact ⟨_, hr, .inr ⟨hp, hj, hk⟩⟩
end TailPays

/-! ## `release` -/
/-- The two writes of `release`: `p` is added to `_totalReleased` with a check, then to
`_released[k]` unchecked. `guard` is what the checked subtraction in `_pendingPayment` left. -/
structure Booked (s : Storage PaymentSplitter) (k p : Word) (s' : Storage PaymentSplitter) : Prop where
  guard : readWord s (released.cell k) + p.val < Semantics.uintBound
  writes : ∃ v w t, compoundT .add .uint (readWord s totalReleased) p.val = some v ∧
    s.save totalReleased (.prim v) = some t ∧
    compoundT .addW .uint (readWord t (released.cell k)) p.val = some w ∧
    t.save (released.cell k) (.prim w) = some s'
/-- The program of `release(account)`, called from its specification's context. -/
abbrev release := sumCall[PaymentSplitter]{ release }
/-- The account `release` is called with. -/
abbrev account (σ : State PaymentSplitter [.oldNet, .old, .val .uint]) : Word := σ.env.2.2.1
variable {σ : State PaymentSplitter [.oldNet, .old, .val .uint]} {o : Out PaymentSplitter σ.H [.oldNet, .old, .val .uint]}
/-- **The run of `release`**: a committed run did the two writes and nothing else to the storage. -/
theorem release_booked (hr : Prog.run σ release = .ok o) :
    ∃ p, Booked σ.storage (account σ) p o.st.storage := by
  refine (show After σ release.runC fun t => ∃ p, Booked σ.storage (account σ) p t.storage from ?_) o
    (by unfold Prog.run at hr; rw [Prog.runR_eq] at hr; exact hr)
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine weaken (Q := fun t => ∃ p, Booked σ.storage (account σ) p t.storage) ?_
    fun _ h => MappingSum.done h
  apply called; intro a ha; cases ha
  apply seq; apply guarded; intro _; apply seq; apply decl; intro _
  generalize hu : State.push _ _ = u
  have hs : u.storage = σ.storage := by rw [← hu]; rfl
  have hk : TEnv.get (.there .here) u.env = account σ := by rw [← hu]; rfl
  clear hu
  apply seq; refine weaken (Q := fun t => t.storage = σ.storage ∧ TEnv.get (.there .here) t.env = account σ ∧
    ∃ q : Word, q.val = readWord σ.storage (released.cell (account σ)) + (TEnv.get .here t.env : Word).val) ?_ ?_
  · apply called; intro a ha; cases ha
    apply seq; apply decl; intro _; apply seq; apply called; intro a ha; cases ha
    apply seq; apply assignLocal; intro x _; apply MappingSum.done; intro _
    generalize hw : State.withEnv _ _ = w
    have hs' : w.storage = σ.storage := by rw [← hw]; exact hs
    have hk' : TEnv.get (.there (.there .here)) w.env = account σ := by rw [← hw]; exact hk
    clear hw
    apply seq; apply decl; intro y; apply seq; apply decl; intro b
    apply seq; apply decl; intro z; apply seq; apply decl; intro _
    apply seq; apply called; intro a ha; cases ha
    apply seq; apply assignLocal; intro r hr; apply MappingSum.done; intro _
    have hr := read_ok (r := released.cell (account σ)) (by rw [← hk']; rfl) hr
    generalize hw : State.withEnv _ _ = w'
    have hs₁ : w'.storage = σ.storage := by rw [← hw]; exact hs'
    have hr₁ : TEnv.get .here w'.env = r := by rw [← hw]; rfl
    clear hw
    apply seq; apply called; intro a ha; cases ha
    apply seq; apply assignLocal; intro p hp; apply MappingSum.done; intro _
    apply MappingSum.done; intro _
    obtain ⟨q, _, hq⟩ := binop_ok (Or.inr rfl) hp
    have hq : compoundT .sub .uint q.val r.val = some p := by rw [← hr₁]; exact hq
    have hq := Accounting.checked (x := q.val - r.val) hq
    have hr : r.val = readWord σ.storage (released.cell (account σ)) := by rw [← hs']; exact hr
    refine ⟨hs₁, hk, q, ?_⟩; change q.val = _ + p.val; omega
  · rintro t ⟨ht, hk, q, hq⟩
    generalize hp : (TEnv.get .here t.env : Word) = p at hq
    apply seq; apply guarded; intro _; apply seq; apply rootOp; intro v t₁ hv h₁
    apply seq; refine wrapping (op := .addW) (p := released.cell (account σ)) (by rw [← hk]; rfl) (Or.inl rfl) ?_
    intro w t₂ hw h₂
    have hb : Booked σ.storage (account σ) p t₂ :=
      ⟨hq ▸ (word_bounds q).2, v, w, t₁, by rw [← ht, ← hp]; exact hv, by rw [← ht]; exact h₁,
        by rw [← hp]; exact hw, h₂⟩
    apply seq; apply transferred; intro t₃ h₃; apply MappingSum.done; intro _
    exact ⟨p, h₃ ▸ hb⟩
/-- The unchecked write is exact where the entry has room. -/
theorem Booked.exact {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s')
    (room : readWord s (released.cell k) + p.val < Semantics.uintBound) :
    ∃ v w t, v.val = readWord s totalReleased + p.val ∧ s.save totalReleased (.prim v) = some t ∧
      w.val = readWord t (released.cell k) + p.val ∧ t.save (released.cell k) (.prim w) = some s' := by
  obtain ⟨-, v, w, t, hv, hs, hw, hu⟩ := h
  have hf := read_off (q := released.cell k) (show "_totalReleased" ≠ "_released" by decide) hs
  exact ⟨v, w, t, Accounting.checked (x := readWord s totalReleased + p.val) hv, hs,
    addW_exact hw (bounds _ _).1 (hf ▸ room), hu⟩
/-- Both writes keep both equalities. -/
theorem Booked.balanced {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s') (hi : Balanced s) :
    Balanced s' := by
  obtain ⟨_, _, _, hv, _⟩ := h.writes
  obtain ⟨v, w, t, hv, hs, hw, hu⟩ := h.exact (room_of_equals hi.2 hv k)
  exact ⟨(Moved.off (m := shares) (p := totalShares) (k := k) (r := released.cell k)
      (show "_released" ≠ "_shares" by decide) (show "_released" ≠ "_totalShares" by decide) hu).keeps
      ((Moved.off (k := k) (by decide) (by decide) hs).keeps hi.1),
    (Moved.trans (k := k) (.supply (by decide) hv hs) (.entry rfl (by decide) hw hu) (Int.add_left_neg _)).keeps hi.2⟩
/-- No entry of `_shares`, and no entry of `_released` but `k`'s, changed. -/
def OnlyEntry (k : Word) (s s' : Storage PaymentSplitter) : Prop :=
  (∀ j, j ≠ k → readWord s' (released.cell j) = readWord s (released.cell j)) ∧
  ∀ j, readWord s' (shares.cell j) = readWord s (shares.cell j)
/-- The two writes touch one entry of `_released` and none of `_shares`. -/
theorem Booked.onlyEntry {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s') : OnlyEntry k s s' := by
  obtain ⟨-, v, w, t, -, hs, -, hu⟩ := h
  constructor
  · intro j hj
    exact ((Moved.entry (p := totalReleased) (d := w.val - readWord t (released.cell k)) rfl (by decide)
      (by omega) hu).others j hj).trans (read_off (show "_totalReleased" ≠ "_released" by decide) hs)
  · intro j
    exact (read_off (r := released.cell k) (q := shares.cell j) (show "_released" ≠ "_shares" by decide) hu).trans
      (read_off (show "_totalReleased" ≠ "_shares" by decide) hs)
/-- The two words after `release`, as integers. -/
theorem Booked.words {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s')
    (room : readWord s (released.cell k) + p.val < Semantics.uintBound) :
    readWord s' totalReleased = readWord s totalReleased + p.val ∧
    readWord s' (released.cell k) = readWord s (released.cell k) + p.val := by
  obtain ⟨v, w, t, hv, hs, hw, hu⟩ := h.exact room
  rw [read_save hu, hw, read_off (r := released.cell k) (q := totalReleased)
    (show "_released" ≠ "_totalReleased" by decide) hu, read_save hs, hv,
    read_off (q := released.cell k) (show "_totalReleased" ≠ "_released" by decide) hs]
  exact ⟨rfl, rfl⟩
/-- `release` keeps both equalities on every committed run. -/
theorem release_keeps : Keeps Balanced release := fun _ _ hi hr =>
  let ⟨_, h⟩ := release_booked hr; h.balanced hi
/-- **The unchecked credit does not wrap under the second equality**: the old entry is at
most the old total (`MapSlot.le_sum`), and the checked addition to the total succeeded.
`p` is the payment, by which the total grew. -/
theorem release_credit (hi : equals released totalReleased σ.storage) (hr : Prog.run σ release = .ok o) :
    ∃ p : Word, readWord σ.storage (released.cell (account σ)) ≤ readWord σ.storage totalReleased ∧
      readWord σ.storage totalReleased + p.val < Semantics.uintBound ∧
      readWord o.st.storage totalReleased = readWord σ.storage totalReleased + p.val ∧
      readWord o.st.storage (released.cell (account σ)) = readWord σ.storage (released.cell (account σ)) + p.val := by
  obtain ⟨p, h⟩ := release_booked hr
  obtain ⟨v, w, t, hv, -⟩ := h.writes
  have e := h.words (room_of_equals hi hv _)
  exact ⟨p, hi ▸ released.le_sum σ.storage (account σ), e.1 ▸ (bounds _ _).2, e⟩
/-- **The credit never wraps**, also where the second equality fails: `_pendingPayment`
returned a checked difference `q - _released[account]`, so the old entry plus the payment
is the word `q`. The bound of the old entry by the old total does need the equality: `broken`. -/
theorem release_credit_always (hr : Prog.run σ release = .ok o) :
    ∃ p : Word, readWord o.st.storage totalReleased = readWord σ.storage totalReleased + p.val ∧
      readWord o.st.storage (released.cell (account σ)) = readWord σ.storage (released.cell (account σ)) + p.val :=
  let ⟨p, h⟩ := release_booked hr; ⟨p, h.words h.guard⟩
/-- A committed `release` changes no other entry of `_released` and none of `_shares`. -/
theorem release_frame (hr : Prog.run σ release = .ok o) : OnlyEntry (account σ) σ.storage o.st.storage :=
  let ⟨_, h⟩ := release_booked hr; h.onlyEntry
/-- `release` pays last, inside the call that `sumCall` places. -/
theorem release_pays_last (J : StateInv PaymentSplitter) : TailPays J release :=
  .call (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .transfer))))))
/-- **Both equalities as the contract's callback invariant**: started with them, `release`
never hands control to the recipient with one broken, and they hold when it commits,
whatever storage satisfying them the callee left. -/
theorem release_keeps_callbacks (hi : Balanced σ.storage) :
    ¬ ExecP ⟨(Balanced ·.storage), true⟩ σ release .violated ∧
    ∀ o, ExecP ⟨(Balanced ·.storage), true⟩ σ release (.ok o) → Balanced o.st.storage := by
  constructor
  · intro he; obtain ⟨_, hr, hn⟩ := release_pays_last _ _ _ he; exact hn (release_keeps _ _ hi hr)
  · intro o he; obtain ⟨_, hr, h | h⟩ := release_pays_last _ _ _ he
    · rw [h]; exact release_keeps _ _ hi hr
    · exact h.2.2
/-- The premise on the callee: two states in which `J` holds differ in no entry of `_shares`
and none of `_released` but `a`'s. Such a `J` describes one call, not the contract: `Balanced`
is not one, and a callback that releases to another payee is excluded. -/
def CalleeFrames (J : StateInv PaymentSplitter) (a : Word) : Prop :=
  ∀ τ υ : State PaymentSplitter [], J.holds τ → J.holds υ → OnlyEntry a τ.storage υ.storage
/-- `release_frame` over the callback runs. `callee` is used once, from the storage control
left with at the transfer to the one it came back with; without callbacks it is not needed. -/
theorem release_frame_callbacks {J : StateInv PaymentSplitter} (callee : J.pay = true → CalleeFrames J (account σ))
    (he : ExecP J σ release (.ok o)) : OnlyEntry (account σ) σ.storage o.st.storage := by
  obtain ⟨_, hr, h | ⟨hp, hj, hk⟩⟩ := release_pays_last _ _ _ he
  · rw [h]; exact release_frame hr
  · have hc := callee hp _ _ hj hk; have hf := release_frame hr
    exact ⟨fun j hj => (hc.1 j hj).trans (hf.1 j hj), fun j => (hc.2 j).trans (hf.2 j)⟩

/-! ## Control: a store that violates the second equality -/
/-- One share, held by account 7, to which `2^256 - 2` is recorded as released, with a zero
`_totalReleased`. -/
def broken : Storage PaymentSplitter :=
  ((((Storage.init _).save totalShares (.prim ⟨1, by decide⟩)).bind
    (·.save (shares.cell ⟨7, by decide⟩) (.prim ⟨1, by decide⟩))).bind
    (·.save (released.cell ⟨7, by decide⟩) (.prim ⟨2^256 - 2, by decide +kernel⟩))).getD (Storage.init _)
/-- `release(7)` on `broken`, with a balance of `2^256 - 1`. -/
def brokenState : State PaymentSplitter [.oldNet, .old, .val .uint] :=
  { (State.ofStorage broken).withEnv (Δ := [.oldNet, .old, .val .uint]) ([], broken, ⟨7, by decide⟩, ()) with
    selfBalance := ⟨2^256 - 1, by decide +kernel⟩ }
/-- `broken` violates the second equality. -/
theorem broken_unbalanced : ¬ equals released totalReleased broken := by
  intro h; have := released.le_sum broken ⟨7, by decide⟩
  have e : readWord broken (released.cell ⟨7, by decide⟩) = 2^256 - 2 := by decide +kernel
  have z : readWord broken totalReleased = 0 := by decide +kernel
  unfold equals at h; omega
/-- `release` commits there and credits up to the largest word, without wrapping. -/
theorem broken_release : ∃ o, Prog.run brokenState release = .ok o ∧
    readWord o.st.storage (released.cell ⟨7, by decide⟩) = 2^256 - 1 := by
  have h : (match Prog.run brokenState release with
    | .ok o => decide (readWord o.st.storage (released.cell ⟨7, by decide⟩) = 2^256 - 1)
    | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i o ho; exact ⟨o, ho, of_decide_eq_true h⟩
  · cases h

/-! ## The constructor's loop -/
open Lean Elab Term Meta in
/-- The declared constructor's body, compiled with its two memory arrays as locals. The call
`constructor(payees, shares_)` does not elaborate, nor does its specification. -/
local elab "ctorBody[" c:term "]" : term =>
  elabAgainst c fun q => `(show Except String Lean.Expr from do
    let some d := Contract.ctor $c | throw "no constructor"
    let Γ ← d.paramCtx
    let act : ElabM (SProg $c) := do elabStmtsP $c (← lowerLoops (some []) d.body)
    let P ← act.runFrom' { funs := Contract.funs $c } (Γ, RawStmt.maxIdxs d.body + 1)
    let b ← SProg.chain (ECtx.toNCtx Γ).names (ECtx.toNCtx Γ).ctx P
    pure (Prog.quoteShared $q b.2).1)
/-- The constructor's body keeps both equalities on every committed run: its loop runs only
`_addPayee`, on elements of the memory arrays, and steps the counter. -/
theorem constructor_keeps : Keeps Balanced ctorBody[PaymentSplitter] := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; apply guarded; intro _; apply seq; apply guarded; intro _; apply seq; apply decl; intro _
  apply seq; refine weaken (Q := fun t => Balanced t.storage) ?_ fun _ h => MappingSum.done h
  refine looped ?_ ?_; · exact hi
  intro t ht; apply seq; apply decl; intro _; apply seq; refine invoke (I := Balanced) ht ?_ ?_
  · intro s h; addPayeeBody h
  · intro s h; apply seq; apply counted; intro _; exact MappingSum.done h
/-- After a committed run of the body from the initial storage, both equalities hold. -/
theorem constructor_initial {σ o} (h0 : σ.storage = Storage.init PaymentSplitter)
    (hr : Prog.run σ ctorBody[PaymentSplitter] = .ok o) : Balanced o.st.storage :=
  constructor_keeps σ o (h0 ▸ initial) hr

/-! `initial` is used by `constructor_initial`, `release_keeps` and `release_frame` by their callback forms. -/
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.addPayee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms addPayee
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.release_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_credit
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.release_credit_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_credit_always
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.release_keeps_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_keeps_callbacks
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.release_frame_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_frame_callbacks
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.broken_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms broken_unbalanced
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.broken_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms broken_release
/-- info: 'Solidity.Examples.SumInvariants.PaymentSplitter.constructor_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_initial
end Solidity.Examples.SumInvariants.PaymentSplitter
