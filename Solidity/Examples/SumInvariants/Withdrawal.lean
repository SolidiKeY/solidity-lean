import Solidity.Calculus.LifetimeMachine
import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.Patterns.Withdrawal
import Solidity.Examples.SumInvariants.Burnable

/-!
# Pull payments: the contract's Ether covers all pending withdrawals

`Solvent`: `sum(pendingWithdrawals)` is at most the contract's own balance. It is an inequality:
the balance also holds what nobody can withdraw, such as the first richest's payment. The port
`Benchmark/Patterns/Withdrawal.lean` is unchanged; its `becomeRichest` credits the old richest with
the new `msg.value`. The theorems are about one call each, not about sequences of calls.

**When `msg.value` is credited.** On entry, not in the body: `State.deploy` and `World.enter` add
it to the balance, and `becomeRichest` only records it. The body's exact premise is `Funded`: the
balance covers the pending withdrawals and `msg.value` (`becomeRichest_solvent_iff`).
`becomeRichest_keeps` goes from the world before the payment to the world after the call.

**The caller is the contract itself.** `World.enter` credits every sender alike, so
`becomeRichest_keeps` has no premise on the sender. A payment to oneself moves no Ether
(`State.pay`), so for a self-call that credit would be wrong; `World.accepts` excludes one. A
self-call without the credit needs `Funded` as its premise: `Solvent` alone is not enough
(`selfCall_breaks`). `withdraw` has no such case.

**Why `withdraw` can still fail.** Under `Solvent` its body reverts exactly when the recipient does
not accept the payment (`withdraw_commits_iff`). Before the body, `System.run` refuses value sent
to an action that the system does not mark payable. Gas is not modelled.

**Callbacks.** `Prog.run` takes the recipient of a transfer to change nothing. In `ExecP J` with
`J.pay` set, it may leave any storage and balance that satisfy `J`; the premise is
`CalleeKeepsSolvent`, and `callback_unrestricted` shows a run that breaks the invariant without it.
-/
namespace Solidity.Examples.SumInvariants.Withdrawal
open MappingSum Lifetime Operations Solidity.Examples.Benchmark.Patterns.Withdrawal
open Burnable (root_frame)
open PaymentConditions PaymentWitness
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

section General
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}
/-- What a `uint` reference holds, as a word. -/
def word (s : Storage C) (p : SRef C (.prim .uint)) : Word :=
  ⟨readWord s p, decide_eq_true (bounds s p)⟩
/-- A reference that passes through no array is always readable. -/
theorem find_word (s : Storage C) {p : SRef C (.prim .uint)} (hp : p.path.total = true) :
    s.find p = some (.prim (word s p)) := by
  have hv : (word s p).val = readWord s p := rfl; unfold readWord at hv
  cases h : s.find p with
  | none => exact absurd h (s.find_ne_none_total p hp)
  | some v => cases v; rw [h] at hv; rw [Subtype.ext hv]
/-- A read of such a location evaluates to that word. -/
theorem eval_read {l : Loc C Γ (.prim .uint)} {p : SRef C (.prim .uint)} (hl : l.resolveT σ = .ok p)
    (hp : p.path.total = true) : (Val.read l).evalT σ = .ok (word σ.storage p) := by
  show (l.resolveT σ >>= _) = _; rw [hl, ok_bind, find_word _ hp]; rfl
/-- A payment debits the balance, except a payment to the contract itself. -/
theorem pay_balance {addr amt : Word} (h : amt.val ≤ σ.selfBalance.val) :
    (σ.pay addr amt.val).selfBalance.val =
      if addr = σ.tx.selfAddress then σ.selfBalance.val else σ.selfBalance.val - amt.val := by
  have hb := word_bounds σ.selfBalance; have ha := word_bounds amt; unfold Semantics.uintBound at hb
  unfold State.pay; simp only [← Subtype.ext_iff]; split
  · rfl
  · rw [uintOfNat_val (by omega)]; omega
/-- All that a run of `step` from `σ` does: it commits exactly if `b`, then in a state with `Q`,
and otherwise it reverts without data. -/
def Ends (σ : State C Γ) (step : TStep C Γ Δ) (b : Prop) (Q : State C Δ → Prop) : Prop :=
  match step σ with | .ok o => b ∧ Q o.st | .error e => ¬ b ∧ e = .revert
namespace Ends
variable {b : Prop} {Q : State C Δ → Prop}
theorem ok {step : TStep C Γ Δ} (h : Ends σ step b Q) {o} (hr : step σ = .ok o) : b ∧ Q o.st := by
  unfold Ends at h; rw [hr] at h; exact h
theorem iff {step : TStep C Γ Δ} (h : Ends σ step b Q) : (∃ o, step σ = .ok o) ↔ b := by
  unfold Ends at h; split at h
  · rename_i o e; exact ⟨fun _ => h.1, fun _ => ⟨o, e⟩⟩
  · rename_i e; exact ⟨fun ⟨_, h'⟩ => (nomatch e.symm.trans h'), fun h' => (h.1 h').elim⟩
theorem reverts {step : TStep C Γ Δ} (h : Ends σ step b Q) (hb : ¬ b) :
    step σ = .error .revert := by
  unfold Ends at h; split at h <;> first | exact (hb h.1).elim | (rename_i e; rw [e, h.2])
theorem nil {Q : State C Γ → Prop} (hb : b) (hq : Q σ) : Ends σ TRun.nil b Q := ⟨hb, hq⟩
theorem seq {step : TStep C Γ Ξ} {next : TStep C Ξ Δ} {o : Out C σ.H Ξ} (hs : step σ = .ok o)
    (h : Ends o.st next b Q) : Ends σ (TRun.seq step next) b Q := by
  unfold Ends TRun.seq at *; rw [hs]; dsimp only; revert h; cases next o.st <;> exact id
theorem stop {step : TStep C Γ Ξ} {next : TStep C Ξ Δ} (hs : step σ = .error .revert)
    (hb : ¬ b) : Ends σ (TRun.seq step next) b Q := by
  unfold Ends TRun.seq; rw [hs]; exact ⟨hb, rfl⟩
/-- `uint x = m[k];` or `uint x = y;`: the read succeeds. -/
theorem declRead {l : Loc C Γ (.prim .uint)} (p : SRef C (.prim .uint))
    {next : TStep C (.val .uint :: Γ) Δ}
    (h : Ends (σ.push (t := .val .uint) (word σ.storage p)) next b Q)
    (hl : l.resolveT σ = .ok p := by rfl) (hp : p.path.total = true := by rfl) :
    Ends σ (TRun.seq (TRun.declLocal .uint (some (.read l))) next) b Q := by
  refine seq (o := ⟨_, List.prefix_refl _⟩) ?_ h
  show ((Val.read l).evalT σ >>= _) = _; rw [eval_read hl hp]; rfl
/-- `l = e;` for a simple `e`: the write succeeds. -/
theorem assign {l : Loc C Γ (.prim .uint)} {e : Simple C Γ .uint} (p : SRef C (.prim .uint))
    {next : TStep C Γ Δ} (h : ∀ t, σ.storage.save p (.prim (e.evalT σ)) = some t →
      Ends (σ.withStorage t) next b Q)
    (hl : l.resolveT σ = .ok p := by rfl) (hp : p.path.total = true := by rfl) :
    Ends σ (TRun.seq (TRun.assign l (.val (.simple e))) next) b Q := by
  obtain ⟨t, ht⟩ := Storage.save_of_find (find_word σ.storage hp) (.prim (e.evalT σ))
  refine seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (h t ht)
  show (l.resolveT σ >>= fun r => TRes.ofOpt (σ.storage.save r (.prim (e.evalT σ))) >>= _) = _
  rw [hl, ok_bind, ht]; rfl
/-- `m[k] += a;`: it succeeds exactly when the sum fits in a word. -/
theorem credit {name : Name} {hm : C.rootType name = some MapTy} {k a : Simple C Γ .uint}
    {next : TStep C Γ Δ} (p) (hp : (MapSlot.mk name hm).cell (k.evalT σ) = p)
    (hb : b → readWord σ.storage p + (a.evalT σ).val < Semantics.uintBound)
    (h : ∀ v t, v.val = readWord σ.storage p + (a.evalT σ).val →
      σ.storage.save p (.prim v) = some t → Ends (σ.withStorage t) next b Q) :
    Ends σ (TRun.seq (TRun.opAssign .add (.index .map (.loc (.root name hm)) k) (.simple a)) next)
      b Q := by
  have hf := find_word σ.storage (p := p) (hp ▸ rfl)
  have run : TRun.opAssign .add (.index .map (.loc (.root name hm)) k) (.simple a) σ =
      (TRes.ofOpt (PrimTy.uint.ofInt? (readWord σ.storage p + (a.evalT σ).val)) >>= fun v =>
        TRes.ofOpt (σ.storage.save p (.prim v)) >>= fun t =>
          pure ⟨σ.withStorage t, List.prefix_refl _⟩) := by
    subst hp; show (TRes.ofOpt (σ.storage.find (MapSlot.cell ⟨name, hm⟩ _)) >>= _) = _; rw [hf]; rfl
  have := bounds σ.storage p; have := word_bounds (a.evalT σ)
  by_cases fits : readWord σ.storage p + (a.evalT σ).val < Semantics.uintBound
  · let v : Word := ⟨_, decide_eq_true ⟨by omega, fits⟩⟩
    obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim v)
    refine seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (h v t rfl ht)
    rw [run, PrimTy.ofInt?, dif_pos v.property]
    show (TRes.ofOpt (σ.storage.save p (.prim v)) >>= _) = _; rw [ht]; rfl
  · refine stop ?_ fun h' => fits (hb h')
    rw [run, PrimTy.ofInt?, dif_neg fun h' => fits (of_decide_eq_true h').2]; rfl
/-- A call without results, last in its program; `Q` does not depend on the locals. -/
theorem call {ps Γf : Ctx} {args : Args C Γ ps} {a : TEnv C σ.H ps} {ext : Ext ([] ++ ps) Γf}
    {body : TStep C ([] ++ ps) Γf} {Q : State C ([] ++ Γ) → Prop} (ha : args.evalT σ = .ok a)
    (h : Ends (σ.withEnv a) body b fun t => ∀ e, Q (t.withEnv e)) :
    Ends σ (TRun.seq (TRun.call args (.rets .nil) ext body) TRun.nil) b Q := by
  unfold Ends TRun.seq TRun.call at *; rw [ha, ok_bind]
  revert h; dsimp only [CallRet.enterT, RetBinders.enterT]
  cases body (σ.withEnv a) <;> first | exact id | exact fun h => ⟨h.1, h.2 _⟩
/-- A transfer, last in its body: it commits exactly when it is funded and accepted. -/
theorem transfer {r a : Simple C Γ .uint} {Q : State C Γ → Prop}
    (h : σ.canPay (r.evalT σ) (a.evalT σ) = true → Q (σ.pay (r.evalT σ) (a.evalT σ).val)) :
    Ends σ (TRun.seq (TRun.transfer (.simple r) (.simple a)) TRun.nil)
      (σ.canPay (r.evalT σ) (a.evalT σ) = true) Q := by
  by_cases hp : σ.canPay (r.evalT σ) (a.evalT σ) = true
  · exact seq ((transfer_run σ r a).trans (if_pos hp)) (.nil hp (h hp))
  · exact stop ((transfer_run σ r a).trans (if_neg hp)) hp
/-- One step, read as an `After` rule. -/
theorem after {step : TStep C Γ Δ} (h : Ends σ (TRun.seq step TRun.nil) b Q) : After σ step Q := by
  intro o hr; unfold Ends TRun.seq at h; rw [hr] at h; exact h.2
/-- One step that commits, in a chosen run with callbacks. -/
theorem reaches {J : StateInv C} {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} {R : State C Ξ → Prop}
    (h : Ends σ (TRun.seq s.runC TRun.nil) True R) (hf : s.forksIn J.pay = false)
    (next : ∀ t, R t → Reaches J t P Q) : Reaches J σ (.cons s P) Q := by
  unfold Ends TRun.seq at h; rw [← Stmt.runR_eq] at h
  cases hr : s.runR σ with
  | error => rw [hr] at h; exact (h.1 trivial).elim
  | ok o => rw [hr] at h; exact .det hf hr (next _ h.2)
/-- The same for a whole program. -/
theorem of_steps {P : Prog C Γ Δ} (h : Ends σ P.runC b Q) : Ends σ (fun σ => Prog.run σ P) b Q := by
  unfold Ends Prog.run at *; rw [Prog.runR_eq]; exact h
end Ends
/-- A transfer that is last in its body, with callbacks: `J` is owed after the payment, and `J` is
all that is known when control returns. -/
theorem afterC_transfer {J : StateInv C} {r a : Val C Γ .uint} {Q : State C Γ → Prop}
    (exit : After σ (TRun.transfer r a) J.at) (h : ∀ t, J.at t → Q t) :
    AfterC J σ (.cons (.transfer r a) .nil) Q := by
  apply AfterC.cons; intro o he
  cases he with
  | det =>
    show Commits _ (COut.ofRes (TRun.transfer r a σ))
    cases hr : TRun.transfer r a σ with
    | error => trivial
    | ok o => exact .nil (h _ (exit o hr))
  | transferHalt => trivial
  | transferViolated _ hr hj => exact hj (exit _ hr)
  | transferResume _ _ _ hj => exact .nil (h _ hj)
/-- A call without results that is last in its program, with callbacks. `AfterC.inline` forgets the
balance and the arguments. -/
theorem afterC_call {J : StateInv C} {ps Γf : Ctx} {f : Name} {args : Args C Γ ps}
    {body : Prog C ([] ++ ps) Γf} {Q : State C ([] ++ Γ) → Prop}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (σ.withEnv a) body fun t => ∀ e, Q (t.withEnv e)) :
    AfterC J σ (.cons (.call f args (.rets .nil) body) .nil) Q := by
  apply AfterC.cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' <;> first | exact .nil (this _) | exact this
/-- The same for a chosen run. -/
theorem reaches_call {J : StateInv C} {ps Γf : Ctx} {f : Name} {args : Args C Γ ps} {a}
    {body : Prog C ([] ++ ps) Γf} {Q : State C ([] ++ Γ) → Prop} (ha : args.evalT σ = .ok a)
    (h : Reaches J (σ.withEnv a) body fun t => ∀ e, Q (t.withEnv e)) :
    Reaches J σ (.cons (.call f args (.rets .nil) body) .nil) Q := by
  obtain ⟨o, hb, hq⟩ := h
  have he : ExecS J σ (.call f args (.rets .nil) body) _ := .callBody ha hb
  exact .cons he (.nil (hq _))
/-- `tx` enters `s`, runs `P` with some values of its free locals, and commits `t`. -/
def Transacts (s : World C) (tx : TTx) (P : Prog C Γ Δ) (t : World C) : Prop :=
  ∃ σ e o, s.enter tx = .ok σ ∧ Prog.run (σ.withEnv e) P = .ok o ∧ World.ofState o.st = t
end General

/-! ## The invariant -/
variable {Γ : Ctx}
/-- `pendingWithdrawals`. -/
abbrev pending : MapSlot WithdrawalContract := ⟨"pendingWithdrawals", rfl⟩
/-- `richest`. -/ abbrev richest : SRef WithdrawalContract (.prim .uint) := .ofRoot "richest" rfl
/-- `mostSent`. -/ abbrev mostSent : SRef WithdrawalContract (.prim .uint) := .ofRoot "mostSent" rfl
/-- `becomeRichest();`. -/ abbrev outbid := sumCall[WithdrawalContract]{ becomeRichest }
/-- `withdraw();`. -/ abbrev withdrawal := sumCall[WithdrawalContract]{ withdraw }
/-- What `k` can withdraw. -/
abbrev owed (s : Storage WithdrawalContract) (k : Word) : Int := readWord s (pending.cell k)
/-- **The invariant** of a state: the balance covers the sum of all pending withdrawals. -/
def Solvent (σ : State WithdrawalContract Γ) : Prop := pending.sum σ.storage ≤ σ.selfBalance.val
/-- **The invariant** between transactions. -/
def WorldSolvent (s : World WithdrawalContract) : Prop := pending.sum s.storage ≤ s.balance.val
/-- The balance covers the pending withdrawals and `msg.value`. -/
def Funded (σ : State WithdrawalContract Γ) : Prop :=
  pending.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val
theorem reset (s : Storage WithdrawalContract) : s.resetTransient = s := s.resetTransient_none rfl
theorem worldSolvent_ofState {σ : State WithdrawalContract Γ} :
    WorldSolvent (World.ofState σ) ↔ Solvent σ := by
  unfold WorldSolvent World.ofState Solvent; rw [reset]

/-! ## The constructor -/
/-- **The payable constructor commits and establishes the invariant** from the initial storage. -/
theorem constructor_establishes (tx : TTx) : ∃ σ,
    WithdrawalContract.deployT sumCall[WithdrawalContract]{ «constructor» } tx = .ok σ ∧
    pending.sum σ.storage = 0 ∧ σ.selfBalance = tx.msgValue ∧ WorldSolvent (World.ofState σ) := by
  have h : Ends (State.deploy WithdrawalContract tx)
      (Prog.runC sumCall[WithdrawalContract]{ «constructor» }) True
      fun t => pending.sum t.storage = 0 ∧ t.selfBalance = tx.msgValue := by
    simp only [Prog.runC, Stmt.runC]; refine Ends.call (args := .nil) rfl ?_
    refine .assign richest fun t h₁ => .assign mostSent fun u h₂ => .nil trivial fun _ => ?_
    exact ⟨(pending.frame (by decide) h₂).trans ((pending.frame (by decide) h₁).trans
      pending.initial), rfl⟩
  obtain ⟨o, hr⟩ := h.of_steps.iff.2 trivial; obtain ⟨-, hs, hb⟩ := h.of_steps.ok hr
  refine ⟨o.st, ?_, hs, hb, worldSolvent_ofState.2 ?_⟩
  · show (Prog.run _ _ >>= _) = _; rw [hr]; rfl
  · unfold Solvent; rw [hs, hb]; exact PrimTy.uint_nonneg _

/-! ## `becomeRichest` -/
/-- What a committed `becomeRichest` does to the storage: the old richest is credited with
`msg.value`, whether or not the same account calls again. -/
structure Outbid (σ : State WithdrawalContract Γ) (t : Storage WithdrawalContract) : Prop where
  entry : owed t (word σ.storage richest) =
    owed σ.storage (word σ.storage richest) + σ.tx.msgValue.val
  others : ∀ j, j ≠ word σ.storage richest → owed t j = owed σ.storage j
  sum : pending.sum t = pending.sum σ.storage + σ.tx.msgValue.val
  richest : readWord t richest = σ.tx.msgSender.val
  mostSent : readWord t mostSent = σ.tx.msgValue.val
/-- **`becomeRichest` in every state**: it commits exactly when `msg.value` is above `mostSent` and
the credit fits in a word, and otherwise reverts. It leaves the balance alone. -/
theorem becomeRichest_ends (σ : State WithdrawalContract _) : Ends σ (fun σ => Prog.run σ outbid)
    (readWord σ.storage mostSent < σ.tx.msgValue.val ∧
      owed σ.storage (word σ.storage richest) + σ.tx.msgValue.val < Semantics.uintBound)
    fun t => Outbid σ t.storage ∧ t.selfBalance = σ.selfBalance := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]; refine Ends.call (args := .nil) rfl ?_
  let τ := σ.withEnv (Δ := []) ()
  have hc : ∀ {ha hq}, (Val.binop .le ha hq (.simple (.env .msgValue rfl))
      (.read (.root "mostSent" rfl)) : Val WithdrawalContract [] .bool).evalT τ =
      .ok (decide (σ.tx.msgValue.val ≤ readWord σ.storage mostSent) : Bool) := by
    intro ha hq; show (_ >>= fun v => _ >>= _) = _; rw [eval_read (p := mostSent) rfl rfl]; rfl
  by_cases h : σ.tx.msgValue.val ≤ readWord σ.storage mostSent
  · refine .stop ?_ fun h' => absurd h'.1 (Int.not_lt.2 h)
    show (_ >>= _) = _; rw [hc, decide_eq_true h]; rfl
  refine .seq (o := ⟨τ, List.prefix_refl _⟩) ?_ ?_
  · show (_ >>= _) = _; rw [hc, decide_eq_false h]; rfl
  refine .declRead richest (.credit (pending.cell (word σ.storage richest)) rfl And.right
    fun v t hv hs => ?_)
  refine .assign richest fun u h₁ => .assign mostSent fun w h₂ => ?_
  have ho (j) : owed w j = owed t j :=
    (root_frame (by exact (by decide : "mostSent" ≠ "pendingWithdrawals")) h₂).trans
      (root_frame (by exact (by decide : "richest" ≠ "pendingWithdrawals")) h₁)
  refine .nil ⟨Int.not_le.1 h, hv ▸ (word_bounds v).2⟩ fun _ => ⟨⟨(ho _).trans
    ((read_save hs).trans hv), fun j hj => ?_, ?_,
    (root_frame (by decide) h₂).trans (read_save h₁), read_save h₂⟩, rfl⟩
  · exact (ho j).trans ((Moved.entry (p := mostSent) (d := σ.tx.msgValue.val) rfl
      (by decide) hv hs).others j hj)
  · refine (pending.frame (by decide) h₂).trans ((pending.frame (by decide) h₁).trans
      ((pending.sum_save _ _ _ _ hs).trans ?_))
    rw [hv]; exact (by omega : ∀ a b c : Int, a - b + (b + c) = a + c) _ _ _
/-- **The exact premise of `becomeRichest`**: a run that commits ends in a solvent state exactly if
the balance covers the pending withdrawals and `msg.value` when the body starts, for any sender. -/
theorem becomeRichest_solvent_iff {σ : State WithdrawalContract _} {o}
    (run : Prog.run σ outbid = .ok o) : Solvent o.st ↔ Funded σ := by
  obtain ⟨-, h, hb⟩ := (becomeRichest_ends σ).ok run
  unfold Solvent Funded; rw [h.sum, hb]
/-- The entry credits `msg.value`: from a solvent world every body starts `Funded`. -/
theorem funded_of_enter {s : World WithdrawalContract} {tx : TTx} {σ} (h : WorldSolvent s)
    (enter : s.enter tx = .ok σ) : Funded σ := by
  obtain ⟨b, hb, rfl⟩ := World.enter_ok enter
  show pending.sum (Storage.resetTransient s.storage) + tx.msgValue.val ≤ b.val
  rw [reset, hb]; exact Int.add_le_add_right h _
/-- **`becomeRichest` keeps the invariant**, from the world before the payment, which the entry
credits, to the world after the call. The old richest may be the sender. -/
theorem becomeRichest_keeps {s t : World WithdrawalContract} {tx : TTx} (h : WorldSolvent s)
    (run : Transacts s tx outbid t) : WorldSolvent t := by
  obtain ⟨σ, e, o, enter, hr, rfl⟩ := run
  exact worldSolvent_ofState.2 ((becomeRichest_solvent_iff hr).2 (funded_of_enter h enter))
/-- **The old richest calls again**: its own credit grows, and it stays the richest. -/
theorem becomeRichest_again {σ : State WithdrawalContract _} {o}
    (again : σ.tx.msgSender = word σ.storage richest) (run : Prog.run σ outbid = .ok o) :
    owed o.st.storage σ.tx.msgSender = owed σ.storage σ.tx.msgSender + σ.tx.msgValue.val ∧
      word o.st.storage richest = σ.tx.msgSender := by
  obtain ⟨-, h, -⟩ := (becomeRichest_ends σ).ok run
  exact ⟨again ▸ h.entry, Subtype.ext h.richest⟩

/-! ## The checked credit cannot overflow -/
/-- **When the credit overflows**, in any state: a call with `msg.value` above `mostSent` fails
exactly if the old richest's credit and `msg.value` do not fit in a word. The run reports the
overflow (solc's panic) as a revert. -/
theorem credit_overflows_iff {σ : State WithdrawalContract _}
    (above : readWord σ.storage mostSent < σ.tx.msgValue.val) :
    Prog.run σ outbid = .error .revert ↔
      Semantics.uintBound ≤ owed σ.storage (word σ.storage richest) + σ.tx.msgValue.val := by
  have h := becomeRichest_ends σ
  refine ⟨fun hr => Int.not_lt.1 fun fits => ?_, fun big => h.reverts fun h' => ?_⟩
  · obtain ⟨o, ho⟩ := h.iff.2 ⟨above, fits⟩; exact nomatch hr.symm.trans ho
  · exact Int.not_lt.2 big h'.2
/-- With `msg.value` credited, every credit plus `msg.value` is at most the balance, a word. -/
theorem Funded.fits {σ : State WithdrawalContract Γ} (h : Funded σ) (k : Word) :
    owed σ.storage k + σ.tx.msgValue.val < Semantics.uintBound := by
  have : owed σ.storage k ≤ _ := pending.le_sum σ.storage k; have := word_bounds σ.selfBalance
  unfold Funded at h; omega
/-- **So it does not overflow after a payment**: the body fails only for a `msg.value` too low. -/
theorem becomeRichest_commits_iff {σ : State WithdrawalContract _} (h : Funded σ) :
    (∃ o, Prog.run σ outbid = .ok o) ↔ readWord σ.storage mostSent < σ.tx.msgValue.val :=
  (becomeRichest_ends σ).iff.trans ⟨And.left, fun h' => ⟨h', h.fits _⟩⟩
/-- **The bound on balances** acts before the body: a call is entered exactly if the balance and
`msg.value` fit in a word. -/
theorem enter_iff {s : World WithdrawalContract} {tx : TTx} :
    (∃ σ, s.enter tx = .ok σ) ↔ s.balance.val + tx.msgValue.val < Semantics.uintBound := by
  have := word_bounds s.balance; have := word_bounds tx.msgValue
  refine ⟨fun ⟨σ, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨b, hb, -⟩ := World.enter_ok h; exact hb ▸ (word_bounds b).2
  · have hi : PrimTy.uint.inRange (s.balance.val + tx.msgValue.val) := decide_eq_true ⟨by omega, h⟩
    unfold World.enter; rw [PrimTy.ofInt?, dif_pos hi]; exact ⟨_, rfl⟩

/-! ## `withdraw` -/
/-- What `withdraw` did when it leaves the storage `t` and the balance `b`: the sender's credit is
0, and the balance falls by it, or stays when the sender is the contract. -/
structure Paid (σ : State WithdrawalContract Γ) (t : Storage WithdrawalContract) (b : Word) :
    Prop where
  funded : owed σ.storage σ.tx.msgSender ≤ σ.selfBalance.val
  entry : owed t σ.tx.msgSender = 0
  others : ∀ j, j ≠ σ.tx.msgSender → owed t j = owed σ.storage j
  sum : pending.sum t = pending.sum σ.storage - owed σ.storage σ.tx.msgSender
  balance : b.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - owed σ.storage σ.tx.msgSender
/-- Clearing the sender's credit and then paying it. -/
theorem Paid.of_save {σ : State WithdrawalContract Γ} {t : Storage WithdrawalContract} {v : Word}
    (hv : v.val = 0) (hs : σ.storage.save (pending.cell σ.tx.msgSender) (.prim v) = some t)
    (hp : σ.canPay σ.tx.msgSender (word σ.storage (pending.cell σ.tx.msgSender)) = true) :
    Paid σ t (σ.pay σ.tx.msgSender (owed σ.storage σ.tx.msgSender)).selfBalance := by
  have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  refine ⟨hf, (read_save hs).trans hv, fun j hj => ?_, ?_, pay_balance hf⟩
  · exact (Moved.entry (p := mostSent) (d := -owed σ.storage σ.tx.msgSender) rfl (by decide)
      (by rw [hv]; exact (Int.add_right_neg _).symm) hs).others j hj
  · rw [pending.sum_save _ _ _ _ hs, hv, Int.add_zero]
/-- The payment lowers the sum by the credit and the balance by at most the credit. -/
theorem Paid.solvent {σ : State WithdrawalContract Γ} {t b} (h : Paid σ t b) (hs : Solvent σ) :
    pending.sum t ≤ b.val := by
  have : 0 ≤ owed σ.storage σ.tx.msgSender := (bounds _ _).1; unfold Solvent at hs
  rw [h.sum, h.balance]; split <;> omega
/-- **`withdraw` in every state**: it commits exactly when the balance covers the sender's credit
and the recipient accepts it (`State.canPay`); otherwise it reverts. -/
theorem withdraw_ends (σ : State WithdrawalContract _) : Ends σ (fun σ => Prog.run σ withdrawal)
    (σ.canPay σ.tx.msgSender (word σ.storage (pending.cell σ.tx.msgSender)) = true)
    fun t => Paid σ t.storage t.selfBalance := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  refine Ends.call (args := .nil) rfl (.declRead (pending.cell σ.tx.msgSender)
    (.assign (pending.cell σ.tx.msgSender) fun t hs => .transfer fun hp _ => .of_save rfl hs hp))
/-- **`withdraw` keeps the invariant** on every run that commits, for every sender. -/
theorem withdraw_keeps {σ : State WithdrawalContract _} {o} (h : Solvent σ)
    (run : Prog.run σ withdrawal = .ok o) : Paid σ o.st.storage o.st.selfBalance ∧ Solvent o.st :=
  have paid := ((withdraw_ends σ).ok run).2; ⟨paid, paid.solvent h⟩
/-- The same from the world before the transaction to the world after it. -/
theorem withdraw_keeps_world {s t : World WithdrawalContract} {tx : TTx} (h : WorldSolvent s)
    (run : Transacts s tx withdrawal t) : WorldSolvent t := by
  obtain ⟨σ, e, o, enter, hr, rfl⟩ := run
  have hf := funded_of_enter h enter; have := PrimTy.uint_nonneg σ.tx.msgValue
  exact worldSolvent_ofState.2 (withdraw_keeps (σ := σ.withEnv e)
    (show pending.sum σ.storage ≤ σ.selfBalance.val by unfold Funded at hf; omega) hr).2
/-- **The balance covers each single credit.** -/
theorem balance_covers {σ : State WithdrawalContract Γ} (h : Solvent σ) (k : Word) :
    owed σ.storage k ≤ σ.selfBalance.val := Int.le_trans (pending.le_sum _ k) h
/-- **`withdraw` does not fail for lack of funds**: under the invariant its body commits exactly if
the recipient accepts the payment. A refusal is the one cause of failure left, and reverts. -/
theorem withdraw_commits_iff {σ : State WithdrawalContract _} (h : Solvent σ) :
    let ok := RecipientAccepts σ σ.tx.msgSender (word σ.storage (pending.cell σ.tx.msgSender))
    ((∃ o, Prog.run σ withdrawal = .ok o) ↔ ok) ∧
      (¬ ok → Prog.run σ withdrawal = .error .revert) := by
  have e := (canPay_iff σ σ.tx.msgSender (word σ.storage (pending.cell σ.tx.msgSender))).trans
    (and_iff_right (balance_covers h _))
  have he := withdraw_ends σ; exact ⟨he.iff.trans e, fun hn => he.reverts (mt e.1 hn)⟩

/-! ## With callbacks -/
/-- **The premise on the recipient**: `J` says exactly `Solvent`. `→` is what the recipient
guarantees of the storage and the balance when it returns; `←` makes `Solvent` owed when control
leaves. -/
def CalleeKeepsSolvent (J : StateInv WithdrawalContract) : Prop := ∀ g, J.holds g ↔ Solvent g
/-- `withdraw` keeps the invariant if the recipient does. `callee` is used at the transfer only,
after the credit is cleared and the payment made: `Solvent` holds there, and it is all that is known
of the state in which control returns, so `Paid` is not claimed. -/
theorem withdraw_keeps_callback {J : StateInv WithdrawalContract} (callee : CalleeKeepsSolvent J)
    {σ : State WithdrawalContract _} (h : Solvent σ) : AfterC J σ withdrawal Solvent := by
  refine afterC_call fun a ha => .det rfl (Ends.after (.declRead (pending.cell σ.tx.msgSender)
    (.nil trivial (.det rfl (Ends.after (.assign (pending.cell σ.tx.msgSender)
      fun t hs => .nil trivial ?_))))))
  refine afterC_transfer (Ends.after (.transfer fun hp => ?_)) fun t ht _ => (callee _).1 ht
  exact (callee _).2 ((Paid.of_save rfl hs hp).solvent h)

/-! ## Controls -/
/-- `n` is recorded for the account 1, which is the richest; `mostSent` is 0. -/
def book (n : Word) : Storage WithdrawalContract :=
  (((Storage.init _).save (pending.cell ⟨1, rfl⟩) (.prim n)).bind
    (·.save richest (.prim ⟨1, rfl⟩))).getD (Storage.init _)
theorem book_reads (n : Word) : pending.sum (book n) = n.val ∧ owed (book n) ⟨1, rfl⟩ = n.val ∧
    word (book n) richest = ⟨1, rfl⟩ ∧ readWord (book n) mostSent = 0 := by
  obtain ⟨s, hs⟩ := Storage.save_of_find
    (find_word (Storage.init WithdrawalContract) (p := pending.cell ⟨1, rfl⟩) rfl) (.prim n)
  obtain ⟨t, ht⟩ := Storage.save_of_find (find_word s (p := richest) rfl) (.prim ⟨1, rfl⟩)
  have e : book n = t := by unfold book; rw [hs, Option.bind_some, ht]; rfl
  have h₀ := pending.le_sum (Storage.init WithdrawalContract) ⟨1, rfl⟩
  have h₁ := (bounds (Storage.init WithdrawalContract) (pending.cell ⟨1, rfl⟩)).1
  have h := pending.sum_save _ _ _ _ hs; rw [pending.initial] at h h₀
  rw [e]; refine ⟨(pending.frame (by decide) ht).trans (by omega),
    (root_frame (by decide) ht).trans (read_save hs), Subtype.ext (read_save ht), ?_⟩
  exact (root_frame (by decide) ht).trans ((root_frame (by decide) hs).trans (by decide +kernel))
/-- `sender` calls the contract at 9, which holds `balance`, with `value`. -/
def start (env : TEnv WithdrawalContract [] Γ) (n balance value sender : Word) :
    State WithdrawalContract Γ :=
  { storage := book n, H := [], heap := Heap.empty, env, selfBalance := balance,
    tx := { msgSender := sender, selfAddress := ⟨9, rfl⟩, msgValue := value } }
/-- The account 1 calls `withdraw` with `n` recorded for it. -/ abbrev claim (n balance : Word) :=
  start (Γ := [.oldNet, .old]) ([], book n, ()) n balance ⟨0, rfl⟩ ⟨1, rfl⟩
/-- The contract at 9 holds `n`, all recorded for the account 1, and runs the body of its own
`becomeRichest` with `value`, which was not credited. -/
abbrev uncredited (n value : Word) := start (Γ := [.old]) (book n, ()) n n value ⟨9, rfl⟩
/-- **The invariant is needed**: 5 is recorded for the sender, the contract holds 3, and the
withdrawal reverts though the recipient accepts it. -/
theorem withdraw_unpaid : let σ := claim ⟨5, rfl⟩ ⟨3, rfl⟩
    owed σ.storage σ.tx.msgSender = 5 ∧ σ.selfBalance.val = 3 ∧
    (∀ amt, RecipientAccepts σ σ.tx.msgSender amt) ∧ ¬ Solvent σ ∧
      Prog.run σ withdrawal = .error .revert := by
  have h : owed (book ⟨5, rfl⟩) ⟨1, rfl⟩ = 5 := (book_reads _).2.1
  refine ⟨h, rfl, fun _ => rfl, fun hs => ?_, (withdraw_ends _).reverts fun hp => ?_⟩
  · exact absurd (h ▸ balance_covers hs ⟨1, rfl⟩ : (5 : Int) ≤ 3) (by decide)
  · exact absurd (h ▸ of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1 : (5 : Int) ≤ 3) (by decide)
theorem claim_solvent : Solvent (claim ⟨5, rfl⟩ ⟨5, rfl⟩) := Int.le_of_eq (book_reads _).1
/-- With 5 held, the same withdrawal commits. -/
theorem withdraw_paid : ∃ o, Prog.run (claim ⟨5, rfl⟩ ⟨5, rfl⟩) withdrawal = .ok o :=
  (withdraw_commits_iff claim_solvent).1.2 rfl
/-- **The premise on the recipient is needed**: a recipient that may leave any state (`J` is `True`)
can return from the same withdrawal with 5 recorded and no Ether, which is not solvent. -/
theorem callback_unrestricted : Reaches ⟨fun _ => True, true⟩ (claim ⟨5, rfl⟩ ⟨5, rfl⟩) withdrawal
    fun t => pending.sum t.storage = 5 ∧ t.selfBalance.val = 0 ∧ ¬ Solvent t := by
  have hp : (claim _ _).canPay ⟨1, rfl⟩ (word _ (pending.cell ⟨1, rfl⟩)) = true :=
    Bool.and_eq_true_iff.2 ⟨decide_eq_true (balance_covers claim_solvent ⟨1, rfl⟩), rfl⟩
  refine reaches_call (args := .nil) rfl ?_
  refine Ends.reaches (.declRead (pending.cell ⟨1, rfl⟩) (.nil trivial (Eq.refl _))) rfl ?_
  rintro _ rfl; refine Ends.reaches (R := fun t => ∃ u, t = State.withStorage _ u)
    (.assign (pending.cell ⟨1, rfl⟩) fun u _ => .nil trivial ⟨u, rfl⟩) rfl ?_
  rintro _ ⟨u, rfl⟩
  refine .cons (.transferResume (st := book ⟨5, rfl⟩) (nt := []) (sb := ⟨0, rfl⟩) rfl
    (if_pos hp) trivial trivial) (.nil fun _ =>
      ⟨(book_reads ⟨5, rfl⟩).1, rfl, fun h => ?_⟩)
  exact absurd (Int.le_trans (Int.le_of_eq (book_reads ⟨5, rfl⟩).1.symm) h : (5 : Int) ≤ 0)
    (by decide)
/-- **`Solvent` alone is not enough**: the contract holds and owes 5 and sends itself 5, not
credited. The call commits with the same balance, and the invariant breaks. -/
theorem selfCall_breaks : let σ := uncredited ⟨5, rfl⟩ ⟨5, rfl⟩
    σ.tx.msgSender = σ.tx.selfAddress ∧ Solvent σ ∧
      ∃ o, Prog.run σ outbid = .ok o ∧ o.st.selfBalance = σ.selfBalance ∧ ¬ Solvent o.st := by
  have ⟨hs, ho, hr, hm⟩ := book_reads ⟨5, rfl⟩
  obtain ⟨o, run⟩ := (becomeRichest_ends (uncredited ⟨5, rfl⟩ ⟨5, rfl⟩)).iff.2
    ⟨by show readWord (book _) mostSent < 5; rw [hm]; decide,
      by show owed (book _) (word (book _) richest) + 5 < _; rw [hr, ho]; decide⟩
  refine ⟨rfl, Int.le_of_eq hs, o, run, ((becomeRichest_ends _).ok run).2.2, fun h => ?_⟩
  have : pending.sum (book _) + 5 ≤ 5 := (becomeRichest_solvent_iff run).1 h
  rw [hs] at this; exact absurd this (by decide)
/-- The largest word. -/ def top : Word := ⟨2 ^ 256 - 1, by decide +kernel⟩
/-- **Without the credit the invariant does not exclude the overflow**: the contract holds and owes
the largest word, and a `msg.value` of 1 that was not credited makes `becomeRichest` revert. -/
theorem uncredited_overflows : let σ := uncredited top ⟨1, rfl⟩
    Solvent σ ∧ readWord σ.storage mostSent < σ.tx.msgValue.val ∧
      Prog.run σ outbid = .error .revert := by
  have ⟨hs, ho, hr, hm⟩ := book_reads top
  have above : readWord (book top) mostSent < 1 := by rw [hm]; decide
  refine ⟨Int.le_of_eq hs, above, (credit_overflows_iff above).2 ?_⟩
  show _ ≤ owed (book _) (word (book _) richest) + 1; rw [hr, ho]
  exact (by decide +kernel : Semantics.uintBound ≤ top.val + 1)
/-- Uses every theorem it names, so that one pin covers their axioms. -/ theorem pinned : True := by
  have := @constructor_establishes; have := @becomeRichest_ends; have := @becomeRichest_solvent_iff
  have := @becomeRichest_keeps; have := @becomeRichest_again; have := @credit_overflows_iff
  have := @becomeRichest_commits_iff; have := @enter_iff; have := @withdraw_ends
  have := @withdraw_keeps; have := @withdraw_keeps_world; have := @withdraw_commits_iff
  have := @withdraw_keeps_callback; have := withdraw_unpaid; have := withdraw_paid
  have := callback_unrestricted; have := selfCall_breaks; have := uncredited_overflows; trivial
/-- info: 'Solidity.Examples.SumInvariants.Withdrawal.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.Withdrawal
