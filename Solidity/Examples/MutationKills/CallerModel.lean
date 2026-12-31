import Solidity.Calculus.Surface
import Solidity.Theory.CallerModel.Static

/-!
# Mutation kills: the caller model

Each theorem states a property of a definition of `Calculus/CallerModel.lean` or
`Calculus/CallerModelValid.lean` that fails under a one-change mutant of that
definition (protocol of `docs/audits/direction-tools/mutation-run/`), although the
caller-model modules and the re-entrancy examples still checked under it.  For
`send_staticOnly_storage` and `try_staticOnly_storage` they did so once the proof terms
that name the changed premise were adapted; their statements stayed true.
-/

namespace Solidity.Examples.MutationKills.CallerModel

variable {C : Contract}

/-! ## What a callback sees and leaves -/

/-- **A callback is a transaction sent to the contract, without value**: when nothing in
an entry hands control back to a callee (a payment may, only under `J.pay`), its callback
leaves the storage, ledger and balance that its run leaves, started from the contract's
storage, ledger and balance. -/
theorem call_iff_run {R : Reentry C} {J : StateInv C} {f : R.Entry}
    (hf : Prog.callsBack J.pay (R.body f) = false) {g g' : State C []} :
    R.Call J f g g' ↔ ∃ (tx : TTx) (o : Out C [] []), tx.selfAddress = g.tx.selfAddress ∧
      tx.msgValue.1 = 0 ∧
      Prog.run
        ({ storage := g.storage, H := [], heap := Heap.empty, env := (), net := g.net,
           selfBalance := g.selfBalance, tx := tx } : State C []) (R.body f) = .ok o ∧
      g'.storage = o.st.storage ∧ g'.net = o.st.net ∧ g'.selfBalance = o.st.selfBalance ∧
      g' = g.havoc g'.storage g'.net g'.selfBalance := by
  constructor
  · rintro ⟨tx, o, ha, hv, hr, rfl⟩
    refine ⟨tx, o, ha, hv, ?_, rfl, rfl, rfl, rfl⟩
    have e := ExecP.eq_run hr hf
    revert e
    unfold Reentry.frame
    cases Prog.run _ (R.body f) with
    | error _ => exact fun e => nomatch e
    | ok _ => intro e; cases e; rfl
  · rintro ⟨tx, o, ha, hv, hr, hs, hn, hb, hg⟩
    refine ⟨tx, o, ha, hv, ?_, by rw [hg, hs, hn, hb]⟩
    have h := ExecP.of_run (J := J) (τ := Reentry.frame g tx) hf
    unfold Reentry.frame at h ⊢
    rwa [hr] at h

/-! ## Nested callbacks -/

/-- A contract with one `uint`. -/
def Cell : Contract := contract!{ uint x; }

section

local instance : InContract := ⟨Cell⟩

open scoped Scoped

/-- `Cell`'s one entry pays its caller, so its callee may call back in turn. -/
def pays : Reentry Cell where
  Entry := Unit
  body := fun _ => sol{ payable(msg.sender).transfer(0); }
  guarded := fun _ => false
  held := fun _ => False

/-- **A callback that pays is itself called back**: with the trivial invariant
and payments that call back, re-entering `pays` may leave any storage, ledger and balance,
because its payment hands control to a nested callee. -/
theorem reach_nested (st : Storage Cell) (nt : Ledger) (sb : PrimTy.uint.Denote) :
    pays.Reach (Invariant.top.fml.stateInv true) (State.init Cell)
      ((State.init Cell).havoc st nt sb) :=
  .tail (.refl _) ⟨(), .inl rfl, {}, _, rfl, rfl,
    .cons (ExecS.transferResume (st := st) (nt := nt) (sb := sb) rfl rfl (by trivial) (by trivial))
      .nil,
    rfl⟩

end

/-! ## A static callee leaves the storage unchanged -/

/-- **A callee limited to static calls leaves the storage unchanged through a
`send`**, whether the payment succeeds or fails. -/
theorem send_staticOnly_storage {J : StateInv C} {Γ : Ctx} {σ : State C Γ}
    {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint} {full : Bool} {o : Out C σ.H Γ}
    (h : ExecSM .staticOnly J σ (.send pv r a full) (.ok o)) : o.st.storage = σ.storage := by
  generalize hc : (COut.ok o : COut C σ.H Γ) = c at h
  cases h with
  | det _ =>
    change _ = COut.ofRes (TRun.send pv r a σ) at hc
    rcases TRun.send_cases pv r a σ with ⟨e, he⟩ | ⟨o₁, ht, he⟩ | he <;> rw [he] at hc <;> cases hc
    · exact (TRun.transfer_storage ht : o₁.st.storage = _)
    · rfl
  | sendFailed _ _ | sendRefused _ _ => cases hc; rfl
  | sendResume _ ht _ _ hA => cases hc; exact hA.1.trans (TRun.transfer_storage ht)
  | sendHalt _ _ | sendViolated _ _ _ => cases hc

/-- **A callee limited to static calls leaves the storage unchanged through a
`try`** of an external call, here with empty clauses. -/
theorem try_staticOnly_storage {J : StateInv C} {Γ ρ κ ps Γf : Ctx} {σ : State C Γ}
    {call : ExtCall C Γ} {rets : Binders ρ} {code : CodeBinder κ} {sargs : Args C Γ ps}
    {sbody : Prog C (ρ ++ ps) Γf} {o : Out C σ.H Γ}
    (h : ExecSM .staticOnly J σ
      (.tryCall call rets .nil .nil code .nil .nil sargs sbody false) (.ok o)) :
    o.st.storage = σ.storage := by
  generalize hc : (COut.ok o : COut C σ.H Γ) = c at h
  cases h with
  | det hf => cases hf
  | tryRevert | tryDecode _ | tryViolated _ => cases hc
  | tryOk _ _ hA _ hP _ => cases hP; cases hc; exact hA.1
  | tryError _ hP | tryPanic _ hP | tryOther _ hP => cases hP; cases hc; rfl

/-! ## The order -/

/-- `none < staticOnly < nonReentrant R < any`, each step strict: `≤` puts the callee that
may do less on the left. -/
theorem le_chain (R : Reentry C) :
    ((CallerModel.none : CallerModel C) ≤ .staticOnly ∧
        ¬ (CallerModel.staticOnly : CallerModel C) ≤ .none) ∧
      ((CallerModel.staticOnly : CallerModel C) ≤ .nonReentrant R ∧
        ¬ CallerModel.nonReentrant R ≤ .staticOnly) ∧
      (CallerModel.nonReentrant R ≤ .any ∧
        ¬ (CallerModel.any : CallerModel C) ≤ .nonReentrant R) :=
  ⟨⟨.none _, fun h => nomatch h⟩, ⟨.staticNr R, fun h => nomatch h⟩,
    ⟨.any _, fun h => nomatch h⟩⟩

/-! ## Polarity -/

/-- A first-order formula has no modality, so it stands at either polarity: as a
precondition or as a postcondition of a formula `ValidM.weaken` applies to. -/
theorem posModal_of_FO : (p : Bool) → {Γ : Ctx} → (φ : Fml C Γ) → φ.FO = true →
    φ.posModal p = true
  | _, _, .tt, _ | _, _, .eq _ _, _ | _, _, .wellFormed _, _ => rfl
  | p, _, .not φ, h => posModal_of_FO (!p) φ h
  | p, _, .and φ ψ, h => by
    have h' := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨posModal_of_FO p φ h'.1, posModal_of_FO p ψ h'.2⟩
  | p, _, .imp φ ψ, h => by
    have h' := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨posModal_of_FO (!p) φ h'.1, posModal_of_FO p ψ h'.2⟩
  | p, _, .all _ _ φ, h => posModal_of_FO p φ h
  | _, _, .upd .., h | _, _, .modal .., h | _, _, .havoc _, h | _, _, .bind .., h
  | _, _, .anon .., h | _, _, .allocAll .., h | _, _, .grow _, h => nomatch h

/-- info: 'Solidity.Examples.MutationKills.CallerModel.call_iff_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_iff_run
/-- info: 'Solidity.Examples.MutationKills.CallerModel.reach_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_nested
/-- info: 'Solidity.Examples.MutationKills.CallerModel.send_staticOnly_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms send_staticOnly_storage
/-- info: 'Solidity.Examples.MutationKills.CallerModel.try_staticOnly_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms try_staticOnly_storage
/-- info: 'Solidity.Examples.MutationKills.CallerModel.le_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms le_chain
/-- info: 'Solidity.Examples.MutationKills.CallerModel.posModal_of_FO' depends on axioms: [propext] -/
#guard_msgs in #print axioms posModal_of_FO

end Solidity.Examples.MutationKills.CallerModel
