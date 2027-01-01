import Solidity.Typing.CleanTailFlow.Accepts
import Solidity.Typing.CleanTailFlow.Leaves

/-!
# The flow-sensitive clean-tail check is sound

Statement by statement (`Stmt.keeps_flow`), as `Stmt.keeps_ct`
(`Typing/CleanTailRun.lean`).
-/

namespace Solidity

variable {C : Contract}

mutual

theorem Stmt.keeps_flow : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → (outer : Bool) → (D : List Bool) →
    FlowOK D (Stmt.runR s) (s.flow outer D)
  | _, _, .assign l r, _, _ => flow_assign l r
  | _, _, .rebind i r, _, _ => flow_rebind i r
  | _, _, .assignLocal i r, _, _ => .keep (goes_assignLocal i r)
  | _, _, .declLocal p _ init, _, _ => .keep (goes_declLocal p init)
  | _, _, .declStorage _ _ none, _, _ => .keep fun _ _ hσ h => by
    cases h
    exact ⟨hσ.push nofun, fun _ => Storage.Grows.refl _⟩
  | _, _, .declStorage _ _ (some r), _, _ => flow_declStorage r
  | _, _, .opAssign op _ _ l r, _, _ => flow_opAssign op l r
  | _, _, .incDec op _ l, _, _ => flow_incDec op l
  | _, _, .pushOpAssign op _ _ b r, _, _ => flow_pushOpAssign op b r
  | _, _, .pushIncDec op _ b, _, _ => flow_pushIncDec op b
  | _, _, .assignIncDec i op _ l _, _, _ => flow_assignIncDec i op l
  | _, _, .assignLocalPush i b, _, _ => flow_assignLocalPush i b
  | _, _, .push b v _, _, _ => .write (goes_push b v)
  | _, _, .pop b, _, _ => flow_pop b
  | _, _, .transfer r a, _, _ => .keep (goes_transfer r a)
  | _, _, .send pv r a _, _, _ => .keep (goes_send pv r a)
  | _, _, .declMem R _ init _ hm, _, _ => .keep (goes_declMem R init hm)
  | _, _, .rebindMem i r, _, _ => .keep (goes_rebindMem i r)
  | _, _, .assignFromMem l p, _, _ => flow_assignFromMem l p
  | _, _, .assignMem l r, _, _ => .keep (goes_assignMem l r)
  | _, _, .delete l, _, _ => flow_delete l
  | _, _, .deleteMem p _, _, _ => .keep (goes_deleteMem p)
  | _, _, .assignNew (.store l) n hn, _, _ => flow_assignNew_store l n hn
  | _, _, .assignNew (.mem l) n hn, _, _ => .keep (goes_assignNew_mem l n hn)
  | _, _, .require _, _, _ => .keep (goes_check fun _ => rfl)
  | _, _, .assert _, _, _ => .keep (goes_check fun _ => rfl)
  | _, _, .revert, _, _ | _, _, .assumeFalse, _, _ => .keep fun _ _ _ h => nomatch h
  | _, _, .revertData _, _, _ => .keep fun _ _ _ h => by
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
  | _, _, .callRec .., _, _ => nofun
  | _, _, .callReceiver .., _, _ | _, _, .callReceiverPush .., _, _ | _, _, .tryCall .., _, _
  | _, _, .catchData .., _, _ => .whole (Stmt.keeps_ct _ _)
  | _, _, .ite c thn els, o, D => fun q e => by
    change Flow.either _ _ (thn.flow o D) (els.flow o D) = _ at e
    have h₁ := thn.keeps_flow o D
    have h₂ := els.keeps_flow o D
    cases e₁ : thn.flow o D with
    | none => rw [e₁] at e; cases e
    | some q₁ =>
      cases e₂ : els.flow o D with
      | none => rw [e₁, e₂] at e; cases e
      | some q₂ =>
        rw [e₁, e₂] at e
        cases e
        exact .ite c thn.ext els.ext (h₁ _ e₁) (h₂ _ e₂)
  | _, _, .call _ args ret body, o, D => fun q e => by
    change Flow.call D ret _ (body.flow _ _) = _ at e
    unfold Flow.call at e
    split at e
    · cases e
    · rename_i hb
      cases e
      exact .call args ret body.ext (body.keeps_flow _ _ _ hb)
  | _, _, .loop _ c body, _, _ => fun _ => .loop_flow c body.ext (body.keeps_flow _) _
  | _, _, .block body, o, D => fun q e => by
    change Flow.drop _ (body.flow o D) = _ at e
    unfold Flow.drop at e
    split at e
    · cases e
    · rename_i hb
      cases e
      exact (body.keeps_flow o D _ hb).drop body.ext

theorem Prog.keeps_flow : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → (outer : Bool) → (D : List Bool) →
    FlowOK D (Prog.runR P) (P.flow outer D)
  | _, _, .nil, _, _ => .keep (.same fun _ _ h => by cases h; rfl)
  | _, _, .cons s P, o, D => fun q e => by
    change Flow.seq (s.flow o D) (P.flow o) = _ at e
    unfold Flow.seq at e
    split at e
    · cases e
    rename_i hs
    split at e
    · cases e
    · rename_i hP
      cases e
      exact .seq (s.keeps_flow o D _ hs) (P.keeps_flow o _ _ hP)

end

/-- **Clean tails are kept** by a program the check accepts. -/
theorem Prog.run_cleanTail_flow {Γ Γ' : Ctx} (P : Prog C Γ Γ') (hP : P.exposesNoneFlow = true)
    {σ : State C Γ} (hσ : σ.storage.CleanTail) (hΓ : Γ.hasAlias = false) {o : Out C σ.H Γ'}
    (h : P.run σ = .ok o) : o.st.storage.CleanTail := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hP
  exact (P.keeps_flow false [] q hq σ o ⟨hσ, .of_all _ (env_noAlias _ hΓ _)⟩ h).1.1

/-- The goal `cleanTailFlowCheck` (`Goals/CleanTailFlowCheck.lean`), spelled out:
the core does not import goals. -/
theorem CleanTailFlow.clean_tail_flow_check {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ') :
    (P.exposesNone = true → P.exposesNoneFlow = true) ∧
    (P.exposesNoneFlow = true → ∀ (σ : State C Γ), σ.storage.CleanTail → Γ.hasAlias = false →
      ∀ (o : Out C σ.H Γ'), P.run σ = .ok o → o.st.storage.CleanTail) :=
  ⟨P.exposesNoneFlow_of_exposesNone, fun hP _ hσ hΓ _ h => P.run_cleanTail_flow hP hσ hΓ h⟩

end Solidity
