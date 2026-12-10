import Solidity.Correctness.Elab.HoistWriteCongruence
import Solidity.Correctness.Elab.KnotStable.HoistConditional

/-! Conditional assignment entry-cut agreement from reached callback decreases. -/
namespace Solidity.ElabAgree.HoistAssignmentEntry

open Semantics

attribute [local irreducible] hoistWith

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The singleton callback survives a strict cut at its actual reader scope.
The equality includes errors, contexts, counters and the call memo. -/
theorem singleton_cut_agree (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : DecodeKnot C) (sc : ElabScope) (l value : RawExpr)
    (below : WellFoundedRelation.rel (μ (.stmt (.assign l value)) sc) level) :
    Agree sc ((callBodyRec C k).elabStmtsP [.assign l value])
      ((callBodyRec C (ElabV2.cut μ level k)).elabStmtsP [.assign l value]) := by
  change Agree sc (elabStmtsPWith C (fun s => k (.stmt s)) [.assign l value])
    (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) [.assign l value])
  apply elabStmtsPWith_agree
  intro s hs st memo
  simp only [List.mem_singleton] at hs
  subst s
  simp only [ElabV2.cut, if_pos below]
  rfl

/-- Specialization of the published assignment congruence. Its output premises
are scope-wide `Out` witnesses; no whole-entry stability is assumed. The rank
and its strict decreases remain obligations of the caller. -/
theorem knotF_assign_cut_agree (μ : ElabV2.Call → ElabScope → α)
    (k : DecodeKnot C) (sc : ElabScope) (l r : RawExpr)
    (rhsBelow : ∀ st memo site,
      DecodeReached k (fun K => (callBodyRec C K).hoist r) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) (μ (.hoist (.assign l r)) sc))
    (writeBelow : ∀ rhs ec captured,
      Out sc ((callBodyRec C k).hoist r) rhs → Out sc ctx ec →
      Out sc (if storageMappingAlias? C ec l then forceArg C rhs.2
        else captureExpr C rhs.2) captured →
      WellFoundedRelation.rel (μ (.stmt (.assign l captured.2)) sc)
        (μ (.hoist (.assign l r)) sc)) :
    Agree sc (knotF C k (.hoist (.assign l r)))
      (knotF C (ElabV2.cut μ (μ (.hoist (.assign l r)) sc) k)
        (.hoist (.assign l r))) := by
  apply hoistWith_assign_agree C
  · intro st memo
    exact decodeActualHoist_cut_run C μ _ k r sc st memo (rhsBelow st memo)
  · intro rhs ec captured hr he hc
    exact singleton_cut_agree C μ _ k sc l captured.2
      (writeBelow rhs ec captured hr he hc)

/-- Entry-cut agreement from linked successful prefixes. Only RHS trace sites
and the singleton write reached after the actual alias-selected capture need
strict decreases. A refusal before the write imposes no write obligation. -/
theorem knotF_assign_cut_run (μ : ElabV2.Call → ElabScope → α)
    (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (l r : RawExpr)
    (rhsBelow : ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist r) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) (μ (.hoist (.assign l r)) sc))
    (writeBelow : ∀ rhs st₁ memo₁ ec st₂ memo₂ captured st₃ memo₃,
      (callBodyRec C k).hoist r sc st memo = .ok ((rhs, st₁), memo₁) →
      ctx sc st₁ memo₁ = .ok ((ec, st₂), memo₂) →
      (if storageMappingAlias? C ec l then forceArg C rhs.2 else captureExpr C rhs.2)
        sc st₂ memo₂ = .ok ((captured, st₃), memo₃) →
      WellFoundedRelation.rel (μ (.stmt (.assign l captured.2)) sc)
        (μ (.hoist (.assign l r)) sc)) :
    knotF C (ElabV2.cut μ (μ (.hoist (.assign l r)) sc) k)
        (.hoist (.assign l r)) sc st memo =
      knotF C k (.hoist (.assign l r)) sc st memo := by
  change hoistWith C (callBodyRec C (ElabV2.cut μ _ k)) (.assign l r) sc st memo =
    hoistWith C (callBodyRec C k) (.assign l r) sc st memo
  have hlift : (liftM (RawExpr.assign l r).foldConst : ElabM RawExpr) =
      pure (.assign l r) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  apply HoistConditional.bind_run sc st memo
    _ _ _ _ (decodeActualHoist_cut_run C μ _ k r sc st memo rhsBelow).symm
  intro rhs st₁ memo₁ hr
  apply HoistConditional.bind_run sc st₁ memo₁ _ _ _ _ rfl
  intro ec st₂ memo₂ he
  split <;> rename_i selected
  all_goals
    apply HoistConditional.bind_run sc st₂ memo₂ _ _ _ _ rfl
    intro captured st₃ memo₃ hc
    apply HoistConditional.bind_run sc st₃ memo₃ _ _ _ _
      ((singleton_cut_agree C μ _ k sc l captured.2
        (writeBelow rhs st₁ memo₁ ec st₂ memo₂ captured st₃ memo₃ hr he
          (by simpa only [selected, if_true, if_false] using hc))) st₃ memo₃).symm
    intros
    rfl

end Solidity.ElabAgree.HoistAssignmentEntry
