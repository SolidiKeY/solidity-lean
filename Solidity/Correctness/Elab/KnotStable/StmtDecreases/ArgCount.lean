import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation

/-! Size bounds for call-argument preparation and successful list traversals. -/
namespace Solidity.ElabAgree.StmtDecreases
open ElabControlProof

variable {C : Contract} [FreshNames]

omit [FreshNames] in
/-- A loop whose steps each add at most one adds at most the length of its list. -/
theorem obs_count {α β : Type} (size : β → Nat) (f : α → β → ElabM (ForInStep β)) (xs : List α)
    (step : ∀ a b, Obs (f a b) fun r => size r.value ≤ size b + 1) (b : β) :
    Obs (forIn xs b f) fun r => size r ≤ size b + xs.length := by
  induction xs generalizing b with
  | nil => exact obs_pure (Nat.le_refl _)
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine obs_bind (step a b) fun r here => ?_
    cases r with
    | done => exact obs_pure (by simp only [ForInStep.value, List.length_cons] at *; omega)
    | yield b =>
      intro sc st m out st' m' run
      have count := ih b sc st m out st' m' run
      simp only [ForInStep.value, List.length_cons] at *
      omega

/-- Successful argument preparation returns at most the original argument count. -/
theorem prepared_count (H : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) fun out => out.2.length ≤ args.length :=
  HoistCallTailDecreases.prepared_length H stmt f args

end Solidity.ElabAgree.StmtDecreases
