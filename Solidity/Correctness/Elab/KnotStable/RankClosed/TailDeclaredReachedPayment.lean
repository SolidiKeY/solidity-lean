import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredReached

/-! # Loop payment at the reached declared-call tail

`declaredResult` compares the result request on the aligned prepared arguments
with the original call hoist, for both result shapes. `chargeBounds` supplies
the payment bounds consumed by `TailDeclaredReached.lexBelow`. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment
open Semantics ElabV2 ElabV3 ElabAgree HoistCallTailDecreases
open LoopPayment TailCodings StatementLexLift

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args args' : List RawExpr}

private theorem aligned_le (keep : OutputsKeep R) (aligned : Aligned R args args') :
    exprPotentials hoistWeights args' ≤ exprPotentials hoistWeights args := by
  induction aligned with
  | nil => exact Nat.le_refl _
  | cons head _ tail =>
    have headLe := head.elim (fun eq => Nat.le_of_eq (congrArg hoistLoops eq)) (output_powers keep)
    simp only [exprPotentials]
    exact Nat.max_le.mpr ⟨Nat.le_trans headLe (Nat.le_max_left _ _), Nat.le_trans tail (Nat.le_max_right _ _)⟩

/-- The guarded declared result pays only for its prepared arguments, whether
it allocates a scalar result or uses the no-result-slot form. -/
theorem declaredResult (keep : OutputsKeep R) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (_ : Dispatched C sc f args) (_ : f ≠ callValueName) (_ : Declared sc f)
    (aligned : Aligned R args args') (_ : Prepared R args args') (_ : args'.length ≤ args.length)
    (_ : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    payment (.callRet f args' res w false false resNew false) sc ≤ payment (.hoist (.call f args)) sc := by
  simpa only [payment, exprPotential] using
    Nat.le_trans (aligned_le keep aligned) (Nat.le_add_left _ (hoistWeights.call f))

/-- The declared tail's charge bounds for `TailDeclaredReached.lexBelow`. -/
theorem chargeBounds (keep : OutputsKeep R) :
    TailDeclaredReached.Bounds C R sc f args (fun i => payment i sc ≤ payment (.hoist (.call f args)) sc) where
  argument a i _ _ mem req := by
    have low := stays_nat_iff.mp (requests_stays (sc := sc) (sc' := sc) keep req)
    exact Nat.le_trans low (part_potential_le hoistWeights (.call f args) a mem)
  lateCopy T y x _ _ _ _ := by
    have free : payment (.stmt (.declMemory T y (some (.name x)))) sc = 0 := rfl
    rw [free]
    exact Nat.zero_le _
  declaredResult _ res w resNew := declaredResult keep res w resNew

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment.declaredResult' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment.chargeBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chargeBounds

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment
