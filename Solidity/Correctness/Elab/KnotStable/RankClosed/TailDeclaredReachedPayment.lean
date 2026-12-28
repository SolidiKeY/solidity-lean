import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredReached
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailPreparationPayment

/-! # Loop payment at the reached declared-call tail

`declaredResult` compares the result request on the aligned prepared arguments
with the original call hoist, for both result shapes. `chargeBounds` supplies
the payment bounds consumed by `TailDeclaredReached.lexBelow`. Both assume
`LoopPayment.OutputsKeep R`; the strict trailing bounds of `lexBelow` are not proved here. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment
open Semantics ElabV2 ElabV3 ElabAgree HoistCallTailDecreases
open LoopPayment TailCodings StatementLexLift

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args args' : List RawExpr}

/-- The guarded declared result pays only for its prepared arguments, whether
it allocates a scalar result or uses the no-result-slot form. Each of them costs
no more than a source argument. -/
theorem declaredResult (keep : OutputsKeep R) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (_ : Dispatched C sc f args) (_ : f ≠ callValueName) (_ : Declared sc f)
    (_ : Aligned R args args') (prepared : Prepared R args args') (_ : args'.length ≤ args.length)
    (_ : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    payment (.callRet f args' res w false false resNew false) sc ≤ payment (.hoist (.call f args)) sc := by
  have low : exprPotentials hoistWeights args' ≤ exprPotentials hoistWeights args :=
    potentials_le _ _ _ fun b hb => (prepared b hb).elim (argument_le _)
      fun ⟨_, ha, out⟩ => Nat.le_trans (output_powers keep out) (argument_le _ ha)
  simpa only [payment, exprPotential] using Nat.le_trans low (Nat.le_add_left _ (hoistWeights.call f))

/-- The declared tail's charge bounds for `TailDeclaredReached.lexBelow`. -/
theorem chargeBounds (keep : OutputsKeep R) :
    TailDeclaredReached.Bounds C R sc f args (fun i => payment i sc ≤ payment (.hoist (.call f args)) sc) where
  argument _ _ call ordinary mem req :=
    stays_nat_iff.mp (TailPreparationPayment.argument keep call ordinary mem req)
  lateCopy T y x call ordinary on known :=
    stays_nat_iff.mp (TailPreparationPayment.lateCopy T y x call ordinary on known)
  declaredResult _ res w resNew := declaredResult keep res w resNew

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment.declaredResult' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment.chargeBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chargeBounds

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredReachedPayment
