import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowNativeExpression
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- The arithmetic continuation consumes a pending operand with its actual
value and leaves the state reached by operand evaluation intact. -/
theorem pending_native_product {E : Env} {Γ : RCtx} (s : StageState E Γ) (t : EMState E Γ) :
    let left : Candidate.SVal E.layout (.int (native256 false)) := .wideInt true (.int 7 (by decide))
    let right : Source.Val E.layout (.int (native256 false)) := .int 3 (by decide)
    let result : Source.Val E.layout (.int (native256 false)) := .int 21 (by decide)
    ((executeNativeExpression true (StageOperation.binary .mul left (embed right))).run.run s) =
      (.ok (some (.val (.wideInt false result))), s) ∧
    (sourceArithmetic true (.binary .mul (.int 7 (by decide)) right)).run t = (.ok (.val result), t) := ⟨rfl, rfl⟩

/-- The original divide-by-zero payload and the whole reached state are preserved. -/
theorem native_division_halt {E : Env} {Γ : RCtx} (s : StageState E Γ) :
    let left : Candidate.SVal E.layout (.int (native256 true)) := .wideInt true (.int 7 (by decide))
    let right : Candidate.SVal E.layout (.int (native256 true)) := embed (.int 0 (by decide))
    ((executeNativeExpression false (StageOperation.binary .div left right)).run.run s) =
      (.error (.source (.revert (panicData .divZero))), s) := rfl

#print axioms nativeOperand_eq_project_native
#print axioms StageOperation.toNative_eq_project_native
#print axioms executeNativeExpression_agrees
#print axioms evalNativeUnary_source
#print axioms evalNativeBinary_source
#print axioms evalNativeShift_source
#print axioms pending_native_product
#print axioms native_division_halt

end Solidity.Examples.Lowering.Total.OperationOverflowNativeExpression
