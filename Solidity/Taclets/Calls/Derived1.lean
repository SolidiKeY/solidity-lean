import Solidity.Solkey.Taclets.Calls
import Solidity.Calculus.Closers
import Solidity.Taclets.Calls.Bitwise

/-! `taclets/Calls.sol` derived by `⊢` (part 1): a function also in `TestSuite.sol` keeps
the proof script of the one of the same name (`Solidity/TestSuite/Derived*.lean`);
the others by `sol_prove`, but `bitXorSymbolic`, whose leaves read `^` symbolically
(`Bitwise.lean`).  `bitXorAverage` is refuted (`Refuted.lean`). -/

open Solidity
open scoped Scoped

/-- `sol_close`'s last alternative, with the `^` laws of `Bitwise.lean` for the
arithmetic: a leaf of `bitXorSymbolic`. -/
local macro "calls_xor_leaf" : tactic => `(tactic| (
  sol_close_unwrap
  intro σ
  sol_close_eval
  all_goals sol_close_saturate
  all_goals (try sol_close_landed)
  all_goals try (intros; sol_close_reads_all)
  all_goals try (subst_vars; sol_close_reads_all)
  all_goals (try intros)
  all_goals (try simp only [Close.exists_unit, Close.forall_unit, Close.exists_const_type,
      Close.forall_const_type] at *)
  all_goals (try sol_close_witness)
  all_goals (repeat' (first | intro _ | apply And.intro))
  all_goals first
    | omega
    | grind [Taclets.Calls.uintBitwise_xor_zero_right, Taclets.Calls.uintBitwise_xor_zero_left,
        Taclets.Calls.uintBitwise_xor_self]))

theorem Solkey.Taclets.Calls.indexParameter.proved : ⊢ Solkey.Taclets.Calls.indexParameter.problem := by
  sol_prove (steps := 256)

theorem Solkey.Taclets.Calls.storageStructParameter.proved : ⊢ Solkey.Taclets.Calls.storageStructParameter.problem := by
  sol_prove (steps := 256)

theorem Solkey.Taclets.Calls.storageMappingParameter.proved : ⊢ Solkey.Taclets.Calls.storageMappingParameter.problem := by
  sol_prove (steps := 256)

theorem Solkey.Taclets.Calls.pinWithInequality.proved : ⊢ Solkey.Taclets.Calls.pinWithInequality.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.payableAddressParameter.proved : ⊢ Solkey.Taclets.Calls.payableAddressParameter.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.namedArgumentsBindByName.proved : ⊢ Solkey.Taclets.Calls.namedArgumentsBindByName.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.bitAndOneValues.proved : ⊢ Solkey.Taclets.Calls.bitAndOneValues.problem := by
  sol_prove (steps := 128)

theorem Solkey.Taclets.Calls.bitAndGeneralValues.proved : ⊢ Solkey.Taclets.Calls.bitAndGeneralValues.problem := by
  sol_prove (steps := 128)

sol_auto_theorem Solkey.Taclets.Calls.bitAndSymbolic.proved : ⊢ Solkey.Taclets.Calls.bitAndSymbolic.problem

theorem Solkey.Taclets.Calls.bitAndOperandEvaluation.proved : ⊢ Solkey.Taclets.Calls.bitAndOperandEvaluation.problem := by
  sol_prove (steps := 128)

theorem Solkey.Taclets.Calls.bitXorGeneralValues.proved : ⊢ Solkey.Taclets.Calls.bitXorGeneralValues.problem := by
  sol_prove

sol_auto_theorem Solkey.Taclets.Calls.bitXorSymbolic.proved :
    ⊢ Solkey.Taclets.Calls.bitXorSymbolic.problem := by
  calls_xor_leaf

theorem Solkey.Taclets.Calls.bitXorOperandEvaluation.proved : ⊢ Solkey.Taclets.Calls.bitXorOperandEvaluation.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.conditionalCallee.proved : ⊢ Solkey.Taclets.Calls.conditionalCallee.problem := by
  sol_prove (steps := 128)

theorem Solkey.Taclets.Calls.conditionalCalleeEffects.proved : ⊢ Solkey.Taclets.Calls.conditionalCalleeEffects.problem := by
  sol_prove (steps := 128)

theorem Solkey.Taclets.Calls.internalCallDeclaration.proved : ⊢ Solkey.Taclets.Calls.internalCallDeclaration.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.internalCallInExpression.proved : ⊢ Solkey.Taclets.Calls.internalCallInExpression.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.internalCallToStorage.proved : ⊢ Solkey.Taclets.Calls.internalCallToStorage.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnEarly.proved : ⊢ Solkey.Taclets.Calls.returnEarly.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleReturnPair.proved : ⊢ Solkey.Taclets.Calls.tupleReturnPair.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleReturnReadsReturnVariables.proved : ⊢ Solkey.Taclets.Calls.tupleReturnReadsReturnVariables.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleReturnDiscardsComponents.proved : ⊢ Solkey.Taclets.Calls.tupleReturnDiscardsComponents.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleReturnAssignsExisting.proved : ⊢ Solkey.Taclets.Calls.tupleReturnAssignsExisting.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleAssignmentRotates.proved : ⊢ Solkey.Taclets.Calls.tupleAssignmentRotates.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleDeclaration.proved : ⊢ Solkey.Taclets.Calls.tupleDeclaration.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleStoresRightToLeft.proved : ⊢ Solkey.Taclets.Calls.tupleStoresRightToLeft.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleStoresRightToLeftStorage.proved : ⊢ Solkey.Taclets.Calls.tupleStoresRightToLeftStorage.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleCallStoresRightToLeft.proved : ⊢ Solkey.Taclets.Calls.tupleCallStoresRightToLeft.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleStorageToMemoryCopiedBeforeStores.proved : ⊢ Solkey.Taclets.Calls.tupleStorageToMemoryCopiedBeforeStores.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleDiscardedComponentEvaluated.proved : ⊢ Solkey.Taclets.Calls.tupleDiscardedComponentEvaluated.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleDeclarationDiscardedComponentEvaluated.proved : ⊢ Solkey.Taclets.Calls.tupleDeclarationDiscardedComponentEvaluated.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleReturnForwardsCall.proved : ⊢ Solkey.Taclets.Calls.tupleReturnForwardsCall.problem := by
  sol_prove
