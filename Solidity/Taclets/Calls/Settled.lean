import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Calls.Derived1
import Solidity.Taclets.Calls.Derived2
import Solidity.Taclets.Calls.Refuted

/-!
# solkey's `taclets/Calls.sol`, settled

Every obligation of `Solkey.Taclets.Calls.problems`, then the `ensures` of
`specFileLevelEnumAndStruct`, is derived (`Derived1.lean`, `Derived2.lean`),
except `bitXorAverage`, which is refuted (`Refuted.lean`); the chain follows the
order of `problems`.  The `Calls` conjunct of `Solidity.Goals.solkeyTacletsDerived`
still lists nothing refuted, so it is not met until that list holds
`bitXorAverage.problem`, which this theorem then gives.
-/

namespace Solidity.Taclets.Calls

open Solidity

theorem settled : Settled (Solkey.Taclets.Calls.problems ++
      [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}])
    [Solkey.Taclets.Calls.bitXorAverage.problem] :=
  Settled.of_covered
    (fun _ h => by cases h with
      | head => exact Solkey.Taclets.Calls.bitXorAverage.refuted
      | tail _ h => nomatch h) <|
    .cons_derived Solkey.Taclets.Calls.indexParameter.proved <|
    .cons_derived Solkey.Taclets.Calls.storageStructParameter.proved <|
    .cons_derived Solkey.Taclets.Calls.storageMappingParameter.proved <|
    .cons_derived Solkey.Taclets.Calls.pinWithInequality.proved <|
    .cons_derived Solkey.Taclets.Calls.payableAddressParameter.proved <|
    .cons_derived Solkey.Taclets.Calls.namedArgumentsBindByName.proved <|
    .cons_derived Solkey.Taclets.Calls.bitAndOneValues.proved <|
    .cons_derived Solkey.Taclets.Calls.bitAndGeneralValues.proved <|
    .cons_derived Solkey.Taclets.Calls.bitAndSymbolic.proved <|
    .cons_derived Solkey.Taclets.Calls.bitAndOperandEvaluation.proved <|
    .cons_derived Solkey.Taclets.Calls.bitXorGeneralValues.proved <|
    .cons_derived Solkey.Taclets.Calls.bitXorSymbolic.proved <|
    .cons_refuted (.head _) <|
    .cons_derived Solkey.Taclets.Calls.bitXorOperandEvaluation.proved <|
    .cons_derived Solkey.Taclets.Calls.conditionalCallee.proved <|
    .cons_derived Solkey.Taclets.Calls.conditionalCalleeEffects.proved <|
    .cons_derived Solkey.Taclets.Calls.internalCallDeclaration.proved <|
    .cons_derived Solkey.Taclets.Calls.internalCallInExpression.proved <|
    .cons_derived Solkey.Taclets.Calls.internalCallToStorage.proved <|
    .cons_derived Solkey.Taclets.Calls.returnEarly.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleReturnPair.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleReturnReadsReturnVariables.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleReturnDiscardsComponents.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleReturnAssignsExisting.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleAssignmentRotates.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleDeclaration.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleStoresRightToLeft.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleStoresRightToLeftStorage.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleCallStoresRightToLeft.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleStorageToMemoryCopiedBeforeStores.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleDiscardedComponentEvaluated.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleDeclarationDiscardedComponentEvaluated.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleReturnForwardsCall.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleReturnForwardsConditional.proved <|
    .cons_derived Solkey.Taclets.Calls.tupleLocalPointersSwap.proved <|
    .cons_derived Solkey.Taclets.Calls.returnLeavesNestedBlocks.proved <|
    .cons_derived Solkey.Taclets.Calls.returnOrFallThroughNamed.proved <|
    .cons_derived Solkey.Taclets.Calls.returnFromNestedCall.proved <|
    .cons_derived Solkey.Taclets.Calls.returnAfterRevertGuard.proved <|
    .cons_derived Solkey.Taclets.Calls.returnFromTryBranches.proved <|
    .cons_derived Solkey.Taclets.Calls.returnFromVoidFunction.proved <|
    .cons_derived Solkey.Taclets.Calls.returnDefaultsAreZero.proved <|
    .cons_derived Solkey.Taclets.Calls.returnDefaultAddressIsZero.proved <|
    .cons_derived Solkey.Taclets.Calls.returnDefaultEnumIsFirstMember.proved <|
    .cons_derived Solkey.Taclets.Calls.returnDefaultMemoryArrayIsEmpty.proved <|
    .cons_derived Solkey.Taclets.Calls.returnInThenBranchElseIsDefault.proved <|
    .cons_derived Solkey.Taclets.Calls.returnInElseBranchThenIsDefault.proved <|
    .cons_derived Solkey.Taclets.Calls.returnDefaultIsFreshPerCall.proved <|
    .cons_derived Solkey.Taclets.Calls.returnEnumOtherBranchIsDefault.proved <|
    .cons_derived Solkey.Taclets.Calls.returnUnassignedComponentIsDefault.proved <|
    .cons_derived Solkey.Taclets.Calls.returnDefaultIsVisibleInBody.proved <|
    .cons_derived Solkey.Taclets.Calls.overloadedInternalCall.proved <|
    .cons_derived Solkey.Taclets.Calls.overloaded__solc3100.proved <|
    .cons_derived Solkey.Taclets.Calls.overloaded__solc3127.proved <|
    .cons_derived Solkey.Taclets.Calls.builtinNamedParameters.proved <|
    .cons_derived Solkey.Taclets.Calls.constantInlined.proved <|
    .cons_derived Solkey.Taclets.Calls.constantForwardReference.proved <|
    .cons_derived Solkey.Taclets.Calls.contractQualifiedConstantAndEnum.proved <|
    .cons_derived Solkey.Taclets.Calls.fileLevelConstantEnumAndFunction.proved <|
    .cons_derived Solkey.Taclets.Calls.fileLevelStructThroughLibrary.proved <|
    .cons_derived Solkey.Taclets.Calls.libraryCallAndUsingFor.proved <|
    .cons_derived Solkey.Taclets.Calls.libraryCallsLaterDeclaredFunction.proved <|
    .cons_derived Solkey.Taclets.Calls.valueTypeWrapUnwrap.proved <|
    .cons_derived Solkey.Taclets.Calls.typeBounds.proved <|
    .cons_derived Solkey.Taclets.Calls.addmodMulmod.proved <|
    .cons_derived Solkey.Taclets.Calls.specFileLevelEnumAndStruct.proved <|
    .nil

/--
info: 'Solidity.Taclets.Calls.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.Calls
