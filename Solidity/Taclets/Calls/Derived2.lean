import Solidity.Solkey.Taclets.Calls

/-! `taclets/Calls.sol` derived by `⊢` (part 2): a function also in `TestSuite.sol` keeps
the proof script of the one of the same name (`Solidity/TestSuite/Derived*.lean`), the
others by `sol_prove`; last, the `ensures` of `specFileLevelEnumAndStruct`. -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Calls.tupleReturnForwardsConditional.proved : ⊢ Solkey.Taclets.Calls.tupleReturnForwardsConditional.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.tupleLocalPointersSwap.proved : ⊢ Solkey.Taclets.Calls.tupleLocalPointersSwap.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnLeavesNestedBlocks.proved : ⊢ Solkey.Taclets.Calls.returnLeavesNestedBlocks.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnOrFallThroughNamed.proved : ⊢ Solkey.Taclets.Calls.returnOrFallThroughNamed.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnFromNestedCall.proved : ⊢ Solkey.Taclets.Calls.returnFromNestedCall.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnAfterRevertGuard.proved : ⊢ Solkey.Taclets.Calls.returnAfterRevertGuard.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnFromTryBranches.proved : ⊢ Solkey.Taclets.Calls.returnFromTryBranches.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnFromVoidFunction.proved : ⊢ Solkey.Taclets.Calls.returnFromVoidFunction.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnDefaultsAreZero.proved : ⊢ Solkey.Taclets.Calls.returnDefaultsAreZero.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnDefaultAddressIsZero.proved : ⊢ Solkey.Taclets.Calls.returnDefaultAddressIsZero.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnDefaultEnumIsFirstMember.proved : ⊢ Solkey.Taclets.Calls.returnDefaultEnumIsFirstMember.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnDefaultMemoryArrayIsEmpty.proved : ⊢ Solkey.Taclets.Calls.returnDefaultMemoryArrayIsEmpty.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnInThenBranchElseIsDefault.proved : ⊢ Solkey.Taclets.Calls.returnInThenBranchElseIsDefault.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnInElseBranchThenIsDefault.proved : ⊢ Solkey.Taclets.Calls.returnInElseBranchThenIsDefault.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnDefaultIsFreshPerCall.proved : ⊢ Solkey.Taclets.Calls.returnDefaultIsFreshPerCall.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnEnumOtherBranchIsDefault.proved : ⊢ Solkey.Taclets.Calls.returnEnumOtherBranchIsDefault.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnUnassignedComponentIsDefault.proved : ⊢ Solkey.Taclets.Calls.returnUnassignedComponentIsDefault.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.returnDefaultIsVisibleInBody.proved : ⊢ Solkey.Taclets.Calls.returnDefaultIsVisibleInBody.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.overloadedInternalCall.proved : ⊢ Solkey.Taclets.Calls.overloadedInternalCall.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.overloaded__solc3100.proved : ⊢ Solkey.Taclets.Calls.overloaded__solc3100.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.overloaded__solc3127.proved : ⊢ Solkey.Taclets.Calls.overloaded__solc3127.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.builtinNamedParameters.proved : ⊢ Solkey.Taclets.Calls.builtinNamedParameters.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.constantInlined.proved : ⊢ Solkey.Taclets.Calls.constantInlined.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.constantForwardReference.proved : ⊢ Solkey.Taclets.Calls.constantForwardReference.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.contractQualifiedConstantAndEnum.proved : ⊢ Solkey.Taclets.Calls.contractQualifiedConstantAndEnum.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.fileLevelConstantEnumAndFunction.proved : ⊢ Solkey.Taclets.Calls.fileLevelConstantEnumAndFunction.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.fileLevelStructThroughLibrary.proved : ⊢ Solkey.Taclets.Calls.fileLevelStructThroughLibrary.problem := by
  sol_prove (steps := 256)

theorem Solkey.Taclets.Calls.libraryCallAndUsingFor.proved : ⊢ Solkey.Taclets.Calls.libraryCallAndUsingFor.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.libraryCallsLaterDeclaredFunction.proved : ⊢ Solkey.Taclets.Calls.libraryCallsLaterDeclaredFunction.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.valueTypeWrapUnwrap.proved : ⊢ Solkey.Taclets.Calls.valueTypeWrapUnwrap.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.typeBounds.proved : ⊢ Solkey.Taclets.Calls.typeBounds.problem := by
  sol_prove

theorem Solkey.Taclets.Calls.addmodMulmod.proved : ⊢ Solkey.Taclets.Calls.addmodMulmod.problem := by
  sol_prove (steps := 128)

theorem Solkey.Taclets.Calls.specFileLevelEnumAndStruct.proved :
    ⊢ spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct} := by
  sol_prove
