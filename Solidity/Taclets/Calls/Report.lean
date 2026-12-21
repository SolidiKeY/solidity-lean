import Solidity.Taclets.Calls.Derived1
import Solidity.Taclets.Calls.Derived2
import Solidity.Taclets.Calls.Refuted

/-! What is derived of `taclets/Calls.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`); `bitXorAverage` is
refuted (`Refuted.lean`). -/

/--
info: 122 functions: 64 derived, 0 pending, 58 other
internal firstOf
internal setTokenValue
internal readTokenValue
internal credit
internal digits
internal returnOne
internal bitAndSetTotal
internal returnSign
internal retConditionalTwo
internal conditionalSetOne
internal conditionalSetTwo
internal returnOrdered
internal returnSwapped
internal returnStats
internal tupleSet
internal tupleForward
unsupported tupleTargetIndexBeforeStores
unsupported tupleTargetKeyBeforeStores
unsupported tupleCallTargetIndexBeforeStores
unsupported tupleTargetBaseBeforeStores
unsupported tupleStoragePointerBaseBeforeStores
unsupported tupleStorageStructCopiedAtStore
unsupported tupleStorageArrayCopiedAtStore
unsupported tupleStorageCopyAfterValues
unsupported tupleDeclarationCopiesAtStore
internal tupleWrite
internal tupleForwardEither
internal tupleTokenPointer
unsupported tupleStoragePointerFromCall
unsupported tupleStoragePointerFromConditional
internal tupleRightPointer
unsupported tupleStorageArrayFromCall
unsupported tupleCallTargetBase
unsupported tupleTargetIndicesSideEffects
unsupported tupleStorageIndexBoundBeforeStores
internal returnFromNestedBlock
internal returnOrFallThrough
internal returnAddOne
internal returnAddTwo
internal returnRevertsOnZero
skipped tryCalleeGet
internal returnInsideTry
internal returnVoidEarly
internal returnDefaults
internal returnDefaultAddress
internal returnDefaultEnum
internal returnDefaultMemoryArray
internal returnInThenBranch
internal returnInElseBranch
internal returnEnumInOneBranch
internal returnAssignsOneOfTwo
internal returnReadsItsDefault
internal overloadPick__solc3040
internal overloadPick__solc3053
specified specFileLevelEnumAndStruct
specified specQuantifierOverEnumRange
specified specQuantifierOverTypeRange
refuted bitXorAverage
pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Calls
