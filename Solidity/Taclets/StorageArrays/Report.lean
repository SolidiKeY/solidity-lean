import Solidity.Taclets.StorageArrays.Derived1
import Solidity.Taclets.StorageArrays.Derived2
import Solidity.Taclets.StorageArrays.Derived3
import Solidity.Taclets.StorageArrays.Derived4
import Solidity.Taclets.StorageArrays.Derived5
import Solidity.Taclets.StorageArrays.DerivedSlow

/-! What is derived of `taclets/StorageArrays.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`).
The specified `specFixedArrayOfMappingsElement` is derived as `⊢ spec[…]{…}` (`Derived5`).

Pending, none refuted (`#counterexample` finds none in 2000 candidates): the closer leaves
open leaves after a whole-array copy into a nested or mapped array
(`mappingArrayCopy*`, `fixedRowsCopyShorterIntoLonger`, `structArrayCopyShorterIntoLonger`,
`basketArrayElementCopyShorterIntoLonger`) and after a delete or pop of a nested array
followed by empty pushes (`mappingStructArrayFieldDeleteThenPushReadsZero`,
`mappingStructArrayPopDeletePushReadsZero`, `storagePushCompoundSigned`);
`storageArrayMethodReferencesComposedCallReceiver`'s walk runs out of memory past 17 min. -/

/--
info: 216 functions: 171 derived, 9 pending, 36 other
unsupported storageMatrixCopyLongerIntoShorter
unsupported storageMatrixCopyShortIntoLonger
unsupported storageMatrixCopyShorterIntoLonger
unsupported storageMatrixPopPushDanglingRowReappears
unsupported mappingMatrixCopyShorterIntoLonger
unsupported mappingMatrixPopPushFreshRow
unsupported basketArrayPopPushFreshElement
unsupported basketArrayDeleteThenPushReadsZero
unsupported nestedStructArrayDeleteThenPushReadsZero
unsupported nestedStructArrayPopPushReadsZero
unsupported nestedStructArrayElementDeleteReadsZero
unsupported nestedStructArrayCopyShorterIntoLonger
unsupported nestedStructArrayCopyLongerIntoShorter
internal valuesRef
unsupported storagePushDelete
unsupported storagePushDeleteUnfoldReceiver
internal matrixRefWithEffect
internal basketRefWithEffect
internal valuesRefWithEffect
specified specFixedArrayOfMappingsElement
unsupported storageRecursiveCopyDisjoint
unsupported storageRecursiveCopySelf
unsupported storageRecursiveCopySibling
unsupported storageRecursiveCopyFromSiblingChild
unsupported nodeKidsRef
unsupported storageRecursiveCopyCallReceiver
unsupported storageRecursiveCopyFromOwnChild
unsupported storageRecursiveCopyFromOwnChildMember
unsupported storageRecursiveCopyFromOwnChildArray
unsupported storageRecursiveCopyFromOwnChildAnyKidLength
unsupported storageRecursiveCopyFromOwnChildPreservesLaterMember
unsupported storageRecursiveCopyFromOwnChildLaterMember
unsupported storageRecursiveCopyIntoOwnChildIndex
unsupported storageRecursiveCopyIntoOwnChildMember
unsupported storageRecursiveCopyIntoOwnChildPush
unsupported storageRecursiveCopyIntoOwnChildUnlessApart
pending:
mappingArrayCopyLongerIntoShorter mappingArrayCopyShorterIntoLonger fixedRowsCopyShorterIntoLonger structArrayCopyShorterIntoLonger basketArrayElementCopyShorterIntoLonger mappingStructArrayFieldDeleteThenPushReadsZero
mappingStructArrayPopDeletePushReadsZero storagePushCompoundSigned storageArrayMethodReferencesComposedCallReceiver
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.StorageArrays

/--
info: 'Solkey.Taclets.StorageArrays.specFixedArrayOfMappingsElement.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.specFixedArrayOfMappingsElement.proved
