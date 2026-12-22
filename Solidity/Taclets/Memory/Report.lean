import Solidity.Taclets.Memory.Derived1
import Solidity.Taclets.Memory.Derived2
import Solidity.Taclets.Memory.Derived3
import Solidity.Taclets.Memory.Derived4
import Solidity.Taclets.Memory.Refuted

/-! What is derived of `taclets/Memory.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 128 functions: 119 derived, 2 pending, 7 other
internal makePerson
unsupported storageMatrixCopyToMemory
unsupported memoryStructPushAfterPopReadsZero
unsupported memoryStructCopyIntoStructArrayElementClearsOld
internal threeValues
refuted newArrayLengthUnfold
refuted newArrayLengthUnfoldField
pending:
storagePushMemoryPathArgument memoryBitwiseAssign
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Memory
