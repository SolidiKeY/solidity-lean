import Solidity.Taclets.Storage.Derived1
import Solidity.Taclets.Storage.Derived2
import Solidity.Taclets.Storage.Derived3

/-! What is derived of `taclets/Storage.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`).
`storageIndexBitwiseAssign` is pending: true (three mapping cells each end at
`((12 & 10) | 1) ^ 3 = 10`), but its leaf stacks more storage updates than the
closer's bound (`Seq.stackSize`, `Calculus/DecideComplete.lean`); each of its three
blocks closes alone. -/

/--
info: 122 functions: 117 derived, 1 pending, 4 other
specified specArrayOfMappingsElement
specified specExistsWitnessBoundedByLength
unsupported recursiveStructMapping
internal aliceRef
pending:
storageIndexBitwiseAssign
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Storage
