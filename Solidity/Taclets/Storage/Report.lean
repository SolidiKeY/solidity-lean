import Solidity.Taclets.Storage.Derived1
import Solidity.Taclets.Storage.Derived2
import Solidity.Taclets.Storage.Derived3
import Solidity.Taclets.Remaining.StorageBitwise

/-! What is derived of `taclets/Storage.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 122 functions: 118 derived, 0 pending, 4 other
specified specArrayOfMappingsElement
specified specExistsWitnessBoundedByLength
unsupported recursiveStructMapping
internal aliceRef
pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Storage
