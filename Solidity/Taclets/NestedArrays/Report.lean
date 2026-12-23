import Solidity.Taclets.NestedArrays.Derived
import Solidity.Taclets.Remaining.FixedMatrix
import Solidity.Taclets.Remaining.Cube
import Solidity.Taclets.Remaining.DynamicCube

/-! What is derived of `taclets/NestedArrays.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 19 functions: 17 derived, 0 pending, 2 other
unsupported fixedMatrixIntoDynamicMatrix
unsupported nestedFixedCopyClearsInnerAndOuterTails
pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.NestedArrays
