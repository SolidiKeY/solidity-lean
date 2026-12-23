import Solidity.Taclets.Expressions.Derived1
import Solidity.Taclets.Expressions.Derived2
import Solidity.Taclets.Expressions.Derived3
import Solidity.Taclets.Expressions.Refuted
import Solidity.Taclets.Remaining.ExpressionsBounds
import Solidity.Taclets.Remaining.ZeroPowerRefuted

/-! What is derived of `taclets/Expressions.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`),
refuted when `f.refuted : ¬ ⊢ f.problem` does. -/

/--
info: 111 functions: 108 derived, 0 pending, 3 other
refuted unprovableStorageShortCircuitMutation
refuted unprovableZeroPowerWideExponent
refuted unprovableShiftLeftKeepsWideValue
pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Expressions
