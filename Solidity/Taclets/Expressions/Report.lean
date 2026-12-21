import Solidity.Taclets.Expressions.Derived1
import Solidity.Taclets.Expressions.Derived2
import Solidity.Taclets.Expressions.Derived3
import Solidity.Taclets.Expressions.Refuted

/-! What is derived of `taclets/Expressions.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`), refuted when `f.refuted : ¬ ⊢ f.problem` does (`Refuted.lean`).
Pending: `unprovableZeroPowerWideExponent` is false (`0 ** 4294967296` is `0`) but
`sol_refute` cannot evaluate the power (`Int.pow` by unary recursion); the four boxes need
closer cases for `tdiv`, a symbolic `**` and `>>` bounds. -/

/--
info: 111 functions: 104 derived, 5 pending, 2 other
refuted unprovableStorageShortCircuitMutation
refuted unprovableShiftLeftKeepsWideValue
pending:
unprovableZeroPowerWideExponent signedDivisionNegativeDividendBounds signedDivisionNegativeDivisorBounds powerSymbolicBase shiftSymbolicAmount
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Expressions
