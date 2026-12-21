import Solidity.Taclets.RequireAssert.Derived

/-! What is derived of `taclets/RequireAssert.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 15 functions: 15 derived, 0 pending, 0 other

pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.RequireAssert
