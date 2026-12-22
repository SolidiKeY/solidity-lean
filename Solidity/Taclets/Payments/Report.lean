import Solidity.Taclets.Payments.Derived

/-! What is derived of `taclets/Payments.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 20 functions: 16 derived, 0 pending, 4 other
unsupported sendDiscardedResult
skipped tryCalleePing
skipped tryCalleeGet
skipped externalCalleeCount
pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Payments
