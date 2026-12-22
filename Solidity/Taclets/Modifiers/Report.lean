import Solidity.Taclets.Modifiers.Derived

/-! What is derived of `taclets/Modifiers.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 27 functions: 14 derived, 0 pending, 13 other
internal setTotalToOne
internal twiceKeepsLocal
internal repeatedContinuationBody
internal nextContinuationArgument
internal reenteredArgumentBody
internal conditionalContinuationBody
internal nestedReturningContinuation
internal loopContinuationBody
internal whileContinuationBody
internal doWhileContinuationBody
internal modifierGuarded
internal modifierAroundBody
internal modifierOrdered
pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Modifiers
