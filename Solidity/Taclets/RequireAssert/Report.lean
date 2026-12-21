import Solidity.Taclets.RequireAssert.Derived

/-!
# What is derived of solkey's `taclets/RequireAssert.sol`

`#solkey_obligations` (`Frontend/Problems.lean`) counts a function derived only
when `Solkey.Taclets.RequireAssert.f.proved : ⊢ Solkey.Taclets.RequireAssert.f.problem`
exists and uses no axiom but propext, Classical.choice and Quot.sound; refuted
when `f.refuted : ¬ (⊢ f.problem)` does under the same axioms; pending otherwise.
`scripts/check-testsuite.sh` reads this pin.
-/

/--
info: 15 functions: 15 derived, 0 pending, 0 other

pending:
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.RequireAssert
