import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Calculus.Sum.Syntax
import Solidity.Frontend.Testing

/-!
# What the wallet needs and the verifier lacks, each alone

`Gaps.sol` has one small function for each.  Where `sol_prove` fails and `sol_auto` closes, the gap
is still felt on the wallet, whose functions are too large for `sol_auto`'s search: that is why
`Clauses.lean` exists.  The one gap no small function shows is at the end of `Reverts.lean`.
-/

solc_import "Gaps.ast.json" hash 0x37df6f53d8e0e614 as Solidity.Examples.Stress.Gaps testing

namespace Solidity.Examples.Stress.SocialRecovery

open MappingSum
open scoped Scoped
local instance gapsContract : InContract := ⟨Gaps⟩

/-! ## The import -/

/-- An `address[] memory` parameter is refused in a constructor and read in a function
(`addAllMemory`); a call with calldata is refused. -/
theorem gaps_refused : (Gaps.report.filter (·.status != .elaborated)).map
      (fun r => (r.name, r.status, r.reason)) =
    [("constructor", .unsupported, "Gaps.sol:20: members has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole"),
     ("forward", .excluded, "Gaps.sol:33: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented external world effects exceed the recognized empty-data payment form.")] := by
  decide +kernel

/-- The data of a custom error is dropped: `TooLarge(1)` and `TooLarge(2)` are one run. -/
example (σ : State Gaps []) : Prog.run σ sumCall[Gaps]{ failOne } =
  Prog.run σ sumCall[Gaps]{ failTwo } := rfl
/-- An event is dropped: `Set(1)` and `Set(2)` are one run. -/
example (σ : State Gaps []) : Prog.run σ sumCall[Gaps]{ logOne } =
  Prog.run σ sumCall[Gaps]{ logTwo } := rfl

/-! ## Statements -/

/--
error: `==` compares program expressions: names, `e.f`, `e[e]`, `a + b`, `a - b`, numbers
---
error: sol_prove: the contract is not a named constant
-/
#guard_msgs in
example : ⊢ dl!{ value == address(0) → [ clear(); ] value == 0 } := by sol_prove
example : ⊢ dl!{ value == 0 → [ clear(); ] value == 0 } := by sol_prove

/-! ## `sol_prove`'s decision procedure (`LFml.decideLift`) -/

/-- `x > limit` false does not give `x <= limit`; it gives `!(x > limit)`. -/
example : ⊢ spec!{ setAtMost } := by
  fail_if_success (sol_prove; done)
  sol_auto
example : ⊢ spec!{ setNotAbove } := by sol_prove

/-- `A → B` before the call is not used where the body proves `A`. -/
example : ⊢ spec!{ guardLater } := by
  fail_if_success (sol_prove; done)
  sol_auto

/-- `limit <= value` does not give `limit <= value + 1`; the new value itself is found. -/
example : ⊢ spec!{ increment } := by
  fail_if_success (sol_prove; done)
  sol_auto
example : ⊢ dl!{ n == value → [ increment(); ] value == n + 1 } := by sol_prove

/-- A negated conjunction is not split; each condition alone is used. -/
example : ⊢ dl!{ ¬(x == 0 ∧ limit == 0) → [ setBoth(x); ] false } := by
  fail_if_success (sol_prove; done)
  sol_auto
example : ⊢ dl!{ x != 0 → [ setBoth(x); ] false } := by sol_prove

/-- After `delete` of a struct, that the call returns is not seen, only what holds if it does. -/
example : ⊢ dl!{ true → ⟨ clear(); ⟩ true } := by
  fail_if_success (sol_prove; done)
  sol_auto
example : ⊢ dl!{ true → [ clear(); ] rec.count == 0 } := by sol_prove

end Solidity.Examples.Stress.SocialRecovery
