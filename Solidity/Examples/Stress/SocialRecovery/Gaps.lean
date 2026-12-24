import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Calculus.Sum.Syntax
import Solidity.Frontend.Testing

/-!
# What the wallet needs and the verifier lacks, each alone

`Gaps.sol` has one small function for each.  Where `sol_prove` fails and `sol_auto` closes, the gap
is still felt on the wallet, where `sol_auto`'s search fails or runs out of budget on the larger
functions: that is why `Clauses.lean` exists.  `replaceSplit` shows it.
-/

solc_import "Gaps.ast.json" hash 0xadf0b4ab893d129c as Solidity.Examples.Stress.Gaps testing

namespace Solidity.Examples.Stress.SocialRecovery

open MappingSum
open scoped Scoped
local instance gapsContract : InContract := ⟨Gaps⟩

/-! ## The import -/

/-- An `address[] memory` parameter is refused in a constructor and read in a function with the same
body (`addAllMemory`), so the reason given, a use "whole", is not one in the source.  A call with
calldata is refused. -/
theorem gaps_refused : (Gaps.report.filter (·.status != .elaborated)).map
      (fun r => (r.name, r.status, r.reason)) =
    [("constructor", .unsupported, "Gaps.sol:21: members has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole"),
     ("forward", .excluded, "Gaps.sol:34: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented external world effects exceed the recognized empty-data payment form.")] := by
  decide +kernel

/-- The data of a custom error is dropped: `TooLarge(1)` and `TooLarge(2)` are one run. -/
example (σ : State Gaps []) : Prog.run σ sumCall[Gaps]{ failOne } =
  Prog.run σ sumCall[Gaps]{ failTwo } := rfl
/-- An event is dropped: `Set(1)` and `Set(2)` are one run. -/
example (σ : State Gaps []) : Prog.run σ sumCall[Gaps]{ logOne } =
  Prog.run σ sumCall[Gaps]{ logTwo } := rfl

/-! ## Statements

`address(0)` is read in `@custom:key` clauses and refused in `dl!`, where it is written `0`. -/

/--
error: `==` compares program expressions: names, `e.f`, `e[e]`, `a + b`, `a - b`, numbers
---
error: sol_prove: the contract is not a named constant
-/
#guard_msgs in
example : ⊢ dl!{ boss == address(0) → [ clear(); ] boss == 0 } := by sol_prove
example : ⊢ dl!{ boss == 0 → [ clear(); ] boss == 0 } := by sol_prove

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
example : ⊢ dl!{ rec.at != 0 ∧ value >= limit → [ guardLater(); ] value >= limit } := by sol_prove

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

/-- After `delete rec` and an unchecked `++round`, that the call returns is not seen, only what holds
if it does. -/
example : ⊢ dl!{ true → ⟨ clear(); ⟩ true } := by
  fail_if_success (sol_prove; done)
  sol_auto
example : ⊢ dl!{ true → [ clear(); ] rec.count == 0 } := by sol_prove

/-! ## `sol_auto`

It proves that `replaceInline` returns, and not that `replaceSplit` does: the same statements behind
a modifier and in internal functions, as in the wallet.  That it reverts for others is proved. -/

example : ⊢ dl!{ msg.sender == boss ∧ x != 0 ∧ x != boss ∧ member[x] == false →
    ⟨ replaceInline(x); ⟩ true } := by sol_auto
/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint x, msg.sender = find(storage, boss) ∧ ¬x = 0 ∧ ¬x = find(storage, boss) ∧ find(storage, member[x]) = false,
    { se1 := x }, { se5 := find(storage, boss) }, { se4 := msg.sender != se5 }, se4 = false, { se2 := se1 },
    { se8 := se2 == 0 }, se8 = false, { se9 := find(storage, boss) }, { se7 := se2 == se9 }, { se7 := se7 || false },
    se7 = false, { se6 := find(storage, member[se2]) }, { se6 := se6 || false }, se6 = false,
    { storage := delAt(storage, rec) }, { se11 := find(storage, round) }, { se10 := se11 +% 1 },
    { storage := save(storage, round, se10) }, { se3 := se1 }, { storage := save(storage, boss, se3) } ⟹ true }
-/
#guard_msgs in
example : ⊢ dl!{ msg.sender == boss ∧ x != 0 ∧ x != boss ∧ member[x] == false →
    ⟨ replaceSplit(x); ⟩ true } := by sol_auto
example : ⊢ dl!{ msg.sender != boss → [ replaceSplit(x); ] false } := by sol_prove

end Solidity.Examples.Stress.SocialRecovery
