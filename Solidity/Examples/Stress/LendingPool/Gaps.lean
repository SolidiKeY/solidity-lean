import Solidity.Examples.Stress.LendingPool.Import
import Solidity.Tools.Counterexample

/-!
# The lending pool: what the automation does not close

`leaves φ` walks `φ` as `sol_prove` does and gives, for each leaf, whether it is within the reflective
closer's bounds (`Seq.closeSize`, `Seq.stackSize`; `none` if it cannot read the leaf) and whether that closer
closes it.  A leaf that is not closed is unknown, not false.  The guards are compiled runs, not theorems, and
are about `sol_prove`'s closer: `sol_auto` searches further, and closes some of the small ones below.
-/
namespace Solidity.Examples.Stress.LendingPool.Adapted
local instance gapsContract : InContract := ⟨LendingPool⟩
open scoped Scoped

/-- Each leaf of the walk: whether it is within bounds, and whether it closes. -/
def leaves (φ : Fml LendingPool []) : Option (List (Option Bool × Bool)) :=
  (Seq.run .all (fun H ψ => some [(Seq.fitsCore (H.wrap ψ),
    Seq.leafCheckS H ψ == some true)]) Seq.refuteLanded 20000 .nil φ 20000).map (·.1)

/-! ## The annotated specifications not proved -/

/- `withdraw`, `borrow` and `liquidate` read the state after their writes through `isHealthy`: every leaf is past
the bounds. -/
#guard leaves spec!{ withdraw } == some [(some false, false), (some false, false)]
#guard leaves spec!{ borrow } == some [(some false, false), (some false, false)]
#guard leaves spec!{ liquidate } ==
  some [(some false, false), (some false, false), (some false, false), (some false, false)]
/- In `repay`, `deposit` and `collectReserves` the path that accrues interest is past them; the accrued one is within
them and not closed. -/
#guard leaves spec!{ repay } == some [(some true, false), (some true, false), (some false, false), (some false, false)]
#guard leaves spec!{ deposit } == some [(some true, false), (some false, false)]
#guard leaves spec!{ collectReserves } == some [(some true, false), (some false, false)]
/- `setParameters` and `_repay` are within bounds; only one leaf, of `setParameters`, closes. -/
#guard leaves spec!{ setParameters } == some [(some true, false), (some true, true)]
#guard leaves spec!{ _repay } == some [(some true, false), (some true, false)]

/-! ## Small reproductions -/

/- The bounds, by the health check alone: `locked = false` is the function's last write.  It is out of reach after
`withdraw`, in reach after `deposit`, which has no health check. -/
#guard leaves dl!{ block.timestamp - lastAccrual == 0 → [ withdraw(shares); ] locked == false } ==
  some [(some false, false)]
#guard leaves dl!{ block.timestamp - lastAccrual == 0 → [ deposit(assets); ] locked == false } ==
  some [(some true, true)]

/- An equation is not used inside a checked subtraction.  This is why the premise "accrued in this block" is written
`block.timestamp - lastAccrual == 0`. -/
#guard leaves dl!{ x == t → [ uint d = t - x; ] d == 0 } == some [(some true, false)]
/-- The same goal, closed by the leaf search of `sol_auto`. -/
theorem equal_sub : ⊢ dl!{ x == t → [ uint d = t - x; ] d == 0 } := by sol_auto

/- An `unchecked` subtraction is not read as the checked one, though the test before it excludes the wrap. -/
#guard leaves dl!{ c0 == cash → [ if (amount > cash) { revert(); } else {};
  unchecked { cash -= amount; }; ] cash == c0 - amount } == some [(some true, false)]
/-- The same goal, closed by the leaf search of `sol_auto`. -/
theorem unchecked_sub : ⊢ dl!{ c0 == cash → [ if (amount > cash) { revert(); } else {};
    unchecked { cash -= amount; }; ] cash == c0 - amount } := by sol_auto

/- No floor law: the share price rounds down (`share_floor` in `Properties.lean` proves it by hand). -/
#guard leaves dl!{ [ uint v = s * (a + 1) / (s + 1); ] v <= a } == some [(some true, false)]

/-- An `unchecked` share credit, as `deposit` makes, can wrap from an arbitrary state.  In the pool it cannot where the
account's shares are at most `totalShares`, which a specification can assume; that every call keeps this
needs the sum of `sharesOf`, which a specification cannot state. -/
theorem unchecked_credit_wraps :
    ¬ (⊢ dl!{ u0 == sharesOf[a] → [ unchecked { sharesOf[a] += s; }; ] sharesOf[a] >= u0 }) := by
  sol_refute

/-- The theorems of this module together, for one axiom pin. -/
def gaps_checked :=
  And.intro equal_sub <| And.intro unchecked_sub <| unchecked_credit_wraps

/--
info: 'Solidity.Examples.Stress.LendingPool.Adapted.gaps_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gaps_checked

end Solidity.Examples.Stress.LendingPool.Adapted
