import Solidity.Examples.Stress.Subscriptions.Parts

/-!
# `charge`: its specification, and when it moves a schedule

`⊢ spec!{ charge }` leaves a goal open; without the premises `spec!{ .. }` adds (ranges of the
arguments and of the state) `sol_prove` closes it, and that is the stronger statement.
-/

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
local instance inCharge : InContract := ⟨Subscriptions⟩

theorem charge_owed : ⊢ owed (fun φ => φ) spec!{ charge } := by
  dsimp only [owed]
  sol_prove
/-- **Every clause of `charge`.** -/
theorem charge_spec : ⊨ᶠ spec!{ charge } := valid_unowed charge_owed.fmlValid

/-! The facts below share six locals: the arguments `x` and `y`, a watched plan `q` and payer `a`,
and `n`, `b`. -/

theorem charge_schedule : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (block.timestamp <= 18446744073709551615 ∧ block.timestamp + plans[x].period == n →
      [ charge(x, y); ] subscriptions[x][y].nextCharge == n) } := by
  sol_prove
theorem charge_early : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[x][y].nextCharge == n → block.timestamp < n → [ charge(x, y); ] false) } := by
  sol_prove
theorem charge_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[x][y].active == false → [ charge(x, y); ] false) } := by
  sol_prove

/-- info: 'Solidity.Examples.Stress.Subscriptions.charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms charge_spec

end Solidity.Examples.Stress.Subscriptions
