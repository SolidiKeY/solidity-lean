import Solidity.Examples.Stress.Subscriptions

/-!
# What `charge(x, y)` keeps of another subscription

`x != q` and `y != a` are separate goals: `sol_prove` does not close the one with
`¬(x == q ∧ y == a)`.
-/

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
local instance inChargeKeeps : InContract := ⟨Subscriptions⟩

theorem charge_next_plan : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n → x != q →
      [ charge(x, y); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem charge_next_payer : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n → y != a →
      [ charge(x, y); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem charge_keeps_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ charge(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove

end Solidity.Examples.Stress.Subscriptions
