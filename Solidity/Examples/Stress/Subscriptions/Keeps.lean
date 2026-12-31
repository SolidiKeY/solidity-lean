import Solidity.Examples.Stress.Subscriptions

/-!
# What the other functions keep of a watched subscription

`chargeMany` is left out (`Refusals.lean`). Of the others only `charge` and `subscribe` move
`nextCharge`. `subscribe` moves it only if it lies
in the past, and it alone activates a subscription: that of its caller.
-/

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
local instance inKeeps : InContract := ⟨Subscriptions⟩

theorem createPlan_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ createPlan(x, uint64(y)); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem setPrice_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ setPrice(x, y); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem closePlan_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ closePlan(x); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem cancel_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ cancel(x); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem cancelFor_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ cancelFor(x, y); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem isDue_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ isDue(x, y); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem setFee_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ setFee(x, y); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem setPaused_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ setPaused(b); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem transferOwnership_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ transferOwnership(x); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove
theorem acceptOwnership_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ acceptOwnership(); ] subscriptions[q][a].nextCharge == n) } := by
  sol_prove

theorem createPlan_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ createPlan(x, uint64(y)); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem setPrice_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ setPrice(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem closePlan_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ closePlan(x); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem cancel_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ cancel(x); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem cancelFor_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ cancelFor(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem isDue_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ isDue(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem setFee_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ setFee(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem setPaused_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ setPaused(b); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem transferOwnership_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ transferOwnership(x); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem acceptOwnership_inactive : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ acceptOwnership(); ] subscriptions[q][a].active == false) } := by
  sol_prove

theorem createPlan_time : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (block.timestamp == n → [ createPlan(x, uint64(y)); ] block.timestamp == n) } := by
  sol_prove
theorem subscribe_next : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].nextCharge == n →
      [ subscribe(x, y); ] (n < block.timestamp ∨ subscriptions[q][a].nextCharge == n)) } := by
  sol_prove
theorem subscribe_plan : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false → x != q →
      [ subscribe(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem subscribe_payer : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false → msg.sender != a →
      [ subscribe(x, y); ] subscriptions[q][a].active == false) } := by
  sol_prove
theorem cancel_cancels : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (msg.sender == a → [ cancel(x); ] subscriptions[x][a].active == false) } := by
  sol_prove
/-- An active subscription can always be cancelled, also while the contract is paused: `cancel`
returns. -/
theorem cancel_returns : ⊢ dl!{ ∀ uint x; (subscriptions[x][msg.sender].active == true →
    ⟨ cancel(x); ⟩ true) } := by sol_prove
theorem cancelFor_cancels : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (b == b → [ cancelFor(x, y); ] subscriptions[x][y].active == false) } := by
  sol_prove

end Solidity.Examples.Stress.Subscriptions
