import Solidity.Examples.Stress.Subscriptions

/-!
# What `Subscriptions` could not have, each with its smallest example

The first part is about `Refused.sol`: forms the import refuses, and one frame it accepts but
`sol_prove` does not close. The second is about `Subscriptions.sol` itself. A pinned failure is
`fail_if_success (..)`, next to the nearest statement that does hold. When support
arrives, the pin breaks.

`chargeMany` has no proof beyond `chargeMany_paused`: relating its loop to the state before
it needs `\old` in the invariant (`old_in_invariant`), and even with the old value in a local the
step does not close ("A write in a loop").
-/

solc_import "Refused.ast.json" hash 0x750ba227d7e6847e
  as Solidity.Examples.Stress.Subscriptions.Refused testing

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped

/-! ## The import -/

section Import
local instance inRefused : InContract := ⟨Refused⟩

/-- Status and reason of a function of `Refused.sol`. -/
def verdict (f : String) : Option (Frontend.ImportStatus × String) :=
  (Refused.report.find? (·.name == f)).map fun r => (r.status, r.reason)

/-- The result of an external call is no value inside a condition, nor in `require`, and the
refusal reaches every caller: this is what kept `_charge`, `charge` and `chargeMany` out. -/
theorem call_in_condition :
    verdict "guarded" = some (.unsupported,
      "Refused.sol:23: token.transferFrom(…): the callee is not a function value") ∧
    verdict "caller" = some (.unsupported,
      "Refused.sol:28: token.transferFrom(…): the callee is not a function value") ∧
    verdict "required" = some (.unsupported,
      "Refused.sol:32: token.transferFrom(…): the callee is not a function value") := by
  decide +kernel
/-- Nor in a declaration, with another reason. -/
theorem call_in_declaration : verdict "bound" = some (.unsupported,
    "Refused.sol:36: member access .transferFrom on a non-struct") := by decide +kernel
/-- The call as a statement, and the `try` that `_pull` uses, are accepted. -/
theorem call_accepted : verdict "ignored" = some (.elaborated, "") ∧
    verdict "tried" = some (.elaborated, "") := by decide +kernel
/-- `address.call(abi.encodeCall(..))`, the core of a safe-transfer library, is excluded. -/
theorem low_level_excluded :
    (verdict "lowLevel").map (·.1) = some .excluded := by decide +kernel
/-- A loop invariant cannot say `\old`. -/
theorem old_in_invariant :
    (verdict "many").map (·.1) = some .unsupported := by decide +kernel

/-! ## Two mapping keys -/

/-- `assignable subscriptions[planId][subscriber].active`: the frame of an entry under two keys
is not closed. -/
example : True := by
  fail_if_success (have : ⊢ spec!{ cancel } := by sol_prove)
  trivial
/-- It holds, one key at a time. The clauses of `Subscriptions.sol` have this form. -/
theorem frame_plan : ⊢ dl!{ ∀ uint p; ∀ uint s; ∀ uint q; ∀ uint a; ∀ bool b;
    (subscriptions[q][a].active == b → p != q →
      [ cancel(p, s); ] subscriptions[q][a].active == b) } := by sol_prove
theorem frame_payer : ⊢ dl!{ ∀ uint p; ∀ uint s; ∀ uint q; ∀ uint a; ∀ bool b;
    (subscriptions[q][a].active == b → s != a →
      [ cancel(p, s); ] subscriptions[q][a].active == b) } := by sol_prove

/-! ## A write in a loop -/

/-- One write to a nested mapping keeps an inactive entry inactive. -/
theorem single_write : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false →
      [ subscriptions[x][y].active = false; ] subscriptions[q][a].active == false) } := by
  sol_prove
/-- The same write in a loop, with that fact as invariant, stays open. -/
example : True := by
  fail_if_success
    (have : ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint x; ∀ uint y;
        (subscriptions[q][a].active == false → [ uint i = 0;
          /// @custom:key invariant subscriptions[q][a].active == false
          while (i < y) { subscriptions[x][i].active = false; unchecked { ++i; } };
        ] subscriptions[q][a].active == false) } := by
      sol_prove
      all_goals (sol_leaf; sol_close))
  trivial
/-- A loop that writes nothing closes. -/
theorem loop_reads : ⊢ dl!{ ∀ uint n; ∀ uint y; (total == n → [ uint i = 0;
      /// @custom:key invariant total == n
      while (i < y) { unchecked { ++i; } }; ] total == n) } := by
  sol_prove
  all_goals (sol_leaf; sol_close)
end Import

/-! ## The contract -/

section Contract
local instance inContract : InContract := ⟨Subscriptions⟩

/-- What is left of `chargeMany`: its guard. -/
theorem chargeMany_paused : ⊢ dl!{ ∀ uint x; ∀ uint y; (paused == true →
    [ uint[] memory payers = new uint[](y); chargeMany(x, payers); ] false) } := by sol_prove

/-- `createPlan` counts up by one. Not closed: the unchecked addition follows a memory struct.
Without the struct the same tactics close it (`count_up`). -/
example : True := by
  fail_if_success (have : ⊢ dl!{ ∀ uint n; ∀ uint x; ∀ uint y; (planCount == n → n < 5 →
    [ createPlan(x, uint64(y)); ] planCount == n + 1) } := by sol_prove)
  trivial
theorem count_up : ⊢ dl!{ ∀ uint n; (planCount == n → n < 5 →
    [ unchecked { planCount = planCount + 1; }; ] planCount == n + 1) } := by
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- The constructor's `token_ == address(0) || feeRecipient_ == address(0)` guard, read back as a
postcondition. `constructor_token` and `constructor_recipient` are its two halves. -/
example : True := by
  fail_if_success (have : ⊢ dl!{ ∀ uint t; ∀ uint f; ∀ uint b;
    [ constructor(t, f, b); ] (token != 0 ∧ feeRecipient != 0) } := by sol_prove)
  trivial

/-- `sol_prove` does not combine two order premises to close a branch; `sol_auto` does here. -/
example : True := by
  fail_if_success (have : ⊢ dl!{ ∀ uint y; (y <= planCount →
    [ bool c = planCount < y; ] c == false) } := by sol_prove)
  trivial
theorem order_premises : ⊢ dl!{ ∀ uint y; (y <= planCount →
    [ bool c = planCount < y; ] c == false) } := by sol_auto
end Contract

/-- info: 'Solidity.Examples.Stress.Subscriptions.chargeMany_paused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chargeMany_paused

end Solidity.Examples.Stress.Subscriptions
