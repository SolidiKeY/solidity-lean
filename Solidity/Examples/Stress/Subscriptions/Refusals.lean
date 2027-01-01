import Solidity.Examples.Stress.Subscriptions

/-!
# What `Subscriptions` could not have, each with its smallest example

The first part is about `Refused.sol`, the second about `Subscriptions.sol` itself. A pinned
failure is `fail_if_success` or the exact error, next to the nearest statement that does hold; each failing
statement is a definition, so it does elaborate. When support arrives, the pin breaks.

Two failures are too slow to pin: `⊢ spec!{ subscribe }` in one goal runs out of heartbeats
(`Parts.lean` proves it in two), and `⊢ spec!{ charge }` leaves a goal open after two minutes
(`Charge.lean` proves it without the premises).

`chargeMany` has no proof beyond `chargeMany_paused`: relating its loop to the state before
it needs `\old` in the invariant (`old_in_invariant`), and even with the old value in a local the
step does not close ("A write in a loop").
-/

solc_import "Refused.ast.json" hash 0xd0e97b556858a8c4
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
theorem low_level_excluded : verdict "lowLevel" = some (.excluded,
    "Refused.sol:55: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented \
      external world effects exceed the recognized empty-data payment form.") := by decide +kernel
/-- A loop invariant cannot say `\old`; one without it is accepted. -/
theorem old_in_invariant : verdict "many" = some (.unsupported,
    "Refused.sol:68: the loop clause `invariant total == \\old(total)`: the specification language") ∧
    verdict "counted" = some (.elaborated, "") := by decide +kernel

/-! ## The payment -/

/-- The program of a box. -/
def boxOf : Fml Refused [] → (Δ : Ctx) × Prog Refused [] Δ
  | .modal _ P _ _ => ⟨_, P⟩
  | _ => ⟨_, .nil⟩
/-- `4` calls, and the token at `7` answers `true` to a payment of 3 by `5`. -/
def start : State Refused [] :=
  { State.init Refused with
    tx :=
      { msgSender := ⟨4, rfl⟩
        selfAddress := ⟨9, rfl⟩
        ext := [(⟨⟨7, rfl⟩, "transferFrom",
          [.uint ⟨5, rfl⟩, .uint ⟨4, rfl⟩, .uint ⟨3, rfl⟩]⟩,
          .ok [⟨1, rfl⟩])] } }
/-- **No specification can say that the token was paid.** A committed payment and no payment end in
the same state, so no postcondition tells them apart. `charge`'s clauses are about the schedule,
and the amounts and recipients of its two payments stay unproved. -/
theorem payment_unseen :
    (Prog.run start (boxOf dl!{ [ token = address(7); tried(5, 3); ] true }).2).map (·.st) =
      (Prog.run start (boxOf dl!{ [ token = address(7); ] true }).2).map (·.st) := rfl
/-- That payment does commit. -/
example : (match Prog.run start (boxOf dl!{ [ token = address(7); tried(5, 3); ] true }).2 with
    | .ok _ => true
    | .error _ => false) = true := rfl

/-! ## Two mapping keys -/

/-- `assignable subscriptions[planId][subscriber].active`: the frame of an entry under two keys
is not closed. -/
def Frame : Prop := ⊢ spec!{ cancel }
example : True := by
  fail_if_success (have : Frame := by unfold Frame; sol_prove; all_goals (sol_leaf; sol_close))
  trivial
/-- It holds, one key at a time. The clauses of `Subscriptions.sol` have this form. -/
theorem frame_plan : ⊢ dl!{ ∀ uint p; ∀ uint s; ∀ uint q; ∀ uint a; ∀ bool b;
    (subscriptions[q][a].active == b → p != q →
      [ cancel(p, s); ] subscriptions[q][a].active == b) } := by sol_prove

/-! ## A write in a loop -/

/-- Making entries inactive in a loop keeps an inactive entry inactive: not closed, with that fact
as invariant. For one write, without the loop, `cancel_inactive` (`Keeps.lean`) proves it. -/
def Loop : Prop := ⊢ dl!{ ∀ uint q; ∀ uint a; ∀ uint x; ∀ uint y;
    (subscriptions[q][a].active == false → [ uint i = 0;
      /// @custom:key invariant subscriptions[q][a].active == false
      while (i < y) { subscriptions[x][i].active = false; unchecked { ++i; } };
    ] subscriptions[q][a].active == false) }
example : True := by
  fail_if_success (have : Loop := by unfold Loop; sol_prove; all_goals (sol_leaf; sol_close))
  trivial
end Import

/-! ## The contract -/

section Contract
local instance inContract : InContract := ⟨Subscriptions⟩

/-- What is left of `chargeMany`: its guard. -/
theorem chargeMany_paused : ⊢ dl!{ ∀ uint x; ∀ uint y; (paused == true →
    [ uint[] memory payers = new uint[](y); chargeMany(x, payers); ] false) } := by sol_prove

/-- `createPlan` builds a struct of four members in memory, then counts up in `unchecked`. That the
count grows by one is not closed, so it is no clause of the specification. -/
def Count : Prop := ⊢ dl!{ ∀ uint n; (planCount == n → n < 5 →
    [ Plan memory m = Plan(msg.sender, uint64(5), true, 3);
      unchecked { planCount = planCount + 1; }; ] planCount == n + 1) }
/-- error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint n, find(storage, planCount) = n, n < 5,
    { mv1 := freshId(addM(«memory», «Plan{merchant:address;period:uint64;open:bool;price:uint}»)) ‖
        «memory» := addM(«memory», «Plan{merchant:address;period:uint64;open:bool;price:uint}») },
    { «memory» := write(«memory», mv1.merchant, msg.sender) }, { se2 := 5 },
    { «memory» := write(«memory», mv1.period, se2) },
    { «memory» := write(«memory», mv1.open, true) },
    { «memory» := write(«memory», mv1.price, 3) },
    { m := mv1 }, { se4 := find(storage, planCount) },
    { se3 := se4 +% 1 }, { storage := save(storage, planCount, se3) } ⟹ find(storage, planCount) = n + 1 } -/
#guard_msgs (whitespace := lax) in example : Count := by unfold Count; sol_auto
/-- Without the struct it is closed. -/
theorem count_up : ⊢ dl!{ ∀ uint n; (planCount == n → n < 5 →
    [ unchecked { planCount = planCount + 1; }; ] planCount == n + 1) } := by sol_auto

/-- The constructor's guard `token_ == address(0) || feeRecipient_ == address(0)`, read back from the
storage: `sol_prove` does not close it, nor does `sol_auto`, which takes over a minute to give up.
`constructor_token` and `constructor_recipient` are its two halves. -/
def BothSet : Prop := ⊢ dl!{ ∀ uint t; ∀ uint f; ∀ uint b;
    [ constructor(t, f, b); ] (token != 0 ∧ feeRecipient != 0) }
example : True := by
  fail_if_success (have : BothSet := by unfold BothSet; sol_prove)
  trivial

/-- `sol_prove` does not use an order premise to close a branch; `sol_auto` does here. -/
theorem order_premise : ⊢ dl!{ ∀ uint y; (y <= planCount →
    [ bool c = planCount < y; ] c == false) } := by
  fail_if_success (sol_prove; done)
  sol_auto
end Contract

/-- info: 'Solidity.Examples.Stress.Subscriptions.chargeMany_paused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chargeMany_paused

end Solidity.Examples.Stress.Subscriptions
