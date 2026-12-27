import Solidity.Examples.Stress.PaymentChannel.Close

/-!
# Stress test: a unidirectional payment channel

The contract is `PaymentChannel/PaymentChannel.sol`; `PaymentChannel/Contract.lean`
imports it and pins what the importer refuses.  Its `@custom:key` clauses are
the specifications.

**Reading.**  `⊨ᶠ spec!{ f }` is partial correctness: *if* `f` completes, its
`ensures`, its storage frame and the invariants hold.  A guard is therefore an
`ensures` on the old state (`msg.sender == sender && !\old(closed)`): a call that
breaks it reverts.  Payable functions assume `msg.value < 2^128`.  Payments run
**without callbacks** (`docs/options.md`): re-entry is not covered, nor are gas
and the contract's own balance.  With re-entry `withdraw_spec` is false: the
channel stays open, so a recipient that redeems a later voucher while it is paid
leaves `withdrawn` above the outer `cumulativeAmount`.

**Proved.**  Of the nine external and public functions, seven: `topUp`, `extend`,
`withdraw`, `close`, `claimTimeout`, `claimRefund`, `remaining`; and the
constructor of `Opening.sol`.  `extend_succeeds` and `topUp_succeeds` are the
other direction, where no foreign code runs.

**Not proved.**  `voucherDigest`; `closeWithSignature` and the channel's own
constructor, which do not import; that a redeemed voucher was signed by the
sender, which a clause cannot say.  The four private functions are proved only
as inlined into their callers.

**Contract-wide.**  Three invariants of the contract are its ledger: the
recipient's net payment is `-withdrawn`, the sender's is `deposit` while the
channel is open and `withdrawn + pendingRefund` once it is closed.  `Opening`'s
constructor establishes them, every proved function keeps them, and
`recipient_paid_at_most_deposit` reads the claim off them.  That these add up to
every sequence of calls is the usual argument, not a theorem here; and nothing
is claimed for a party that is the channel itself.
-/

namespace Solidity.Examples.Stress.PaymentChannel
open scoped Scoped
set_option Elab.async false

section Opening
local instance : InContract := ⟨Opening⟩

/-- The constructor, `DOMAIN_SEPARATOR` being a parameter: it fixes the parties,
the deposit and the expiration, and establishes the invariants. -/
path_theorem constructor_spec : spec!{ constructor }

end Opening

local instance : InContract := ⟨PaymentChannel⟩

/-- `topUp`: the open channel's sender adds `msg.value > 0` to `deposit`. -/
path_theorem topUp_spec : spec!{ topUp }

/-- `extend`: the open channel's sender sets a strictly later expiration. -/
theorem extend_spec : ⊢ spec!{ extend } := by sol_auto

/-- `claimTimeout`: at or after the expiration, the open channel's sender
receives `deposit - withdrawn` and the channel is closed. -/
path_theorem claimTimeout_spec : spec!{ claimTimeout }

/-- `claimRefund`: the sender receives a nonzero `pendingRefund`, once. -/
path_theorem claimRefund_spec : spec!{ claimRefund }

/-- `remaining`: `deposit - withdrawn`, no storage changed. -/
theorem remaining_spec : ⊢ spec!{ remaining } := by sol_auto

/-- `extend` does not revert when it is sent no ether and its three guards hold. -/
theorem extend_succeeds : ⊢ dl!{ ∀ uint t; msg.value == 0 ∧
    msg.sender == sender ∧ closed == false ∧ expiration < t → ⟨ extend(t); ⟩ true } := by sol_auto

/-- `topUp` does not revert when its guards hold and the sum fits a word. -/
theorem topUp_succeeds : ⊢ dl!{ msg.sender == sender ∧ closed == false ∧ msg.value > 0 ∧
    toInt(deposit) + toInt(msg.value) <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 →
    ⟨ topUp(); ⟩ true } := by sol_auto

/-- **The recipient is paid at most the deposit, and the sender gets the rest
back**, in every state with the invariants: the recipient's payments are between
0 and `deposit`; and once the channel is closed and no refund is pending, the
channel has kept nothing of either party (`net` is received minus paid). -/
theorem recipient_paid_at_most_deposit : ⊨ᶠ dl!{
    withdrawn <= deposit ∧ (recipient != this → net(recipient) + toInt(withdrawn) = 0) ∧
    (sender != this ∧ closed == true → net(sender) - toInt(withdrawn) = toInt(pendingRefund)) →
    (recipient != this → net(recipient) <= 0 ∧ 0 <= net(recipient) + toInt(deposit)) ∧
    (recipient != this ∧ sender != this ∧ closed == true ∧ pendingRefund == 0 →
      net(sender) + net(recipient) = 0) } := by sol_close

/-- info: 'Solidity.Examples.Stress.PaymentChannel.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.topUp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms topUp_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.extend_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extend_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.claimTimeout_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claimTimeout_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.claimRefund_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claimRefund_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.remaining_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remaining_spec
/-- info: 'Solidity.Examples.Stress.PaymentChannel.extend_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extend_succeeds
/-- info: 'Solidity.Examples.Stress.PaymentChannel.topUp_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms topUp_succeeds
/-- info: 'Solidity.Examples.Stress.PaymentChannel.recipient_paid_at_most_deposit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms recipient_paid_at_most_deposit

/-! ## What did not go through

The importer's two refusals are pinned in `PaymentChannel/Contract.lean`. -/

/-- error: sol_within: failed, or past 150000000 heartbeats -/
#guard_msgs in
/-- `sol_auto` proves `extend` and `remaining` above, but not `claimTimeout`. -/
example : ⊢ spec!{ claimTimeout } := by sol_within 150000 (sol_auto)

/-- error: sol_within: failed, or past 20000000 heartbeats -/
#guard_msgs in
/-- `voucherDigest`, a public view function, is **not proved**, although it only
claims to change nothing.  Its two hashes are likely the cause: the walk unrolls
them byte by byte. -/
example : ⊢ spec!{ voucherDigest } := by sol_within 20000 (sol_auto)

/-- `Prog.within .view`, which the call rules ask for, is false of a view callee
that hashes in memory; `viewCall_valid` asks for `Prog.withinW`. -/
example : withdraw_spec.body.within .view = false ∧ withdraw_spec.body.withinW .view = true := by
  decide +kernel

/-- A clause cannot name the hash or the signer, so "signed by the sender" cannot
be stated.  The clause grammar refuses the call. -/
def refusesClause (clause : String) : Lean.CoreM Bool := do
  let src := s!"contract!\{ address a; ensures {clause}; function f(bytes32 h) external \{ } }"
  return !(Lean.Parser.runParserCategory (← Lean.getEnv) `term src).isOk

#guard_msgs in run_meta do
  unless !(← refusesClause "a == a") && (← refusesClause "ecrecover(h, 27, h, h) == a") &&
    (← refusesClause "h == keccak256(abi.encode(a))") do throwError "a clause's verdict changed"

/-- `0 - withdrawn` in a clause is a checked `uint` subtraction, with no value
once something is withdrawn: `net(recipient) == 0 - withdrawn` is then false,
whatever was paid.  The invariant is therefore `net(recipient) + withdrawn == 0`. -/
example : ⊨ᶠ dl!{ withdrawn > 0 → ¬(net(recipient) = toInt(0 - withdrawn)) } := by sol_close

/-- `spec!{ _redeem }`, which the importer does not ask for, adds the contract's
invariants, and `_redeem` breaks one by design: it books a voucher before the
payment.  So that obligation is out of reach. -/
theorem redeem_breaks_invariant : ⊢ dl!{ ∀ uint c; recipient != this ∧
    net(recipient) + toInt(withdrawn) = 0 ∧ withdrawn < c ∧ c <= deposit →
    ⟨ _redeem(c); ⟩ ¬(net(recipient) + toInt(withdrawn) = 0) } := by sol_auto

/-- What `_redeem` does guarantee. -/
theorem redeem_books : ⊢ dl!{ ∀ uint c; ∀ uint w; w == withdrawn →
    [ uint256 a = _redeem(c); ] (w <= c ∧ c <= deposit ∧ withdrawn == c ∧ a == c - w) } := by
  sol_auto

end Solidity.Examples.Stress.PaymentChannel
