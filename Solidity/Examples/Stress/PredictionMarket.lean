import Solidity.Calculus.Surface
import Solidity.Examples.Stress.PredictionMarket.Solvency
import Solidity.Examples.Stress.PredictionMarket.Specs

/-! # Stress test: a binary prediction market

`PredictionMarket/PredictionMarket.sol`, 230 lines written for this test, is imported from
solc's syntax tree unchanged (`Source`). The constructor and eight of the nine functions meet their
`@custom:key` specification by `sol_prove` alone (`Specs`); `buy` needs a hand proof on top
(`buy_spec`). No specification speaks of the ether `redeem` and `refund` send, or of callbacks.
`solvent` is the contract-wide result: all payouts together stay within the pot.

Below, what the automation did not close, on small contracts. Each `fail_if_success` is a
checked failure; the statement is then proved another way, so none of them is false. -/

namespace Solidity.Examples.Stress.PredictionMarket.Blockers
set_option Elab.async false
def Small : Contract := contract!{ uint256 o; uint256 t; uint256 u; bool e; mapping(address => uint256) m; mapping(address => uint256) n;
  ensures o == \old(o);
  function pay() public payable { t += msg.value; }
  ensures block.timestamp < a;
  function after(uint256 a) public { if (a <= block.timestamp) { revert(); } o = a; }
  ensures !(a <= block.timestamp);
  function notBefore(uint256 a) public { if (a <= block.timestamp) { revert(); } o = a; }
  requires m[msg.sender] <= t; ensures m[msg.sender] == \old(m[msg.sender]) + msg.value;
  function credit() public payable { t += msg.value; unchecked { m[msg.sender] += msg.value; } }
  requires m[msg.sender] <= t && n[msg.sender] <= u;
  ensures m[msg.sender] == \old(m[msg.sender]) + msg.value;
  function creditTwo() public payable { t += msg.value; unchecked { m[msg.sender] += msg.value; } }
  function payOut() public returns (uint256 a) {
    require(!e); e = true; a = m[msg.sender] + n[msg.sender]; require(a != 0);
    bool ok = msg.sender.send(a); require(ok); e = false; }
}
local instance small : InContract := ⟨Small⟩
open scoped Scoped
/-- `sol_prove` leaves this payable function open: the booking of `msg.value` is outside its closers. -/
example : ⊢ spec!{ pay } := by (fail_if_success (sol_prove; done)); sol_auto
/-- After `if (a <= b) revert`, `sol_prove` closes `!(a <= b)`, as the market says it, but not `b < a`. -/
example : ⊢ spec!{ notBefore } := by sol_prove
example : ⊢ spec!{ after } := by (fail_if_success (sol_prove; done)); sol_auto
theorem credit_spec : ⊢ spec!{ credit } := by sol_auto
/-- One more precondition, on other variables, and `sol_auto` gives up. `buy` has this shape, twice. -/
example : ⊨ᶠ spec!{ creditTwo } := by
  fail_if_success exact Proves.fmlValid (by sol_auto)
  exact fun σ h => credit_spec.fmlValid σ ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
/-- A quotient of zero, needed for "whoever redeems held shares" (`redeem_pays_claim`). -/
example : ⊨ᶠ dl!{ ∀ uint r; ∀ uint b; (r = 0 / b → r = 0) } := by
  fail_if_success exact Proves.fmlValid (by sol_auto)
  exact fun σ r b h => Is.to_eq ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ((Is.quot (k := r.val) ⟨_, rfl, rfl⟩
    (Is.may ⟨_, rfl, rfl⟩) (Is.may ⟨_, rfl, rfl⟩) h).trans (Int.zero_ediv _))
/-- In a short function `sol_auto` finds the ether sent. With two `delete`s, a total and one more guard,
as in `redeem` and `refund`, it runs out of heartbeats (measured; `Specs` pins `sol_prove` on `refund`). -/
example : ⊢ dl!{ { oldNet := net } [ uint r; r = payOut(); ]
    (¬msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - r) } := by sol_auto
end Solidity.Examples.Stress.PredictionMarket.Blockers
/-- info: 'Solidity.Examples.Stress.PredictionMarket.solvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.Stress.PredictionMarket.solvent
