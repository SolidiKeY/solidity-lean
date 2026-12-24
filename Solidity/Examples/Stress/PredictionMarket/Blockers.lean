import Solidity.Calculus.Surface
import Solidity.Examples.Stress.PredictionMarket.Runs

/-! # What the automation did not close, on small contracts

Each `fail_if_success` is a checked failure; the statement itself is then proved another way,
so none of these is false. -/

namespace Solidity.Examples.Stress.PredictionMarket.Blockers
open Solidity.Examples.Stress.PredictionMarket
set_option Elab.async false

def Small : Contract := contract!{
  uint256 o; uint256 t; uint256 u; bool e; mapping(address => uint256) m; mapping(address => uint256) n;
  ensures o == \old(o);
  function pay() public payable { t += msg.value; }
  requires m[msg.sender] <= t;
  ensures m[msg.sender] == \old(m[msg.sender]) + msg.value;
  function credit() public payable { t += msg.value; unchecked { m[msg.sender] += msg.value; } }
  requires m[msg.sender] <= t && n[msg.sender] <= u;
  ensures m[msg.sender] == \old(m[msg.sender]) + msg.value;
  function creditTwo() public payable { t += msg.value; unchecked { m[msg.sender] += msg.value; } }
  ensures block.timestamp < a;
  function after(uint256 a) public { if (a <= block.timestamp) { revert(); } o = a; }
  ensures !(a <= block.timestamp);
  function notBefore(uint256 a) public { if (a <= block.timestamp) { revert(); } o = a; }
  function payOut() public returns (uint256 a) {
    require(!e); e = true; a = m[msg.sender] + n[msg.sender]; require(a != 0);
    bool ok = msg.sender.send(a); require(ok); e = false; }
}
section
local instance small : InContract := ⟨Small⟩
open scoped Scoped

/-! **Payable functions.** `sol_prove` closes no payable function, not even this one: the
booking of `msg.value` in `net` and `selfBalance` is outside its leaf closers. -/
example : ⊢ spec!{ pay } := by
  fail_if_success (sol_prove; done)
  sol_auto

/-! **Unchecked credit under a checked total.** `credit` closes; with one more precondition,
about two other variables, `sol_auto` gives up. The market's `buy` has that shape, twice. -/
example : ⊢ spec!{ credit } := by sol_auto
example (h : ⊨ᶠ spec!{ creditTwo }) : ⊨ᶠ spec!{ creditTwo } := by
  fail_if_success exact Proves.fmlValid (by sol_auto)
  exact h

/-! **A guard and its converse.** After `if (a <= b) revert`, `sol_prove` closes `!(a <= b)`
and leaves `b < a` open. The market's guards are written the first way for that reason. -/
example : ⊢ spec!{ notBefore } := by sol_prove
example : ⊢ spec!{ after } := by
  fail_if_success (sol_prove; done)
  sol_auto

/-! **A quotient of zero.** The clause "whoever redeems held shares" needs it. -/
theorem zero_quotient : ⊨ᶠ dl!{ ∀ uint r; ∀ uint b; (r = 0 / b → r = 0) } := by
  fail_if_success exact Proves.fmlValid (by sol_auto)
  intro σ r b h
  have q := (Is.quot (q := r.val) ⟨_, rfl, rfl⟩ (Is.may ⟨_, rfl, rfl⟩) (Is.may ⟨_, rfl, rfl⟩) h).1
  exact Is.to_eq ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (q.trans (Int.zero_ediv _))
example : ⊢ dl!{ ∀ uint r; ∀ uint b; (r = 0 * b → r = 0) } := by sol_auto

/-! **The ether a call sends.** In a short function the closer finds the payment. -/
example : ⊢ dl!{ { oldNet := net } [ uint r; r = payOut(); ]
    (¬msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - r) } := by sol_auto
end
end Solidity.Examples.Stress.PredictionMarket.Blockers
