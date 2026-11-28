import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# DeFi: linear Ether vesting wallet

Source: OpenZeppelin Contracts v4.9.6, `finance/VestingWallet.sol`:
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/finance/VestingWallet.sol>.

Changes: the Ether half only (the ERC20 overloads `released(token)`,
`releasable(token)`, `release(token)`, `vestedAmount(token, …)` call another
contract and are omitted, with `_erc20Released`); events and the empty
`receive()` are omitted; `Address.sendValue(payable(beneficiary()), amount)`
is `transfer`, this model's payment without a recipient callback; the
getters `beneficiary()`, `start()`, `duration()` are kept and called as in
the source. Statement order (book `_released`, then pay) is the source's.

The clauses state the schedule in its three phases (nothing before the start,
everything after the end, pro rata between, truncated) and that `release()`
pays the beneficiary exactly what it books. `net(a)` is what `a` has paid in,
so a payment to `a` lowers it.

Verdicts: constructor, `beneficiary`, `start`, `duration`, `released` and
`_vestingSchedule` proved; `vestedAmount` unknown; `releasable` and `release`
unknown at admission (below).
-/
namespace Solidity.Examples.Benchmark.Defi.VestingWallet

def VestingWallet : Contract := contract!{
  uint256 private _released;
  address private immutable _beneficiary;
  uint64 private immutable _start;
  uint64 private immutable _duration;
  ensures _beneficiary == beneficiaryAddress && beneficiaryAddress != 0;
  ensures _start == startTimestamp && _duration == durationSeconds && _released == 0;
  constructor(address beneficiaryAddress, uint64 startTimestamp, uint64 durationSeconds) payable {
    require(beneficiaryAddress != address(0), "VestingWallet: beneficiary is zero address");
    _beneficiary = beneficiaryAddress;
    _start = startTimestamp;
    _duration = durationSeconds;
  }
  ensures \result == _beneficiary;
  function beneficiary() public view returns (address) {
    return _beneficiary;
  }
  ensures \result == _start;
  function start() public view returns (uint256) {
    return _start;
  }
  ensures \result == _duration;
  function duration() public view returns (uint256) {
    return _duration;
  }
  ensures \result == _released;
  function released() public view returns (uint256) {
    return _released;
  }
  ensures timestamp < _start -> \result == 0;
  ensures timestamp > _start + _duration -> \result == totalAllocation;
  ensures _start <= timestamp && timestamp <= _start + _duration ->
    \result == totalAllocation * (timestamp - _start) / _duration;
  function _vestingSchedule(uint256 totalAllocation, uint64 timestamp) internal view returns (uint256) {
    if (timestamp < start()) {
      return 0;
    } else if (timestamp > start() + duration()) {
      return totalAllocation;
    } else {
      return (totalAllocation * (timestamp - start())) / duration();
    }
  }
  ensures timestamp < _start -> \result == 0;
  ensures timestamp > _start + _duration -> \result == address(this).balance + _released;
  ensures _start <= timestamp && timestamp <= _start + _duration ->
    \result == (address(this).balance + _released) * (timestamp - _start) / _duration;
  function vestedAmount(uint64 timestamp) public view returns (uint256) {
    return _vestingSchedule(address(this).balance + released(), timestamp);
  }
  function releasable() public view returns (uint256) {
    return vestedAmount(block.timestamp) - released();
  }
  ensures _released >= \old(_released);
  ensures _beneficiary != this ->
    net(_beneficiary) == \old(net(_beneficiary)) - (_released - \old(_released));
  ensures _beneficiary == this -> net(_beneficiary) == \old(net(_beneficiary));
  function release() public {
    uint256 amount = releasable();
    _released += amount;
    payable(beneficiary()).transfer(amount);
  }
}
local instance : InContract := ⟨VestingWallet⟩
open scoped Scoped

/-- The deployment fixes beneficiary, start and duration; nothing is released. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
/-- `beneficiary()` returns the beneficiary. -/
theorem beneficiary_spec : ⊢ spec!{ beneficiary } := by sol_prove
/-- `start()` returns the start timestamp. -/
theorem start_spec : ⊢ spec!{ start } := by sol_prove
/-- `duration()` returns the vesting duration. -/
theorem duration_spec : ⊢ spec!{ duration } := by sol_prove
/-- `released()` returns the Ether already released. -/
theorem released_spec : ⊢ spec!{ released } := by sol_prove
/-- `_vestingSchedule`: zero before the start, everything after the end, pro
rata between (`sol_prove` leaves the two early-return leaves; `sol_auto` closes them). -/
theorem _vestingSchedule_spec : ⊢ spec!{ _vestingSchedule } := by sol_auto
/-- `vestedAmount(timestamp)`: the schedule of `address(this).balance + released()`.
Unknown: `sol_auto` closes the before-start and pro-rata leaves and stops at
the after-end leaf, `result = selfBalance + find(storage, _released)` after
`{ se5 := selfBalance + se3 }` (`se3` the inlined `released()`), with both
other guards contradictory. Missing: the closer does not carry the checked
sum of `selfBalance` and an inlined getter result to the same sum in the clause. -/
def vestedAmount_obligation : Fml VestingWallet [] := spec!{ vestedAmount }

/-! `releasable()` and `release()` are unknown at admission: the obligation
inlines `vestedAmount(uint64(block.timestamp))` and the elaborator rejects the
inlined cast argument, so neither `spec!{ … }` is a formula yet. The natural
clauses (kept on `release()` where the clause language can say them; it has
no cast, so the three phases at `uint64(block.timestamp)` are not written):
`released() + releasable()` is `vestedAmount(uint64(block.timestamp))`, and
`release()` books that amount and pays it to the beneficiary. -/

/-- error: Solidity elaboration failed: a uint where a uint64 is expected: write uint64(…) -/
#guard_msgs in #check spec!{ releasable }
/-- error: Solidity elaboration failed: a uint where a uint64 is expected: write uint64(…) -/
#guard_msgs in #check spec!{ release }

end Solidity.Examples.Benchmark.Defi.VestingWallet
