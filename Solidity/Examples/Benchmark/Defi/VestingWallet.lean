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
everything after the end, pro rata between, truncated), that `released() +
releasable()` is the vested amount, and that `release()` books it and pays
the beneficiary exactly what it books. `net(a)` is what `a` has paid in, so a
payment to `a` lowers it. The clauses of `release()` read the state after the
payment: for a beneficiary other than the wallet, balance plus `_released`
is still the total allocation.

Two limits of the clause language shape them. It has no cast, so the clauses
of `releasable()` and `release()` assume `block.timestamp` fits 64 bits, where
`uint64(block.timestamp)` is the identity. And a clause adds `_start +
_duration` at `uint64`, where the program adds the getters' `uint256`: when
that sum does not fit 64 bits the pro-rata clause is vacuous (the after-end
branch is then unreachable). The complete form, guarded by `timestamp -
_start <= _duration`, is not closed by `sol_auto` at the pro-rata leaf.

`Benchmark/FixedPoint/Vesting.lean` has the accounting kernel of the same
source with bound specifications (vested at most the allocation); this module
is the wallet with its getters and payment, and the exact phase equations.

Verdicts: constructor, `beneficiary`, `start`, `duration`, `released` and
`_vestingSchedule` proved; `vestedAmount`, `releasable` and `release` unknown.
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
  ensures timestamp > _start + _duration ->
    \result == address(this).balance + _released;
  ensures _start <= timestamp && timestamp <= _start + _duration ->
    \result == (address(this).balance + _released) * (timestamp - _start) / _duration;
  function vestedAmount(uint64 timestamp) public view returns (uint256) {
    return _vestingSchedule(address(this).balance + released(), timestamp);
  }
  requires block.timestamp <= 18446744073709551615;
  ensures block.timestamp < _start -> \result + _released == 0;
  ensures block.timestamp > _start + _duration ->
    \result == address(this).balance;
  ensures _start <= block.timestamp && block.timestamp <= _start + _duration ->
    \result + _released == (address(this).balance + _released) * (block.timestamp - _start) / _duration;
  function releasable() public view returns (uint256) {
    return vestedAmount(uint64(block.timestamp)) - released();
  }
  requires block.timestamp <= 18446744073709551615;
  ensures _released >= \old(_released);
  ensures block.timestamp < _start -> _released == 0;
  ensures _beneficiary != this && block.timestamp > _start + _duration ->
    address(this).balance == 0;
  ensures _beneficiary != this && _start <= block.timestamp && block.timestamp <= _start + _duration ->
    _released == (address(this).balance + _released) * (block.timestamp - _start) / _duration;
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

/-- `releasable()`: `released() + releasable()` is the vested amount now.
Unknown: `sol_auto` stops at the before-start leaf,
`result + find(storage, _released) = 0` after `{ se1 := se5 - se2 }` with
`se5 = 0` and `se2` the inlined `released()`. Missing: the no-underflow fact
of a checked `-` that returned (here it gives `_released = 0`). -/
def releasable_obligation : Fml VestingWallet [] := spec!{ releasable }
/-- `release()`: books the releasable amount and pays it to the beneficiary.
Unknown: `sol_auto` stops at the before-start leaf, after
`{ se2 := se6 - se3 }`, `save(storage, _released, … + se1)` and
`{ pay(se21,se1) }`. Missing: the same no-underflow fact, and the paid
`selfBalance` and `oldNet` debit across the save. -/
def release_obligation : Fml VestingWallet [] := spec!{ release }

end Solidity.Examples.Benchmark.Defi.VestingWallet
