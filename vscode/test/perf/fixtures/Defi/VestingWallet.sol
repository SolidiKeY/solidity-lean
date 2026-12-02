// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/VestingWallet.lean
pragma solidity 0.8.34;

// Local Contract definition VestingWallet at source line 46
contract VestingWallet {

  uint256 private _released;
  address private immutable _beneficiary;
  uint64 private immutable _start;
  uint64 private immutable _duration;
// Lean specification: ensures _beneficiary == beneficiaryAddress && beneficiaryAddress != 0;
// Lean specification: ensures _start == startTimestamp && _duration == durationSeconds && _released == 0;
  constructor(address beneficiaryAddress, uint64 startTimestamp, uint64 durationSeconds) payable {
    require(beneficiaryAddress != address(0), "VestingWallet: beneficiary is zero address");
    _beneficiary = beneficiaryAddress;
    _start = startTimestamp;
    _duration = durationSeconds;
  }
// Lean specification: ensures \result == _beneficiary;
  function beneficiary() public view returns (address) {
    return _beneficiary;
  }
// Lean specification: ensures \result == _start;
  function start() public view returns (uint256) {
    return _start;
  }
// Lean specification: ensures \result == _duration;
  function duration() public view returns (uint256) {
    return _duration;
  }
// Lean specification: ensures \result == _released;
  function released() public view returns (uint256) {
    return _released;
  }
// Lean specification: ensures timestamp < _start -> \result == 0;
// Lean specification: ensures timestamp > _start + _duration -> \result == totalAllocation;
// Lean specification: ensures _start <= timestamp && timestamp <= _start + _duration ->
// Lean specification: \result == totalAllocation * (timestamp - _start) / _duration;
  function _vestingSchedule(uint256 totalAllocation, uint64 timestamp) internal view returns (uint256) {
    if (timestamp < start()) {
      return 0;
    } else if (timestamp > start() + duration()) {
      return totalAllocation;
    } else {
      return (totalAllocation * (timestamp - start())) / duration();
    }
  }
// Lean specification: ensures timestamp < _start -> \result == 0;
// Lean specification: ensures timestamp > _start + _duration ->
// Lean specification: \result == address(this).balance + _released;
// Lean specification: ensures _start <= timestamp && timestamp <= _start + _duration ->
// Lean specification: \result == (address(this).balance + _released) * (timestamp - _start) / _duration;
  function vestedAmount(uint64 timestamp) public view returns (uint256) {
    return _vestingSchedule(address(this).balance + released(), timestamp);
  }
// Lean specification: requires block.timestamp <= 18446744073709551615;
// Lean specification: ensures block.timestamp < _start -> \result + _released == 0;
// Lean specification: ensures block.timestamp > _start + _duration ->
// Lean specification: \result == address(this).balance;
// Lean specification: ensures _start <= block.timestamp && block.timestamp <= _start + _duration ->
// Lean specification: \result + _released == (address(this).balance + _released) * (block.timestamp - _start) / _duration;
  function releasable() public view returns (uint256) {
    return vestedAmount(uint64(block.timestamp)) - released();
  }
// Lean specification: requires block.timestamp <= 18446744073709551615;
// Lean specification: ensures _released >= \old(_released);
// Lean specification: ensures block.timestamp < _start -> _released == 0;
// Lean specification: ensures _beneficiary != this && block.timestamp > _start + _duration ->
// Lean specification: address(this).balance == 0;
// Lean specification: ensures _beneficiary != this && _start <= block.timestamp && block.timestamp <= _start + _duration ->
// Lean specification: _released == (address(this).balance + _released) * (block.timestamp - _start) / _duration;
// Lean specification: ensures _beneficiary != this ->
// Lean specification: net(_beneficiary) == \old(net(_beneficiary)) - (_released - \old(_released));
// Lean specification: ensures _beneficiary == this -> net(_beneficiary) == \old(net(_beneficiary));
  function release() public {
    uint256 amount = releasable();
    _released += amount;
    payable(beneficiary()).transfer(amount);
  }
}
