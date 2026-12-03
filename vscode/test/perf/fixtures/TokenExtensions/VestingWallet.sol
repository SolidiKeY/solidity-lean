// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/TokenExtensions/VestingWallet.lean
pragma solidity 0.8.34;

// Local Contract definition VestingWallet at source line 21
contract VestingWallet {

  uint _released;
  address _owner;
  uint immutable _start;
  uint immutable _duration;
// Lean specification: ensures _owner == beneficiary && beneficiary != address(0) && _start == startTimestamp && _duration == durationSeconds;
  constructor(address beneficiary, uint startTimestamp, uint durationSeconds) {
    if (beneficiary == address(0)) { revert(); }
    _owner = beneficiary;
    _start = startTimestamp;
    _duration = durationSeconds;
  }
// Lean specification: ensures \result == _start + _duration;
  function end_() internal returns (uint) { return _start + _duration; }
// Lean specification: ensures timestamp < _start -> \result == 0;
// Lean specification: ensures timestamp >= _start + _duration -> \result == totalAllocation;
// Lean specification: ensures \result <= totalAllocation;
  function _vestingSchedule(uint totalAllocation, uint timestamp) internal returns (uint) {
    if (timestamp < _start) { return 0; } else {
      uint e = end_();
      if (timestamp >= e) { return totalAllocation; } else { return (totalAllocation * (timestamp - _start)) / _duration; }
    }
  }
// Lean specification: ensures block.timestamp < _start -> _released == \old(_released);
// Lean specification: ensures _released >= \old(_released);
// Lean specification: ensures block.timestamp >= _start + _duration && _owner != address(this) -> address(this).balance == 0;
  function release() internal {
    uint total = address(this).balance + _released;
    uint vested = _vestingSchedule(total, block.timestamp);
    uint amount = vested - _released;
    _released += amount;
    require(address(this).balance >= amount);
    (bool success, ) = _owner.call{value: amount}("");
    require(success);
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract VestingWalletEditorLiterals is VestingWallet {
  constructor(address beneficiary, uint start, uint duration)
    VestingWallet(beneficiary, start, duration) {}
  function vestedHundredForEditor(uint timestamp) external returns (uint) {
    return _vestingSchedule(100, timestamp);
  }
}
