// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract Agent {
  uint total;
  uint value;

  /// @custom:key requires total < 100
  /// @custom:key ensures total == \old(total) + 1
  function inc() public {
    total = total + 1;
  }

  /// @custom:key ensures value == x
  function set(uint x) public {
    value = x;
  }

  /// @custom:key ensures \result == a
  function pick(uint a, uint b) public pure returns (uint) {
    if (b > a) { return a; }
    return a;
  }

  modifier capped() {
    require(total < 1000);
    _;
  }

  /// @custom:key requires total < 50
  /// @custom:key ensures total == \old(total) + 2
  function twice() public capped {
    inc();
    inc();
  }

  /// @custom:key box
  function countUp() public pure {
    uint i = 0;
    /// @custom:key invariant i <= 3
    while (i < 3)
    {
      i = i + 1;
    }
    assert(i == 3);
  }
}
