// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Swc/IntegerOverflowMinimalFixed.lean
pragma solidity 0.8.34;

// Local Contract definition IntegerOverflowMinimal at source line 23
contract IntegerOverflowMinimal {

  uint public count;
  function sub(uint256 a, uint256 b) internal pure returns (uint256) {
    require(b <= a);
    return a - b;
  }
// Lean specification: ensures count == \old(count) - input;
  function run(uint256 input) public {
    count = sub(count, input);
  }
}
