// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Swc/IntegerOverflowMinimal.lean
pragma solidity 0.8.34;

// Local Contract definition IntegerOverflowMinimal at source line 25
contract IntegerOverflowMinimal {

  uint public count;
// Lean specification: ensures count == \old(count) - input;
  function run(uint256 input) public {
    unchecked { count -= input; }
  }
}

// Preparatory editor caller only; original contract and specifications remain above.
contract IntegerOverflowMinimalEditorCalls is IntegerOverflowMinimal {
  function runForEditor(uint256 input) external {
    run(input);
  }
}
