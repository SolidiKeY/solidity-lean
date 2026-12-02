// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/AbstractHook.lean
pragma solidity 0.8.34;

// Local Contract definition C at source line 30
contract C {

// Lean specification: ensures \result == 42;
  function a() internal view  returns (uint256) { return 42; }
// Lean specification: ensures \result == 42;
  function b() public view returns (uint256) { return a(); }
}
