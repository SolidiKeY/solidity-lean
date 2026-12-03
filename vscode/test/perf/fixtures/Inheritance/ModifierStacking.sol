// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/ModifierStacking.lean
pragma solidity 0.8.34;

// Local Contract definition C at source line 32
contract C {

  uint256 public a;
  modifier mod(uint256 x) { a += x; _; }
// Lean specification: ensures a == \old(a) + 2 + 5 + x && \result == a;
  function f(uint256 x) public mod(2) mod(5) mod(x) returns (uint256) { return a; }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfModified(uint256 x) public returns (uint256) { return f(x); }
}
