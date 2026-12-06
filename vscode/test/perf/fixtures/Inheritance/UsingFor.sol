// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/UsingFor.lean
pragma solidity 0.8.34;

// Local Contract definition C at source line 32
contract C {

// Lean specification: ensures \result == 2 * self;
  function D_double(uint self) public returns (uint) { return 2 * self; }
// Lean specification: ensures \result == 2 * a;
  function f(uint a) public returns (uint) { return D_double(a); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract CEditorLiterals is C {
  function doubleTwentyOneForEditor() external returns (uint) { return D_double(21); }
}
