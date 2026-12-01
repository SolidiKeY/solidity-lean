// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/SuperInConstructor.lean
pragma solidity 0.8.34;

// Local Contract definition D at source line 39
contract D {

  uint256 data;
// Lean specification: ensures \result == 1;
  function A_f() public virtual returns (uint256 r) { return 1; }
// Lean specification: ensures \result == 3;
  function B_f() public virtual  returns (uint256 r) { return A_f() | 2; }
// Lean specification: ensures \result == 7;
  function C_f() public virtual  returns (uint256 r) { return B_f() | 4; }
// Lean specification: ensures data == 15;
  constructor() { data = C_f() | 8; }
// Lean specification: ensures \result == data;
  function f() public  returns (uint256 r) { return data; }
}
