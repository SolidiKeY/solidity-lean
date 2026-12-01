// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/ModifierOrder.lean
pragma solidity 0.8.34;

// Local Contract definition D at source line 45
contract D {

  uint[] x;
  function A_constructor(uint a) internal {}
  function B_constructor(uint b) internal {}
  function C_constructor(uint c) internal {}
// Lean specification: ensures x.length == \old(x.length) + 1 && x[\old(x.length)] == y && \result == 0;
  function f(uint y) internal returns (uint) { x.push(y); return 0; }
// Lean specification: skip;
  function query() public view returns (uint[] memory) { return x; }
  modifier m1(uint p) { _; }
  modifier m2(uint p) { _; }
  modifier m3(uint p) { _; }
  modifier bases() { C_constructor(f(4)); B_constructor(f(2)); A_constructor(f(6)); _; }
// Lean specification: ensures x.length == 7 && x[0] == 4 && x[1] == 2 && x[2] == 6 && x[3] == 1 && x[4] == 3 && x[5] == 5 && x[6] == 7;
  constructor() bases m2(f(1)) m1(f(3)) m3(f(5)) { f(7); }
}
