// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/ConstructorOrder.lean
pragma solidity 0.8.34;

// Local Contract definition X at source line 37
contract X {

  uint[] x;
  function A_constructor(uint a) internal {}
  function B_constructor(uint b) internal {}
  function C_constructor(uint c) internal {}
  function D_constructor(uint d) internal {}
// Lean specification: ensures x.length == \old(x.length) + 1 && x[\old(x.length)] == _x && \result == 0;
  function f(uint _x) internal returns (uint) { x.push(_x); }
// Lean specification: skip;
  function g() public view returns (uint[] memory) { return x; }
// Lean specification: ensures x.length == 4 && x[0] == 1 && x[1] == 3 && x[2] == 2 && x[3] == 4;
  constructor() { A_constructor(f(1)); B_constructor(f(3)); C_constructor(f(2)); D_constructor(f(4)); }
}
