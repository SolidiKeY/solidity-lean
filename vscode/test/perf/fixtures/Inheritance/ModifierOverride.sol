// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/ModifierOverride.lean
pragma solidity 0.8.34;

// Local Contract definition C at source line 51
contract C {

  uint256 data;
  function f2() public { data |= 0x20; }
// Lean specification: ensures data == \old(data);
  function A_f3() public virtual {}
  function f3() public  { data |= 0x300; }
  function f4() public { data |= 0x4000; }
  modifier A_mod1() { f2(); _; }
  modifier mod1() { f4(); _; }
  modifier mod2() { f3(); if (false) { _; } }
  function f1() public mod2 { data |= 0x1; }
// Lean specification: ensures data == 17152;
  constructor() mod1 { f1(); }
// Lean specification: ensures \result == data;
  function getData() public returns (uint256 r) { return data; }
}
