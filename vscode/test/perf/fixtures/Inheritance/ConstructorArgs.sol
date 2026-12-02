// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/ConstructorArgs.lean
pragma solidity 0.8.34;

// Local Contract definition Derived at source line 33
contract Derived {

  uint256 m_a;
// Lean specification: ensures m_a == a;
  function BaseBase_constructor(uint256 a) internal { m_a = a; }
// Lean specification: ensures m_a == \old(m_a) * \old(m_a);
  function Base_constructor() internal { m_a *= m_a; }
// Lean specification: ensures m_a == 49;
  constructor() { BaseBase_constructor(7); Base_constructor(); }
// Lean specification: ensures \result == m_a;
  function getA() public returns (uint256 r) { return m_a; }
}
