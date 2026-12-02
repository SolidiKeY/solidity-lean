// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Inheritance/ExplicitBase.lean
pragma solidity 0.8.34;

// Local Contract definition Derived at source line 33
contract Derived {

// Lean specification: ensures \result == 1;
  function BaseBase_g() public virtual returns (uint256 r) { return 1; }
// Lean specification: ensures \result == 2;
  function Base_g() public virtual  returns (uint256 r) { return 2; }
// Lean specification: ensures \result == 1;
  function f() public returns (uint256 r) { return BaseBase_g(); }
// Lean specification: ensures \result == 3;
  function g() public  returns (uint256 r) { return 3; }
}
