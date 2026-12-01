// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/Simple.lean
pragma solidity 0.8.34;

// Local Contract definition Simple at source line 18
contract Simple {

// Lean specification: invariant x == y;
  uint x;
  uint y;
  constructor() {
    y = 0;
    x = y;
  }
  function add(uint amount) public {
    x += amount;
    y += amount;
  }
  function add_incorrect(uint amount) public {
    x += amount;
    y -= amount;
  }
  function add_incorrect_2(uint amount) public {
    x += amount;
    add(amount);
    y += amount;
  }
}
