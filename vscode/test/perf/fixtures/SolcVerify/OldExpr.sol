// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/OldExpr.lean
pragma solidity 0.8.34;

// Local Contract definition OldExpr at source line 19
contract OldExpr {

  address owner;
  int256 counter;
  uint40 counter2;
  constructor() {
    owner = msg.sender;
  }
// Lean specification: ensures msg.sender == \old(owner) || owner == \old(owner);
  function changeOwnerCorrect(address newOwner) public {
    require(msg.sender == owner);
    owner = newOwner;
  }
// Lean specification: ensures msg.sender == \old(owner) || owner == \old(owner);
  function changeOwnerIncorrect(address newOwner) public {
    owner = newOwner;
  }
// Lean specification: ensures counter == \old(counter) + 1;
// Lean specification: ensures counter2 == \old(counter2) + 1;
  function increment() public {
    counter++;
    counter2++;
  }
  // Preparatory editor call to the existing implementation; not an original-source claim.
  function editorPerfCall() public {
    increment();
  }
}
