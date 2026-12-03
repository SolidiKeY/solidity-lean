// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/Ownable.lean
pragma solidity 0.8.34;

// Local Contract definition Ownable at source line 20
contract Ownable {

  address private currentOwner;
// Lean specification: ensures currentOwner == msg.sender;
  constructor() { currentOwner = msg.sender; }
// Lean specification: ensures \result == currentOwner;
  function owner() public view returns (address) { return currentOwner; }
// Lean specification: ensures msg.sender == \old(currentOwner) && currentOwner == 0;
  function renounceOwnership() public {
    require(msg.sender == currentOwner);
    currentOwner = address(0);
  }
// Lean specification: ensures msg.sender == \old(currentOwner) && currentOwner == newOwner && newOwner != 0;
  function transferOwnership(address newOwner) public {
    require(msg.sender == currentOwner);
    require(newOwner != address(0));
    currentOwner = newOwner;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfOwner() public view returns (address) { return owner(); }
}
