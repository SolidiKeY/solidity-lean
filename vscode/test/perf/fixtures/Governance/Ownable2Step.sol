// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/Ownable2Step.lean
pragma solidity 0.8.34;

// Local Contract definition Ownable2Step at source line 22
contract Ownable2Step {

  address private currentOwner;
  address private pending;
  modifier onlyOwner() {
    require(currentOwner == msg.sender);
    _;
  }
// Lean specification: ensures currentOwner == newOwner && pending == 0;
  function _transferOwnership(address newOwner) internal {
    delete pending;
    currentOwner = newOwner;
  }
// Lean specification: ensures currentOwner == msg.sender && pending == 0;
  constructor() { _transferOwnership(msg.sender); }
// Lean specification: ensures \result == currentOwner;
  function owner() public view returns (address) { return currentOwner; }
// Lean specification: ensures \result == pending;
  function pendingOwner() public view returns (address) { return pending; }
// Lean specification: ensures msg.sender == currentOwner && currentOwner == \old(currentOwner) && pending == newOwner;
  function transferOwnership(address newOwner) public onlyOwner {
    pending = newOwner;
  }
// Lean specification: ensures msg.sender == \old(pending) && currentOwner == msg.sender && pending == 0;
  function acceptOwnership() public {
    address sender = msg.sender;
    require(pending == sender);
    _transferOwnership(sender);
  }
// Lean specification: ensures msg.sender == \old(currentOwner) && currentOwner == 0 && pending == 0;
  function renounceOwnership() public onlyOwner {
    _transferOwnership(address(0));
  }
}
