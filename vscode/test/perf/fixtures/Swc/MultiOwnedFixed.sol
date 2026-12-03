// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Swc/MultiOwnedFixed.lean
pragma solidity 0.8.34;

// Local Contract definition MultiOwnable at source line 25
contract MultiOwnable {

  address public root;
  mapping(address => address) public owners;
// Lean specification: ensures root == msg.sender && owners[msg.sender] == msg.sender;
  constructor() {
    root = msg.sender;
    owners[root] = root;
  }
  modifier onlyOwner() {
    require(owners[msg.sender] != address(0));
    _;
  }
// Lean specification: ensures \old(owners[msg.sender]) != 0 && owners[_owner] == msg.sender && \result;
  function newOwner(address _owner) onlyOwner external returns (bool) {
    require(_owner != address(0));
    owners[_owner] = msg.sender;
    return true;
  }
// Lean specification: ensures \old(owners[msg.sender]) != 0 && owners[_owner] == 0 && \result;
  function deleteOwner(address _owner) onlyOwner external returns (bool) {
    require(owners[_owner] == msg.sender || (owners[_owner] != address(0) && msg.sender == root));
    owners[_owner] = address(0);
    return true;
  }
}

// Preparatory editor caller only; original contract and specifications remain above.
contract MultiOwnableEditorCalls {
  function addOwnerForEditor(MultiOwnable target, address owner) external returns (bool) {
    return target.newOwner(owner);
  }
}
