// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Swc/WalletOk.lean
pragma solidity 0.8.34;

// Local Contract definition Wallet at source line 30
contract Wallet {

  address creator;
  mapping(address => uint256) balances;
// Lean specification: ensures creator == msg.sender;
  constructor() { creator = msg.sender; }
// Lean specification: ensures balances[msg.sender] == \old(balances[msg.sender]) + msg.value;
  function deposit() public payable {
    require(balances[msg.sender] + msg.value > balances[msg.sender]);
    balances[msg.sender] += msg.value;
  }
// Lean specification: ensures balances[msg.sender] == \old(balances[msg.sender]) - amount;
  function withdraw(uint256 amount) public {
    require(amount <= balances[msg.sender]);
    payable(msg.sender).transfer(amount);
    balances[msg.sender] -= amount;
  }
// Lean specification: ensures balances[msg.sender] == 0;
  function refund() public {
    payable(msg.sender).transfer(balances[msg.sender]);
    balances[msg.sender] = 0;
  }
// Lean specification: ensures msg.sender == creator;
  function migrateTo(address to) public {
    require(creator == msg.sender);
    payable(to).transfer(address(this).balance);
  }
}

// Preparatory editor caller only; original contract and specifications remain above.
contract WalletEditorCalls is Wallet {
  function withdrawForEditor(uint256 amount) external {
    withdraw(amount);
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract WalletEditorLiterals is Wallet {
  function withdrawOneForEditor() external { withdraw(1); }
}
