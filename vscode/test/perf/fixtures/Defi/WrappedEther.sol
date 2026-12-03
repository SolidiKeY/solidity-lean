// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/WrappedEther.lean
pragma solidity 0.8.34;

// Local Contract definition WrappedEther at source line 28
contract WrappedEther {

  uint public totalSupply;
  mapping(address => uint) public balanceOf;
// Lean specification: ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) + msg.value;
// Lean specification: ensures totalSupply == \old(totalSupply) + msg.value;
  function deposit() public payable {
    totalSupply += msg.value;
    unchecked { balanceOf[msg.sender] += msg.value; }
  }
// Lean specification: ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount;
// Lean specification: ensures totalSupply == \old(totalSupply) - amount;
// Lean specification: ensures msg.sender != this -> net(msg.sender) == \old(net(msg.sender)) - amount;
// Lean specification: ensures msg.sender == this -> net(msg.sender) == \old(net(msg.sender));
  function withdraw(uint amount) public {
    balanceOf[msg.sender] -= amount;
    unchecked { totalSupply -= amount; }
    payable(msg.sender).transfer(amount);
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callDeposit() external payable {
    deposit();
  }
}
