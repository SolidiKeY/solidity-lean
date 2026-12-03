// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/Escrow.lean
pragma solidity 0.8.34;

// Local Contract definition Escrow at source line 27
contract Escrow {

  address owner;
  mapping(address => uint) deposits;
// Lean specification: ensures owner == msg.sender;
  constructor() {
    owner = msg.sender;
  }
// Lean specification: ensures \result == deposits[payee];
  function depositsOf(address payee) public view returns (uint) {
    return deposits[payee];
  }
// Lean specification: ensures deposits[payee] == \old(deposits[payee]) + msg.value;
// Lean specification: ensures owner == \old(owner);
  function deposit(address payee) public payable {
    require(msg.sender == owner);
    deposits[payee] += msg.value;
  }
// Lean specification: ensures deposits[payee] == 0;
// Lean specification: ensures owner == \old(owner);
// Lean specification: ensures payee != this -> net(payee) == \old(net(payee)) - \old(deposits[payee]);
// Lean specification: ensures payee == this -> net(payee) == \old(net(payee));
  function withdraw(address payee) public {
    require(msg.sender == owner);
    uint payment = deposits[payee];
    deposits[payee] = 0;
    payable(payee).transfer(payment);
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callDepositsOf(address payee) external view returns (uint) {
    return depositsOf(payee);
  }
}
