// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/RefundEscrow.lean
pragma solidity 0.8.34;

// Local Contract definition RefundEscrow at source line 22
contract RefundEscrow {

  address owner;
  address beneficiary;
  uint state;
  mapping(address => uint) deposits;
// Lean specification: ensures owner == msg.sender && beneficiary == recipient && state == 0;
  constructor(address recipient) {
    require(recipient != address(0));
    owner = msg.sender;
    beneficiary = recipient;
    state = 0;
  }
// Lean specification: ensures state == 0 && deposits[payee] == \old(deposits[payee]) + msg.value;
  function deposit(address payee) public payable {
    require(msg.sender == owner);
    require(state == 0);
    deposits[payee] += msg.value;
  }
// Lean specification: ensures state == 2;
  function close() public {
    require(msg.sender == owner);
    require(state == 0);
    state = 2;
  }
// Lean specification: ensures state == 1;
  function enableRefunds() public {
    require(msg.sender == owner);
    require(state == 0);
    state = 1;
  }
// Lean specification: ensures state == 2;
// Lean specification: ensures beneficiary != this -> address(this).balance == 0;
  function beneficiaryWithdraw() public {
    require(state == 2);
    payable(beneficiary).transfer(address(this).balance);
  }
// Lean specification: ensures state == 1 && deposits[payee] == 0;
// Lean specification: ensures payee != this -> net(payee) == \old(net(payee)) - \old(deposits[payee]);
// Lean specification: ensures payee == this -> net(payee) == \old(net(payee));
  function withdraw(address payee) public {
    require(msg.sender == owner);
    require(state == 1);
    uint payment = deposits[payee];
    deposits[payee] = 0;
    payable(payee).transfer(payment);
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callDeposit(address payee) external payable {
    deposit(payee);
  }
}
