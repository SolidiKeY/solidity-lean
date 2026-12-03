// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Patterns/Withdrawal.lean
pragma solidity 0.8.34;

// Local Contract definition WithdrawalContract at source line 23
contract WithdrawalContract {

  address public richest;
  uint public mostSent;
  mapping(address => uint) pendingWithdrawals;
  error NotEnoughEther();
// Lean specification: ensures richest == msg.sender && mostSent == msg.value;
  constructor() payable {
    richest = msg.sender;
    mostSent = msg.value;
  }
// Lean specification: ensures richest == msg.sender && mostSent == msg.value && msg.value > \old(mostSent);
// Lean specification: ensures \forall address a; a == \old(richest) -> pendingWithdrawals[a] == \old(pendingWithdrawals[a]) + msg.value;
  function becomeRichest() public payable {
    if (msg.value <= mostSent) { revert NotEnoughEther(); }
    pendingWithdrawals[richest] += msg.value;
    richest = msg.sender;
    mostSent = msg.value;
  }
// Lean specification: ensures pendingWithdrawals[msg.sender] == 0;
// Lean specification: ensures richest == \old(richest) && mostSent == \old(mostSent);
// Lean specification: ensures msg.sender != this -> net(msg.sender) == \old(net(msg.sender)) - \old(pendingWithdrawals[msg.sender]);
  function withdraw() public {
    uint amount = pendingWithdrawals[msg.sender];
    pendingWithdrawals[msg.sender] = 0;
    payable(msg.sender).transfer(amount);
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfBecomeRichest() public payable { becomeRichest(); }
}
