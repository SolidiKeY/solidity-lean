// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/Multisig.lean
pragma solidity 0.8.34;

// Local Contract definition Multisig at source line 21
contract Multisig {

  address public firstOwner;
  address public secondOwner;
  uint256 public threshold;
  uint256 public transactionCount;
  mapping(uint256 => address) public recipient;
  mapping(uint256 => uint256) public amount;
  mapping(uint256 => uint256) public confirmations;
  mapping(uint256 => mapping(address => bool)) public confirmed;
  mapping(uint256 => bool) public executed;
// Lean specification: requires first != second && first != 0 && second != 0 && required > 0 && required <= 2;
// Lean specification: ensures firstOwner == first && secondOwner == second && threshold == required;
  constructor(address first, address second, uint256 required) {
    require(first != second && first != address(0) && second != address(0));
    require(required > 0 && required <= 2);
    firstOwner = first; secondOwner = second; threshold = required;
    transactionCount = 0;
  }
// Lean specification: ensures transactionCount == \old(transactionCount) + 1;
// Lean specification: ensures recipient[\old(transactionCount)] == to && amount[\old(transactionCount)] == value;
// Lean specification: ensures confirmations[\old(transactionCount)] == 0 && !executed[\old(transactionCount)];
// Lean specification: ensures !confirmed[\old(transactionCount)][firstOwner] && !confirmed[\old(transactionCount)][secondOwner];
  function submit(address to, uint256 value) public {
    require(msg.sender == firstOwner || msg.sender == secondOwner);
    recipient[transactionCount] = to; amount[transactionCount] = value;
    confirmations[transactionCount] = 0; executed[transactionCount] = false;
    confirmed[transactionCount][firstOwner] = false; confirmed[transactionCount][secondOwner] = false;
    transactionCount += 1;
  }
// Lean specification: ensures !\old(confirmed[id][msg.sender]) && confirmed[id][msg.sender];
// Lean specification: ensures confirmations[id] == \old(confirmations[id]) + 1 && !executed[id];
// Lean specification: ensures msg.sender == firstOwner || msg.sender == secondOwner;
  function confirm(uint256 id) public {
    require(msg.sender == firstOwner || msg.sender == secondOwner);
    require(id < transactionCount);
    require(!executed[id]);
    require(!confirmed[id][msg.sender]);
    confirmed[id][msg.sender] = true;
    confirmations[id] += 1;
  }
// Lean specification: ensures \old(confirmed[id][msg.sender]) && !confirmed[id][msg.sender];
// Lean specification: ensures confirmations[id] == \old(confirmations[id]) - 1 && !executed[id];
  function revoke(uint256 id) public {
    require(msg.sender == firstOwner || msg.sender == secondOwner);
    require(id < transactionCount);
    require(!executed[id]);
    require(confirmed[id][msg.sender]);
    confirmed[id][msg.sender] = false;
    confirmations[id] -= 1;
  }
// Lean specification: ensures !\old(executed[id]) && executed[id] && confirmations[id] >= threshold;
  function execute(uint256 id) public {
    require(msg.sender == firstOwner || msg.sender == secondOwner);
    require(id < transactionCount);
    require(!executed[id]);
    require(confirmations[id] >= threshold);
    executed[id] = true;
    (bool success, ) = recipient[id].call{value: amount[id]}("");
    require(success);
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfConfirm(uint256 id) public { confirm(id); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract MultisigEditorLiterals is Multisig {
  constructor(address first, address second, uint256 required)
    Multisig(first, second, required) {}
  function confirmFirstTransactionForEditor() external { confirm(0); }
}
