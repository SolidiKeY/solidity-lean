// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/Timelock.lean
pragma solidity 0.8.34;

// Local Contract definition Timelock at source line 21
contract Timelock {

  address public owner;
  uint256 public minDelay;
  mapping(uint256 => address) public recipient;
  mapping(uint256 => uint256) public amount;
  mapping(uint256 => uint256) public readyAt;
  mapping(uint256 => bool) public queued;
  mapping(uint256 => bool) public done;
// Lean specification: ensures owner == msg.sender && minDelay == delay;
  constructor(uint256 delay) { owner = msg.sender; minDelay = delay; }
// Lean specification: ensures msg.sender == owner && queued[id] && readyAt[id] == block.timestamp + delay;
// Lean specification: ensures delay >= minDelay && !\old(queued[id]) && !done[id];
// Lean specification: ensures recipient[id] == to && amount[id] == value;
  function schedule(uint256 id, uint256 delay, address to, uint256 value) public {
    require(msg.sender == owner);
    require(!queued[id] && !done[id]);
    require(delay >= minDelay);
    recipient[id] = to; amount[id] = value;
    readyAt[id] = block.timestamp + delay;
    queued[id] = true;
  }
// Lean specification: ensures msg.sender == owner && !queued[id] && \old(queued[id]);
  function cancel(uint256 id) public {
    require(msg.sender == owner);
    require(queued[id]);
    queued[id] = false;
  }
// Lean specification: ensures \old(queued[id]) && !queued[id] && done[id] && !\old(done[id]) && block.timestamp >= readyAt[id];
// Lean specification: ensures block.timestamp >= \old(readyAt[id]);
  function execute(uint256 id) public {
    require(queued[id] && !done[id]);
    require(block.timestamp >= readyAt[id]);
    (bool success, ) = recipient[id].call{value: amount[id]}("");
    require(success);
    require(queued[id] && !done[id]);
    require(block.timestamp >= readyAt[id]);
    queued[id] = false;
    done[id] = true;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfCancel(uint256 id) public { cancel(id); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract TimelockEditorLiterals is Timelock {
  constructor(uint256 delay) Timelock(delay) {}
  function cancelOperationOneForEditor() external { cancel(1); }
}
