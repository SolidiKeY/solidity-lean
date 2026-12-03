// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/GovernorCounting.lean
pragma solidity 0.8.34;

// Local Contract definition GovernorCounting at source line 23
contract GovernorCounting {

  uint256 public quorumVotes;
  mapping(address => uint256) public votingPower;
  mapping(uint256 => uint256) public againstVotes;
  mapping(uint256 => uint256) public forVotes;
  mapping(uint256 => uint256) public abstainVotes;
  mapping(uint256 => mapping(address => bool)) private voted;
// Lean specification: ensures \result == voted[proposalId][account];
  function hasVoted(uint256 proposalId, address account) public view returns (bool) {
    return voted[proposalId][account];
  }
// Lean specification: ensures \result -> quorumVotes <= forVotes[proposalId] + abstainVotes[proposalId];
// Lean specification: ensures !\result -> quorumVotes > forVotes[proposalId] + abstainVotes[proposalId];
  function quorumReached(uint256 proposalId) public view returns (bool) {
    return quorumVotes <= forVotes[proposalId] + abstainVotes[proposalId];
  }
// Lean specification: ensures \result -> forVotes[proposalId] > againstVotes[proposalId];
// Lean specification: ensures !\result -> forVotes[proposalId] <= againstVotes[proposalId];
  function voteSucceeded(uint256 proposalId) public view returns (bool) {
    return forVotes[proposalId] > againstVotes[proposalId];
  }
// Lean specification: ensures !\old(voted[proposalId][msg.sender]) && voted[proposalId][msg.sender] && support <= 2;
// Lean specification: ensures support == 0 -> againstVotes[proposalId] == \old(againstVotes[proposalId]) + votingPower[msg.sender] && forVotes[proposalId] == \old(forVotes[proposalId]) && abstainVotes[proposalId] == \old(abstainVotes[proposalId]);
// Lean specification: ensures support == 1 -> forVotes[proposalId] == \old(forVotes[proposalId]) + votingPower[msg.sender] && againstVotes[proposalId] == \old(againstVotes[proposalId]) && abstainVotes[proposalId] == \old(abstainVotes[proposalId]);
// Lean specification: ensures support == 2 -> abstainVotes[proposalId] == \old(abstainVotes[proposalId]) + votingPower[msg.sender] && againstVotes[proposalId] == \old(againstVotes[proposalId]) && forVotes[proposalId] == \old(forVotes[proposalId]);
  function castVote(uint256 proposalId, uint8 support) public {
    uint256 weight = votingPower[msg.sender];
    require(!voted[proposalId][msg.sender]);
    voted[proposalId][msg.sender] = true;
    if (support == 0) { againstVotes[proposalId] += weight; }
    else if (support == 1) { forVotes[proposalId] += weight; }
    else if (support == 2) { abstainVotes[proposalId] += weight; }
    else { revert(); }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfQuorumReached(uint256 proposalId) public view returns (bool) { return quorumReached(proposalId); }
}
