// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/Voting.lean
pragma solidity 0.8.34;

// Local Contract definition Voting at source line 20
contract Voting {

  address public chairperson;
  uint256 public proposalCount;
  mapping(address => uint256) public weight;
  mapping(address => bool) public voted;
  mapping(address => uint256) public choice;
  mapping(uint256 => uint256) public tally;
// Lean specification: ensures chairperson == msg.sender && proposalCount == count && weight[msg.sender] == 1;
  constructor(uint256 count) {
    chairperson = msg.sender;
    proposalCount = count;
    weight[msg.sender] = 1;
  }
// Lean specification: ensures msg.sender == chairperson && weight[voter] == 1 && !voted[voter];
  function giveRightToVote(address voter) public {
    require(msg.sender == chairperson);
    require(!voted[voter]);
    require(weight[voter] == 0);
    weight[voter] = 1;
  }
// Lean specification: ensures !\old(voted[msg.sender]) && voted[msg.sender] && choice[msg.sender] == proposal;
// Lean specification: ensures tally[proposal] == \old(tally[proposal]) + weight[msg.sender];
// Lean specification: ensures \forall uint256 p; p != proposal -> tally[p] == \old(tally[p]);
  function vote(uint256 proposal) public {
    require(weight[msg.sender] != 0);
    require(!voted[msg.sender]);
    require(proposal < proposalCount);
    voted[msg.sender] = true;
    choice[msg.sender] = proposal;
    tally[proposal] += weight[msg.sender];
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfVote(uint256 proposal) public { vote(proposal); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract VotingEditorLiterals is Voting {
  constructor(uint256 count) Voting(count) {}
  function voteForFirstProposalForEditor() external { vote(0); }
}
