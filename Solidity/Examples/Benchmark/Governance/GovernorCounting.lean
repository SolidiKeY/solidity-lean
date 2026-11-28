import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
/-!
# Governance benchmark: GovernorCounting
Source: OpenZeppelin Contracts v4.9.6, governance/extensions/GovernorCountingSimple.sol:
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/governance/extensions/GovernorCountingSimple.sol>.
The ProposalVote struct becomes four mappings keyed by the proposal ID. The
internal _countVote is entered through castVote, with the caller as the account
and its recorded votingPower as the weight (the Governor's _getVotes); quorum is
one stored number instead of a snapshot lookup. VoteType is the source's uint8
encoding: 0 against, 1 for, 2 abstain; any other value reverts.
Natural @custom:key clauses state one vote per address and proposal, the tally
selected by the vote type with the other two tallies unchanged, and the
quorum (for + abstain) and success (for > against) predicates.
The verdicts below concern this model only. Complete-original executable
modeling remains an obligation; no full-source verification credit is claimed.
Model verdicts: hasVoted, quorumReached, voteSucceeded, castVote: proved.
-/
namespace Solidity.Examples.Benchmark.Governance.GovernorCounting
def GovernorCounting : Contract := contract!{
  uint256 public quorumVotes;
  mapping(address => uint256) public votingPower;
  mapping(uint256 => uint256) public againstVotes;
  mapping(uint256 => uint256) public forVotes;
  mapping(uint256 => uint256) public abstainVotes;
  mapping(uint256 => mapping(address => bool)) private voted;
  ensures \result == voted[proposalId][account];
  function hasVoted(uint256 proposalId, address account) public view returns (bool) {
    return voted[proposalId][account];
  }
  ensures \result -> quorumVotes <= forVotes[proposalId] + abstainVotes[proposalId];
  ensures !\result -> quorumVotes > forVotes[proposalId] + abstainVotes[proposalId];
  function quorumReached(uint256 proposalId) public view returns (bool) {
    return quorumVotes <= forVotes[proposalId] + abstainVotes[proposalId];
  }
  ensures \result -> forVotes[proposalId] > againstVotes[proposalId];
  ensures !\result -> forVotes[proposalId] <= againstVotes[proposalId];
  function voteSucceeded(uint256 proposalId) public view returns (bool) {
    return forVotes[proposalId] > againstVotes[proposalId];
  }
  ensures !\old(voted[proposalId][msg.sender]) && voted[proposalId][msg.sender] && support <= 2;
  ensures support == 0 -> againstVotes[proposalId] == \old(againstVotes[proposalId]) + votingPower[msg.sender] && forVotes[proposalId] == \old(forVotes[proposalId]) && abstainVotes[proposalId] == \old(abstainVotes[proposalId]);
  ensures support == 1 -> forVotes[proposalId] == \old(forVotes[proposalId]) + votingPower[msg.sender] && againstVotes[proposalId] == \old(againstVotes[proposalId]) && abstainVotes[proposalId] == \old(abstainVotes[proposalId]);
  ensures support == 2 -> abstainVotes[proposalId] == \old(abstainVotes[proposalId]) + votingPower[msg.sender] && againstVotes[proposalId] == \old(againstVotes[proposalId]) && forVotes[proposalId] == \old(forVotes[proposalId]);
  function castVote(uint256 proposalId, uint8 support) public {
    uint256 weight = votingPower[msg.sender];
    require(!voted[proposalId][msg.sender]);
    voted[proposalId][msg.sender] = true;
    if (support == 0) { againstVotes[proposalId] += weight; }
    else if (support == 1) { forVotes[proposalId] += weight; }
    else if (support == 2) { abstainVotes[proposalId] += weight; }
    else { revert(); }
  }
}
local instance : InContract := ⟨GovernorCounting⟩
open scoped Scoped
/-- `@custom:key` obligation for `hasVoted`. -/
theorem spec_hasVoted : ⊢ spec!{ hasVoted } := by
  sol_auto
/-- `@custom:key` obligation for `quorumReached`. -/
theorem spec_quorumReached : ⊢ spec!{ quorumReached } := by
  sol_auto
/-- `@custom:key` obligation for `voteSucceeded`. -/
theorem spec_voteSucceeded : ⊢ spec!{ voteSucceeded } := by
  sol_auto
/-- `@custom:key` obligation for `castVote`. -/
theorem spec_castVote : ⊢ spec!{ castVote } := by
  sol_auto
end Solidity.Examples.Benchmark.Governance.GovernorCounting
