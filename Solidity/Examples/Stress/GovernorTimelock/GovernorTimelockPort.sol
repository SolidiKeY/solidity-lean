// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// Vote weights at a past timepoint (ERC-5805).
interface IVotes {
    function getPastVotes(address account, uint256 timepoint) external view returns (uint256);
}

/// A token governor with a built-in timelock: propose, vote, queue, execute.
contract GovernorTimelock {
    enum ProposalState { Pending, Active, Canceled, Defeated, Succeeded, Queued, Executed }
    enum VoteType { Against, For, Abstain }

    struct Proposal {
        address proposer;
        address target;
        uint256 value;
        bytes32 dataHash;
        uint256 voteStart;
        uint256 voteEnd;
        uint256 eta;
        uint256 againstVotes;
        uint256 forVotes;
        uint256 abstainVotes;
        bool canceled;
        bool executed;
    }

    event ProposalCreated(uint256 indexed id, address indexed proposer, address target, uint256 value, bytes data, string description);
    event VoteCast(address indexed voter, uint256 indexed id, VoteType support, uint256 weight);
    event ProposalQueued(uint256 indexed id, uint256 eta);
    event ProposalExecuted(uint256 indexed id);
    event ProposalCanceled(uint256 indexed id);
    event GuardianChanged(address indexed previous, address indexed current);
    event VotingSettingsChanged(uint256 votingDelay, uint256 votingPeriod, uint256 quorumVotes);
    event TimelockDelayChanged(uint256 previous, uint256 current);

    error UnknownProposal(uint256 id);
    error UnexpectedState(uint256 id, ProposalState current);
    error InsufficientVotes(address proposer, uint256 votes, uint256 threshold);
    error AlreadyVoted(address voter, uint256 id);
    error TimelockNotElapsed(uint256 id, uint256 eta);
    error PayloadMismatch(uint256 id);
    error ExecutionFailed(uint256 id);
    error Unauthorized(address caller);
    error InvalidSetting();
    error ReentrantCall();

    uint256 public constant MIN_DELAY = 1 days;
    uint256 public constant MAX_DELAY = 30 days;

    IVotes public immutable token;
    address public guardian;
    uint256 public votingDelay;
    uint256 public votingPeriod;
    uint256 public proposalThreshold;
    uint256 public quorumVotes;
    uint256 public timelockDelay;
    uint256 public proposalCount;
    mapping(uint256 => Proposal) public proposals;
    mapping(uint256 => mapping(address => bool)) public hasVoted;
    bool private locked;

    modifier onlyGovernance() {
        if (msg.sender != address(this)) revert Unauthorized(msg.sender);
        _;
    }

    modifier nonReentrant() {
        if (locked) revert ReentrantCall();
        locked = true;
        _;
        locked = false;
    }

    /// @custom:key ensures votingPeriod_ != 0 && quorumVotes_ != 0 && 86400 <= timelockDelay_ && timelockDelay_ <= 2592000
    /// @custom:key ensures token == token_ && guardian == guardian_ && votingDelay == votingDelay_ && votingPeriod == votingPeriod_
    /// @custom:key ensures proposalThreshold == proposalThreshold_ && quorumVotes == quorumVotes_ && timelockDelay == timelockDelay_ && proposalCount == 0
    /// @custom:key ensures \forall uint256 i; proposals[i].voteStart == 0 && proposals[i].eta == 0 && !proposals[i].executed && !proposals[i].canceled
    constructor(IVotes token_, address guardian_, uint256 votingDelay_, uint256 votingPeriod_,
        uint256 proposalThreshold_, uint256 quorumVotes_, uint256 timelockDelay_) {
        if (votingPeriod_ == 0 || quorumVotes_ == 0) revert InvalidSetting();
        if (timelockDelay_ < MIN_DELAY || timelockDelay_ > MAX_DELAY) revert InvalidSetting();
        token = token_;
        guardian = guardian_;
        votingDelay = votingDelay_;
        votingPeriod = votingPeriod_;
        proposalThreshold = proposalThreshold_;
        quorumVotes = quorumVotes_;
        timelockDelay = timelockDelay_;
    }

    receive() external payable {}

    /// @custom:key ensures proposals[id].voteStart != 0
    /// @custom:key ensures proposals[id].executed -> \result == ProposalState.Executed
    /// @custom:key ensures !proposals[id].executed && proposals[id].canceled -> \result == ProposalState.Canceled
    /// @custom:key ensures !proposals[id].executed && !proposals[id].canceled && block.timestamp <= proposals[id].voteStart -> \result == ProposalState.Pending
    /// @custom:key ensures !proposals[id].executed && !proposals[id].canceled && proposals[id].voteStart < block.timestamp && block.timestamp <= proposals[id].voteEnd -> \result == ProposalState.Active
    /// @custom:key ensures \result == ProposalState.Defeated -> proposals[id].voteEnd < block.timestamp && (proposals[id].forVotes <= proposals[id].againstVotes || proposals[id].forVotes + proposals[id].abstainVotes < quorumVotes)
    /// @custom:key ensures \result == ProposalState.Succeeded || \result == ProposalState.Queued -> !proposals[id].executed && !proposals[id].canceled && proposals[id].voteStart < block.timestamp && proposals[id].voteEnd < block.timestamp && proposals[id].againstVotes < proposals[id].forVotes && quorumVotes <= proposals[id].forVotes + proposals[id].abstainVotes
    /// @custom:key ensures \result == ProposalState.Succeeded -> proposals[id].eta == 0
    /// @custom:key ensures \result == ProposalState.Queued -> proposals[id].eta != 0
    function state(uint256 id) public view returns (ProposalState) {
        Proposal storage p = proposals[id];
        if (p.voteStart == 0) revert UnknownProposal(id);
        if (p.executed) return ProposalState.Executed;
        if (p.canceled) return ProposalState.Canceled;
        if (block.timestamp <= p.voteStart) return ProposalState.Pending;
        if (block.timestamp <= p.voteEnd) return ProposalState.Active;
        if (p.forVotes <= p.againstVotes || p.forVotes + p.abstainVotes < quorumVotes) return ProposalState.Defeated;
        if (p.eta == 0) return ProposalState.Succeeded;
        return ProposalState.Queued;
    }

    function _pastVotes(address account, uint256 timepoint) internal view returns (uint256 votes) {
        try token.getPastVotes(account, timepoint) returns (uint256 found) { votes = found; } catch { revert(); }
    }

    /// @custom:key ensures id == proposalCount && proposals[id].proposer == msg.sender && proposals[id].target == target && proposals[id].value == value
    /// @custom:key ensures proposals[id].voteStart == block.timestamp + votingDelay && proposals[id].voteEnd == proposals[id].voteStart + votingPeriod
    /// @custom:key ensures \forall uint256 i; i != id -> proposals[i].voteStart == \old(proposals[i].voteStart) && proposals[i].executed == \old(proposals[i].executed)
    function propose(address target, uint256 value, bytes calldata data, string calldata description)
        external returns (uint256 id) {
        uint256 votes = _pastVotes(msg.sender, block.timestamp - 1);
        if (votes < proposalThreshold) revert InsufficientVotes(msg.sender, votes, proposalThreshold);
        unchecked { ++proposalCount; }
        id = proposalCount;
        bytes32 dataHash = keccak256(data);
        Proposal storage p = proposals[id];
        p.proposer = msg.sender;
        p.target = target;
        p.value = value;
        p.dataHash = dataHash;
        p.voteStart = block.timestamp + votingDelay;
        p.voteEnd = p.voteStart + votingPeriod;
        emit ProposalCreated(id, msg.sender, target, value, "", "");
    }

    /// @custom:key ensures !\old(hasVoted[id][msg.sender]) && hasVoted[id][msg.sender]
    /// @custom:key ensures !proposals[id].executed && !proposals[id].canceled && proposals[id].voteStart < block.timestamp && block.timestamp <= proposals[id].voteEnd
    /// @custom:key ensures support == VoteType.Against -> proposals[id].againstVotes == \old(proposals[id].againstVotes) + \result && proposals[id].forVotes == \old(proposals[id].forVotes) && proposals[id].abstainVotes == \old(proposals[id].abstainVotes)
    /// @custom:key ensures support == VoteType.For -> proposals[id].forVotes == \old(proposals[id].forVotes) + \result && proposals[id].againstVotes == \old(proposals[id].againstVotes) && proposals[id].abstainVotes == \old(proposals[id].abstainVotes)
    /// @custom:key ensures support == VoteType.Abstain -> proposals[id].abstainVotes == \old(proposals[id].abstainVotes) + \result && proposals[id].againstVotes == \old(proposals[id].againstVotes) && proposals[id].forVotes == \old(proposals[id].forVotes)
    /// @custom:key assignable hasVoted[id][msg.sender], proposals[id].againstVotes, proposals[id].forVotes, proposals[id].abstainVotes
    function castVote(uint256 id, VoteType support) external returns (uint256 weight) {
        ProposalState current = state(id);
        if (current != ProposalState.Active) revert UnexpectedState(id, current);
        if (hasVoted[id][msg.sender]) revert AlreadyVoted(msg.sender, id);
        Proposal storage p = proposals[id];
        weight = _pastVotes(msg.sender, p.voteStart);
        hasVoted[id][msg.sender] = true;
        if (support == VoteType.Against) p.againstVotes += weight;
        else if (support == VoteType.For) p.forVotes += weight;
        else p.abstainVotes += weight;
        emit VoteCast(msg.sender, id, support, weight);
    }

    /// @custom:key ensures \old(proposals[id].voteStart) != 0 && !\old(proposals[id].executed) && !\old(proposals[id].canceled) && \old(proposals[id].eta) == 0
    /// @custom:key ensures proposals[id].voteEnd < block.timestamp && proposals[id].againstVotes < proposals[id].forVotes && quorumVotes <= proposals[id].forVotes + proposals[id].abstainVotes
    /// @custom:key ensures proposals[id].eta == block.timestamp + timelockDelay
    /// @custom:key assignable proposals[id].eta
    function queue(uint256 id) external {
        ProposalState current = state(id);
        if (current != ProposalState.Succeeded) revert UnexpectedState(id, current);
        uint256 eta = block.timestamp + timelockDelay;
        proposals[id].eta = eta;
        emit ProposalQueued(id, eta);
    }

    /// @custom:key ensures !\old(proposals[id].executed) && proposals[id].executed && !\old(proposals[id].canceled)
    /// @custom:key ensures proposals[id].eta != 0 && proposals[id].eta <= block.timestamp && proposals[id].voteEnd < block.timestamp
    /// @custom:key ensures proposals[id].againstVotes < proposals[id].forVotes && quorumVotes <= proposals[id].forVotes + proposals[id].abstainVotes
    /// @custom:key ensures !\old(locked) && !locked
    /// @custom:key assignable proposals[id].executed, locked
    function execute(uint256 id, bytes calldata data) external payable nonReentrant {
        ProposalState current = state(id);
        if (current != ProposalState.Queued) revert UnexpectedState(id, current);
        Proposal storage p = proposals[id];
        if (block.timestamp < p.eta) revert TimelockNotElapsed(id, p.eta);
        if (keccak256(data) != p.dataHash) revert PayloadMismatch(id);
        p.executed = true;
        (bool success, ) = p.target.call{value: p.value}("");
        if (!success) revert ExecutionFailed(id);
        emit ProposalExecuted(id);
    }

    /// @custom:key ensures \old(proposals[id].voteStart) != 0 && !\old(proposals[id].executed) && !\old(proposals[id].canceled) && proposals[id].canceled
    /// @custom:key ensures msg.sender == guardian || msg.sender == proposals[id].proposer
    /// @custom:key assignable proposals[id].canceled
    function cancel(uint256 id) external {
        ProposalState current = state(id);
        if (current == ProposalState.Executed || current == ProposalState.Canceled) revert UnexpectedState(id, current);
        Proposal storage p = proposals[id];
        if (msg.sender != guardian && msg.sender != p.proposer) revert Unauthorized(msg.sender);
        p.canceled = true;
        emit ProposalCanceled(id);
    }

    /// @custom:key ensures msg.sender == address(this) && guardian == guardian_
    /// @custom:key assignable guardian
    function setGuardian(address guardian_) external onlyGovernance {
        emit GuardianChanged(guardian, guardian_);
        guardian = guardian_;
    }

    /// @custom:key ensures msg.sender == address(this) && votingPeriod_ != 0 && quorumVotes_ != 0
    /// @custom:key ensures votingDelay == votingDelay_ && votingPeriod == votingPeriod_ && quorumVotes == quorumVotes_
    /// @custom:key assignable votingDelay, votingPeriod, quorumVotes
    function setVotingSettings(uint256 votingDelay_, uint256 votingPeriod_, uint256 quorumVotes_) external onlyGovernance {
        if (votingPeriod_ == 0 || quorumVotes_ == 0) revert InvalidSetting();
        votingDelay = votingDelay_;
        votingPeriod = votingPeriod_;
        quorumVotes = quorumVotes_;
        emit VotingSettingsChanged(votingDelay_, votingPeriod_, quorumVotes_);
    }

    /// @custom:key ensures msg.sender == address(this) && 86400 <= timelockDelay_ && timelockDelay_ <= 2592000 && timelockDelay == timelockDelay_
    /// @custom:key assignable timelockDelay
    function setTimelockDelay(uint256 timelockDelay_) external onlyGovernance {
        if (timelockDelay_ < MIN_DELAY || timelockDelay_ > MAX_DELAY) revert InvalidSetting();
        emit TimelockDelayChanged(timelockDelay, timelockDelay_);
        timelockDelay = timelockDelay_;
    }
}
