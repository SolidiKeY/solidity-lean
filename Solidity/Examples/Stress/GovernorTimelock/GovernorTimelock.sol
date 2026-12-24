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

    /// The lifecycle, derived from the clock, the tallies and the flags.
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

    function propose(address target, uint256 value, bytes calldata data, string calldata description)
        external returns (uint256 id) {
        uint256 votes = token.getPastVotes(msg.sender, block.timestamp - 1);
        if (votes < proposalThreshold) revert InsufficientVotes(msg.sender, votes, proposalThreshold);
        unchecked { id = ++proposalCount; }
        Proposal storage p = proposals[id];
        p.proposer = msg.sender;
        p.target = target;
        p.value = value;
        p.dataHash = keccak256(data);
        p.voteStart = block.timestamp + votingDelay;
        p.voteEnd = p.voteStart + votingPeriod;
        emit ProposalCreated(id, msg.sender, target, value, data, description);
    }

    function castVote(uint256 id, VoteType support) external returns (uint256 weight) {
        ProposalState current = state(id);
        if (current != ProposalState.Active) revert UnexpectedState(id, current);
        if (hasVoted[id][msg.sender]) revert AlreadyVoted(msg.sender, id);
        Proposal storage p = proposals[id];
        weight = token.getPastVotes(msg.sender, p.voteStart);
        hasVoted[id][msg.sender] = true;
        if (support == VoteType.Against) p.againstVotes += weight;
        else if (support == VoteType.For) p.forVotes += weight;
        else p.abstainVotes += weight;
        emit VoteCast(msg.sender, id, support, weight);
    }

    function queue(uint256 id) external {
        ProposalState current = state(id);
        if (current != ProposalState.Succeeded) revert UnexpectedState(id, current);
        uint256 eta = block.timestamp + timelockDelay;
        proposals[id].eta = eta;
        emit ProposalQueued(id, eta);
    }

    function execute(uint256 id, bytes calldata data) external payable nonReentrant {
        ProposalState current = state(id);
        if (current != ProposalState.Queued) revert UnexpectedState(id, current);
        Proposal storage p = proposals[id];
        if (block.timestamp < p.eta) revert TimelockNotElapsed(id, p.eta);
        if (keccak256(data) != p.dataHash) revert PayloadMismatch(id);
        p.executed = true;
        (bool success, ) = p.target.call{value: p.value}(data);
        if (!success) revert ExecutionFailed(id);
        emit ProposalExecuted(id);
    }

    function cancel(uint256 id) external {
        ProposalState current = state(id);
        if (current == ProposalState.Executed || current == ProposalState.Canceled) revert UnexpectedState(id, current);
        Proposal storage p = proposals[id];
        if (msg.sender != guardian && msg.sender != p.proposer) revert Unauthorized(msg.sender);
        p.canceled = true;
        emit ProposalCanceled(id);
    }

    function setGuardian(address guardian_) external onlyGovernance {
        emit GuardianChanged(guardian, guardian_);
        guardian = guardian_;
    }

    function setVotingSettings(uint256 votingDelay_, uint256 votingPeriod_, uint256 quorumVotes_) external onlyGovernance {
        if (votingPeriod_ == 0 || quorumVotes_ == 0) revert InvalidSetting();
        votingDelay = votingDelay_;
        votingPeriod = votingPeriod_;
        quorumVotes = quorumVotes_;
        emit VotingSettingsChanged(votingDelay_, votingPeriod_, quorumVotes_);
    }

    function setTimelockDelay(uint256 timelockDelay_) external onlyGovernance {
        if (timelockDelay_ < MIN_DELAY || timelockDelay_ > MAX_DELAY) revert InvalidSetting();
        emit TimelockDelayChanged(timelockDelay, timelockDelay_);
        timelockDelay = timelockDelay_;
    }
}
