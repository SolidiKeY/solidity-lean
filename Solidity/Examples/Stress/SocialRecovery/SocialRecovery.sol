// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// @title A wallet whose ownership a quorum of guardians can recover after a delay.
/// @dev One recovery runs at a time and only the owner ends it early, so a guardian's proposal the
/// others reject blocks recovery until the owner acts. The wallet itself is not excluded as owner or guardian.
/// @custom:key invariant owner != address(0) && threshold >= 1 && threshold <= guardianCount
/// @custom:key invariant recovery.proposedOwner == address(0) -> recovery.readyAt == 0 && recovery.approvals == 0
/// @custom:key invariant recovery.readyAt != 0 -> recovery.approvals >= threshold
contract SocialRecovery {
    /// The recovery under way: `readyAt` is 0 until the approvals reach the threshold.
    struct Recovery {
        address proposedOwner;
        uint64 readyAt;
        uint32 approvals;
    }

    uint256 public constant MIN_DELAY = 1 days;

    address public owner;
    uint256 public immutable delay;
    uint256 public threshold;
    uint256 public guardianCount;
    mapping(address => bool) public isGuardian;

    Recovery public recovery;
    /// Approvals are recorded per round; ending a recovery starts a new round.
    uint256 public round;
    mapping(uint256 => mapping(address => bool)) public hasApproved;

    event Executed(address indexed to, uint256 value, bytes data);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event GuardianAdded(address indexed guardian);
    event GuardianRemoved(address indexed guardian);
    event ThresholdChanged(uint256 threshold);
    event RecoveryProposed(uint256 indexed round, address indexed proposedOwner);
    event RecoveryApproved(uint256 indexed round, address indexed guardian);
    event RecoveryScheduled(uint256 indexed round, uint256 readyAt);
    event RecoveryCancelled(uint256 indexed round);
    event Received(address indexed from, uint256 value);

    error NotOwner(address caller);
    error NotGuardian(address caller);
    error InvalidOwner(address candidate);
    error InvalidGuardian(address candidate);
    error InvalidThreshold(uint256 threshold);
    error InvalidDelay(uint256 delay);
    error RecoveryActive();
    error NoRecovery();
    error ProposalMismatch(address expected, address given);
    error AlreadyApproved(address guardian);
    error NotReady(uint256 readyAt);
    error TimeOverflow();
    error ExecutionFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier onlyGuardian() {
        if (!isGuardian[msg.sender]) revert NotGuardian(msg.sender);
        _;
    }

    /// @custom:key ensures owner == msg.sender && threshold == threshold_ && delay == delay_
    /// @custom:key ensures guardianCount == guardians.length
    constructor(address[] memory guardians, uint256 threshold_, uint256 delay_) {
        if (threshold_ == 0 || threshold_ > guardians.length) revert InvalidThreshold(threshold_);
        if (delay_ < MIN_DELAY) revert InvalidDelay(delay_);
        owner = msg.sender;
        threshold = threshold_;
        delay = delay_;
        /// @custom:key invariant i <= guardians.length && guardianCount == i
        for (uint256 i = 0; i < guardians.length; ) {
            _addGuardian(guardians[i]);
            unchecked {
                ++i;
            }
        }
        emit OwnershipTransferred(address(0), msg.sender);
    }

    receive() external payable {
        emit Received(msg.sender, msg.value);
    }

    /// Run a call from the wallet.
    /// @custom:key ensures msg.sender == \old(owner)
    function execute(address to, uint256 value, bytes calldata data)
        external
        onlyOwner
        returns (bytes memory)
    {
        (bool success, bytes memory result) = to.call{value: value}(data);
        if (!success) revert ExecutionFailed();
        emit Executed(to, value, data);
        return result;
    }

    /// Hand the wallet over directly; ends any recovery.
    /// @custom:key ensures msg.sender == \old(owner) && owner == newOwner && !isGuardian[newOwner]
    /// @custom:key ensures recovery.proposedOwner == address(0) && recovery.approvals == 0
    /// @custom:key assignable owner, recovery.proposedOwner, recovery.readyAt, recovery.approvals, round
    function transferOwnership(address newOwner) external onlyOwner {
        _checkCandidate(newOwner);
        _clearRecovery();
        _setOwner(newOwner);
    }

    /// @custom:key ensures msg.sender == owner && !\old(isGuardian[guardian]) && isGuardian[guardian]
    /// @custom:key ensures guardianCount == \old(guardianCount) + 1 && recovery.proposedOwner == address(0)
    /// @custom:key assignable isGuardian[guardian], guardianCount, recovery.proposedOwner, recovery.readyAt, recovery.approvals, round
    function addGuardian(address guardian) external onlyOwner {
        _clearRecovery();
        _addGuardian(guardian);
    }

    /// @custom:key ensures msg.sender == owner && \old(isGuardian[guardian]) && !isGuardian[guardian]
    /// @custom:key ensures guardianCount == \old(guardianCount) - 1 && recovery.proposedOwner == address(0)
    /// @custom:key assignable isGuardian[guardian], guardianCount, recovery.proposedOwner, recovery.readyAt, recovery.approvals, round
    function removeGuardian(address guardian) external onlyOwner {
        if (!isGuardian[guardian]) revert InvalidGuardian(guardian);
        if (guardianCount <= threshold) revert InvalidThreshold(threshold);
        _clearRecovery();
        isGuardian[guardian] = false;
        unchecked {
            --guardianCount;
        }
        emit GuardianRemoved(guardian);
    }

    /// @custom:key ensures msg.sender == owner && threshold == newThreshold && recovery.proposedOwner == address(0)
    /// @custom:key assignable threshold, recovery.proposedOwner, recovery.readyAt, recovery.approvals, round
    function setThreshold(uint256 newThreshold) external onlyOwner {
        if (newThreshold == 0 || newThreshold > guardianCount) revert InvalidThreshold(newThreshold);
        _clearRecovery();
        threshold = newThreshold;
        emit ThresholdChanged(newThreshold);
    }

    /// Start a recovery; the proposer approves it.
    /// @custom:key ensures isGuardian[msg.sender] && \old(recovery.proposedOwner) == address(0) && newOwner != owner
    /// @custom:key ensures recovery.proposedOwner == newOwner && recovery.approvals == 1 && hasApproved[round][msg.sender]
    /// @custom:key ensures threshold == 1 -> recovery.readyAt == block.timestamp + delay
    /// @custom:key ensures threshold != 1 -> recovery.readyAt == 0
    /// @custom:key assignable recovery.proposedOwner, recovery.readyAt, recovery.approvals, hasApproved[round][msg.sender]
    function proposeRecovery(address newOwner) external onlyGuardian {
        if (recovery.proposedOwner != address(0)) revert RecoveryActive();
        _checkCandidate(newOwner);
        recovery.proposedOwner = newOwner;
        emit RecoveryProposed(round, newOwner);
        _approve();
    }

    /// Support the recovery to `newOwner`; the last approval needed starts the delay.
    /// @custom:key ensures isGuardian[msg.sender] && recovery.proposedOwner == newOwner && newOwner != address(0)
    /// @custom:key ensures !\old(hasApproved[round][msg.sender]) && hasApproved[round][msg.sender]
    /// @custom:key ensures recovery.approvals == \old(recovery.approvals) + 1
    /// @custom:key ensures recovery.approvals == threshold -> recovery.readyAt == block.timestamp + delay
    /// @custom:key ensures recovery.approvals != threshold -> recovery.readyAt == \old(recovery.readyAt)
    /// @custom:key assignable recovery.readyAt, recovery.approvals, hasApproved[round][msg.sender]
    function approveRecovery(address newOwner) external onlyGuardian {
        address proposed = recovery.proposedOwner;
        if (proposed == address(0)) revert NoRecovery();
        if (proposed != newOwner) revert ProposalMismatch(proposed, newOwner);
        _approve();
    }

    /// The owner, still in control, stops the recovery.
    /// @custom:key ensures msg.sender == owner && \old(recovery.proposedOwner) != address(0)
    /// @custom:key ensures recovery.proposedOwner == address(0) && recovery.approvals == 0 && recovery.readyAt == 0
    /// @custom:key assignable recovery.proposedOwner, recovery.readyAt, recovery.approvals, round
    function cancelRecovery() external onlyOwner {
        if (recovery.proposedOwner == address(0)) revert NoRecovery();
        emit RecoveryCancelled(round);
        _clearRecovery();
    }

    /// Anyone may complete a recovery whose delay has passed.
    /// @custom:key ensures owner == \old(recovery.proposedOwner) && recovery.proposedOwner == address(0)
    /// @custom:key ensures \old(recovery.approvals) >= threshold
    /// @custom:key ensures \old(recovery.readyAt) != 0 && block.timestamp >= \old(recovery.readyAt)
    /// @custom:key assignable owner, recovery.proposedOwner, recovery.readyAt, recovery.approvals, round
    function finalizeRecovery() external {
        Recovery memory current = recovery;
        if (current.proposedOwner == address(0)) revert NoRecovery();
        if (current.readyAt == 0 || block.timestamp < current.readyAt) revert NotReady(current.readyAt);
        _clearRecovery();
        _setOwner(current.proposedOwner);
    }

    /// @custom:key ensures \result == (recovery.readyAt != 0 && block.timestamp >= recovery.readyAt)
    /// @custom:key assignable \nothing
    function isRecoverable() external view returns (bool) {
        return recovery.readyAt != 0 && block.timestamp >= recovery.readyAt;
    }

    function _checkCandidate(address candidate) private view {
        if (candidate == address(0) || candidate == owner || isGuardian[candidate]) {
            revert InvalidOwner(candidate);
        }
    }

    function _setOwner(address newOwner) private {
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    function _addGuardian(address guardian) private {
        if (guardian == address(0) || guardian == owner || isGuardian[guardian]) {
            revert InvalidGuardian(guardian);
        }
        isGuardian[guardian] = true;
        guardianCount += 1;
        emit GuardianAdded(guardian);
    }

    function _approve() private {
        if (hasApproved[round][msg.sender]) revert AlreadyApproved(msg.sender);
        hasApproved[round][msg.sender] = true;
        uint32 approvals = recovery.approvals + 1;
        recovery.approvals = approvals;
        emit RecoveryApproved(round, msg.sender);
        if (approvals == threshold) {
            uint256 readyAt = block.timestamp + delay;
            if (readyAt > type(uint64).max) revert TimeOverflow();
            recovery.readyAt = uint64(readyAt);
            emit RecoveryScheduled(round, readyAt);
        }
    }

    function _clearRecovery() private {
        delete recovery;
        unchecked {
            ++round;
        }
    }
}
