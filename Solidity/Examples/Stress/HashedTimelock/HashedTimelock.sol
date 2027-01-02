// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// @title Hashed timelock for ether atomic swaps
/// @notice A sender locks ether for a recipient under a SHA-256 hash and a deadline.
/// The recipient claims it with the preimage before the deadline; from the deadline
/// on the sender takes it back. Revealing the preimage here lets the counterparty
/// claim the matching lock on the other chain.
contract HashedTimelock {
    enum Status { None, Open, Claimed, Refunded }

    struct Swap {
        address sender;
        address recipient;
        uint256 amount;
        bytes32 hashlock;
        uint256 deadline;
        bytes32 preimage;
        Status status;
    }

    uint256 public constant MIN_LOCK = 1 hours;
    uint256 public constant MAX_LOCK = 30 days;

    address public guardian;
    bool public paused;
    uint256 public openSwaps;
    uint256 public totalLocked;
    mapping(address => uint256) public nonces;
    mapping(bytes32 => Swap) private swaps;

    event SwapOpened(bytes32 indexed id, address indexed sender, address indexed recipient, uint256 amount, bytes32 hashlock, uint256 deadline);
    event SwapClaimed(bytes32 indexed id, bytes32 preimage);
    event SwapRefunded(bytes32 indexed id);
    event PausedSet(bool paused);
    event GuardianChanged(address indexed previous, address indexed next);

    error NotGuardian(address caller);
    error NotParty(address caller);
    error IsPaused();
    error ZeroAddress();
    error ZeroAmount();
    error BadDeadline(uint256 deadline);
    error SwapExists(bytes32 id);
    error SwapNotOpen(bytes32 id, Status status);
    error WrongPreimage(bytes32 id);
    error DeadlinePassed(uint256 deadline);
    error DeadlineNotReached(uint256 deadline);
    error TransferFailed();

    modifier onlyGuardian() {
        if (msg.sender != guardian) revert NotGuardian(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert IsPaused();
        _;
    }

    modifier onlyOpen(bytes32 id) {
        if (swaps[id].status != Status.Open) revert SwapNotOpen(id, swaps[id].status);
        _;
    }

    /// @custom:key ensures guardian == firstGuardian && firstGuardian != address(0)
    /// @custom:key ensures !paused && openSwaps == 0 && totalLocked == 0
    constructor(address firstGuardian) {
        if (firstGuardian == address(0)) revert ZeroAddress();
        guardian = firstGuardian;
        emit GuardianChanged(address(0), firstGuardian);
    }

    /// @notice Lock `msg.value` for `recipient` until `deadline`.
    /// @custom:key ensures !paused && recipient != address(0) && msg.value > 0
    /// @custom:key ensures \forall uint k; k == id -> \old(swaps[k].status) == Status.None && swaps[k].status == Status.Open
    /// @custom:key ensures swaps[id].sender == msg.sender && swaps[id].recipient == recipient
    /// @custom:key ensures swaps[id].amount == msg.value && swaps[id].hashlock == hashlock && swaps[id].deadline == deadline
    /// @custom:key ensures openSwaps == \old(openSwaps) + 1 && totalLocked == \old(totalLocked) + msg.value
    /// @custom:key ensures \forall uint k; k != id -> swaps[k].status == \old(swaps[k].status)
    function open(address recipient, bytes32 hashlock, uint256 deadline)
        external
        payable
        whenNotPaused
        returns (bytes32 id)
    {
        if (recipient == address(0)) revert ZeroAddress();
        if (msg.value == 0) revert ZeroAmount();
        if (deadline < block.timestamp + MIN_LOCK || deadline > block.timestamp + MAX_LOCK) {
            revert BadDeadline(deadline);
        }
        uint256 nonce = nonces[msg.sender];
        unchecked {
            nonces[msg.sender] = nonce + 1;
        }
        id = keccak256(abi.encode(msg.sender, recipient, msg.value, hashlock, deadline, nonce));
        if (swaps[id].status != Status.None) revert SwapExists(id);
        swaps[id] = Swap({
            sender: msg.sender,
            recipient: recipient,
            amount: msg.value,
            hashlock: hashlock,
            deadline: deadline,
            preimage: bytes32(0),
            status: Status.Open
        });
        openSwaps += 1;
        totalLocked += msg.value;
        emit SwapOpened(id, msg.sender, recipient, msg.value, hashlock, deadline);
    }

    /// @notice The recipient takes the ether by revealing the preimage before the deadline.
    /// @custom:key ensures \old(swaps[id].status) == Status.Open && swaps[id].status == Status.Claimed
    /// @custom:key ensures msg.sender == \old(swaps[id].recipient) && !(block.timestamp >= \old(swaps[id].deadline))
    /// @custom:key ensures swaps[id].preimage == preimage
    /// @custom:key ensures openSwaps == \old(openSwaps) - 1 && totalLocked == \old(totalLocked) - \old(swaps[id].amount)
    /// @custom:key ensures \forall uint k; k != id -> swaps[k].status == \old(swaps[k].status)
    function claim(bytes32 id, bytes32 preimage) external onlyOpen(id) {
        Swap storage s = swaps[id];
        if (msg.sender != s.recipient) revert NotParty(msg.sender);
        if (block.timestamp >= s.deadline) revert DeadlinePassed(s.deadline);
        if (hashOf(preimage) != s.hashlock) revert WrongPreimage(id);
        s.status = Status.Claimed;
        s.preimage = preimage;
        _release(s.recipient, s.amount);
        emit SwapClaimed(id, preimage);
    }

    /// @notice The sender takes the ether back once the deadline has passed.
    /// @custom:key ensures \old(swaps[id].status) == Status.Open && swaps[id].status == Status.Refunded
    /// @custom:key ensures msg.sender == \old(swaps[id].sender) && !(block.timestamp < \old(swaps[id].deadline))
    /// @custom:key ensures openSwaps == \old(openSwaps) - 1 && totalLocked == \old(totalLocked) - \old(swaps[id].amount)
    /// @custom:key ensures \forall uint k; k != id -> swaps[k].status == \old(swaps[k].status)
    function refund(bytes32 id) external onlyOpen(id) {
        Swap storage s = swaps[id];
        if (msg.sender != s.sender) revert NotParty(msg.sender);
        if (block.timestamp < s.deadline) revert DeadlineNotReached(s.deadline);
        s.status = Status.Refunded;
        _release(s.sender, s.amount);
        emit SwapRefunded(id);
    }

    /// @notice Stop or resume new swaps; open ones can always be settled.
    /// @custom:key ensures msg.sender == guardian && paused == value && guardian == \old(guardian)
    /// @custom:key ensures openSwaps == \old(openSwaps) && totalLocked == \old(totalLocked)
    /// @custom:key ensures \forall uint k; swaps[k].status == \old(swaps[k].status)
    function setPaused(bool value) external onlyGuardian {
        paused = value;
        emit PausedSet(value);
    }

    /// @custom:key ensures msg.sender == \old(guardian) && guardian == next && next != address(0)
    /// @custom:key ensures paused == \old(paused) && openSwaps == \old(openSwaps) && totalLocked == \old(totalLocked)
    /// @custom:key ensures \forall uint k; swaps[k].status == \old(swaps[k].status)
    function setGuardian(address next) external onlyGuardian {
        if (next == address(0)) revert ZeroAddress();
        emit GuardianChanged(guardian, next);
        guardian = next;
    }

    /// @notice The full record of a swap.
    /// @custom:key ensures swaps[id].status == \old(swaps[id].status)
    function getSwap(bytes32 id) external view returns (Swap memory) {
        return swaps[id];
    }

    /// @custom:key ensures \result <-> swaps[id].status == Status.Open && block.timestamp >= swaps[id].deadline
    function isRefundable(bytes32 id) external view returns (bool) {
        Swap storage s = swaps[id];
        return s.status == Status.Open && block.timestamp >= s.deadline;
    }

    /// @notice The hash a lock commits to: SHA-256, so the other chain can check it too.
    /// @custom:key skip
    function hashOf(bytes32 preimage) public pure returns (bytes32) {
        return sha256(abi.encodePacked(preimage));
    }

    /// @dev State is final before the call, so a reentrant caller finds the swap settled.
    /// @custom:key skip
    function _release(address to, uint256 amount) private {
        openSwaps -= 1;
        totalLocked -= amount;
        (bool ok, ) = payable(to).call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}
