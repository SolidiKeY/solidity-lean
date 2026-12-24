// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// The part of ERC-20 the escrow uses.
interface IERC20 {
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// Linear token streams: a sender escrows a deposit that a recipient earns at
/// a constant rate per second between two instants. Either party can cancel;
/// each then receives its pro-rata share.
contract TokenStream {
    struct Stream {
        address sender;
        address recipient;
        uint256 deposit;
        uint256 ratePerSecond;
        uint256 startTime;
        uint256 stopTime;
        uint256 withdrawn;
        uint256 refunded;
        bool canceled;
    }

    error NotOwner();
    error NotParty(uint256 streamId, address caller);
    error NotRecipient(uint256 streamId, address caller);
    error UnknownStream(uint256 streamId);
    error StreamCanceled(uint256 streamId);
    error CreationPaused();
    error Reentrancy();
    error InvalidRecipient();
    error InvalidSchedule(uint256 startTime, uint256 stopTime);
    error InvalidDeposit(uint256 deposit, uint256 duration);
    error InvalidAmount(uint256 amount, uint256 available);
    error TransferFailed();

    event StreamCreated(uint256 indexed streamId, address indexed sender, address indexed recipient, uint256 deposit);
    event Withdrawn(uint256 indexed streamId, address indexed recipient, uint256 amount);
    event Canceled(uint256 indexed streamId, uint256 recipientAmount, uint256 senderAmount);
    event RecipientChanged(uint256 indexed streamId, address indexed from, address indexed to);
    event PausedSet(bool paused);
    event OwnershipTransferred(address indexed from, address indexed to);

    IERC20 public immutable token;
    address public owner;
    bool public paused;
    uint256 public nextStreamId;
    uint256 private _entered;
    mapping(uint256 => Stream) private _streams;

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner();
        _;
    }

    modifier nonReentrant() {
        if (_entered == 1) revert Reentrancy();
        _entered = 1;
        _;
        _entered = 0;
    }

    modifier exists(uint256 streamId) {
        if (_streams[streamId].sender == address(0)) revert UnknownStream(streamId);
        _;
    }

    constructor(IERC20 token_) {
        token = token_;
        owner = msg.sender;
        nextStreamId = 1;
    }

    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert InvalidRecipient();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    function createStream(address recipient, uint256 deposit, uint256 startTime, uint256 stopTime)
        external
        nonReentrant
        returns (uint256 streamId)
    {
        if (paused) revert CreationPaused();
        if (recipient == address(0) || recipient == address(this) || recipient == msg.sender) {
            revert InvalidRecipient();
        }
        if (startTime < block.timestamp || stopTime <= startTime) revert InvalidSchedule(startTime, stopTime);
        uint256 duration;
        unchecked {
            duration = stopTime - startTime;
        }
        if (deposit == 0 || deposit % duration != 0) revert InvalidDeposit(deposit, duration);

        streamId = nextStreamId;
        _streams[streamId] = Stream({
            sender: msg.sender,
            recipient: recipient,
            deposit: deposit,
            ratePerSecond: deposit / duration,
            startTime: startTime,
            stopTime: stopTime,
            withdrawn: 0,
            refunded: 0,
            canceled: false
        });
        nextStreamId = streamId + 1;
        emit StreamCreated(streamId, msg.sender, recipient, deposit);
        try token.transferFrom(msg.sender, address(this), deposit) returns (bool ok) { if (!ok) revert TransferFailed(); } catch { revert TransferFailed(); }
    }

    function getStream(uint256 streamId) external view exists(streamId) returns (Stream memory) {
        return _streams[streamId];
    }

    function elapsed(uint256 streamId) public view exists(streamId) returns (uint256) {
        Stream storage s = _streams[streamId];
        if (block.timestamp <= s.startTime) return 0;
        if (block.timestamp >= s.stopTime) return s.stopTime - s.startTime;
        unchecked {
            return block.timestamp - s.startTime;
        }
    }

    function streamed(uint256 streamId) public view returns (uint256) {
        return elapsed(streamId) * _streams[streamId].ratePerSecond;
    }

    function withdrawable(uint256 streamId) public view returns (uint256) {
        if (_streams[streamId].canceled) return 0;
        return streamed(streamId) - _streams[streamId].withdrawn;
    }

    function refundable(uint256 streamId) public view returns (uint256) {
        if (_streams[streamId].canceled) return 0;
        return _streams[streamId].deposit - streamed(streamId);
    }

    function withdraw(uint256 streamId, uint256 amount) external nonReentrant exists(streamId) {
        Stream storage s = _streams[streamId];
        if (msg.sender != s.recipient) revert NotRecipient(streamId, msg.sender);
        if (s.canceled) revert StreamCanceled(streamId);
        uint256 available = withdrawable(streamId);
        if (amount == 0 || amount > available) revert InvalidAmount(amount, available);
        unchecked {
            s.withdrawn += amount;
        }
        emit Withdrawn(streamId, s.recipient, amount);
        try token.transfer(s.recipient, amount) returns (bool ok) { if (!ok) revert TransferFailed(); } catch { revert TransferFailed(); }
    }

    function cancel(uint256 streamId) external nonReentrant exists(streamId) {
        Stream storage s = _streams[streamId];
        if (msg.sender != s.sender && msg.sender != s.recipient) revert NotParty(streamId, msg.sender);
        if (s.canceled) revert StreamCanceled(streamId);
        uint256 recipientAmount = withdrawable(streamId);
        uint256 senderAmount = refundable(streamId);
        s.canceled = true;
        s.withdrawn += recipientAmount;
        s.refunded = senderAmount;
        emit Canceled(streamId, recipientAmount, senderAmount);
        if (recipientAmount > 0) {
            try token.transfer(s.recipient, recipientAmount) returns (bool ok) { if (!ok) revert TransferFailed(); } catch { revert TransferFailed(); }
        }
        if (senderAmount > 0) {
            try token.transfer(s.sender, senderAmount) returns (bool ok) { if (!ok) revert TransferFailed(); } catch { revert TransferFailed(); }
        }
    }

    function setRecipient(uint256 streamId, address newRecipient) external exists(streamId) {
        Stream storage s = _streams[streamId];
        if (msg.sender != s.recipient) revert NotRecipient(streamId, msg.sender);
        if (newRecipient == address(0) || newRecipient == address(this) || newRecipient == s.sender) {
            revert InvalidRecipient();
        }
        emit RecipientChanged(streamId, s.recipient, newRecipient);
        s.recipient = newRecipient;
    }
}
