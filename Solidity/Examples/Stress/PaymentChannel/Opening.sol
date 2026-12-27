// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// @title The constructor of `PaymentChannel.sol`, its state and its invariants
/// @notice One change: `DOMAIN_SEPARATOR` is a parameter, not the hash of the
/// domain, because the importer refuses `block.chainid`.
/// @custom:key invariant withdrawn <= deposit
/// @custom:key invariant !closed -> pendingRefund == 0
/// @custom:key invariant pendingRefund <= deposit - withdrawn
/// @custom:key invariant sender != recipient
/// @custom:key invariant recipient != this -> net(recipient) + withdrawn == 0
/// @custom:key invariant sender != this && !closed -> net(sender) == deposit
/// @custom:key invariant sender != this && closed -> net(sender) - withdrawn == pendingRefund
contract Opening {
    uint256 public constant MIN_DURATION = 1 hours;

    address payable public immutable sender;
    address payable public immutable recipient;
    bytes32 public immutable DOMAIN_SEPARATOR;

    uint256 public deposit;
    uint256 public withdrawn;
    uint256 public pendingRefund;
    uint256 public expiration;
    bool public closed;

    event ChannelOpened(address indexed sender, address indexed recipient, uint256 deposit, uint256 expiration);

    error ZeroRecipient();
    error SelfChannel();
    error ZeroDeposit();
    error DurationTooShort(uint256 duration);

    /// @custom:key ensures sender == msg.sender && recipient == recipient_ && recipient_ != 0
    /// @custom:key ensures deposit == msg.value && msg.value > 0
    /// @custom:key ensures withdrawn == 0 && pendingRefund == 0 && !closed
    /// @custom:key ensures duration >= 3600 && expiration == block.timestamp + duration
    constructor(address payable recipient_, uint256 duration, bytes32 domainSeparator) payable {
        if (recipient_ == address(0)) revert ZeroRecipient();
        if (recipient_ == msg.sender) revert SelfChannel();
        if (msg.value == 0) revert ZeroDeposit();
        if (duration < MIN_DURATION) revert DurationTooShort(duration);
        sender = payable(msg.sender);
        recipient = recipient_;
        deposit = msg.value;
        expiration = block.timestamp + duration;
        DOMAIN_SEPARATOR = domainSeparator;
        emit ChannelOpened(msg.sender, recipient_, msg.value, expiration);
    }
}
