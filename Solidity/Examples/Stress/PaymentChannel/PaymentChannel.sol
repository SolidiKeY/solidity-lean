// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// @title PaymentChannel
/// @notice A unidirectional payment channel. The deployer locks ether and pays
/// the recipient off chain with signed vouchers, each for the cumulative amount
/// owed so far. The recipient redeems the latest voucher; after the expiration
/// the sender takes back what was never redeemed.
/// @custom:key invariant withdrawn <= deposit
/// @custom:key invariant !closed -> pendingRefund == 0
/// @custom:key invariant pendingRefund <= deposit - withdrawn
/// @custom:key invariant sender != recipient
/// @custom:key invariant recipient != this -> net(recipient) + withdrawn == 0
/// @custom:key invariant sender != this && !closed -> net(sender) == deposit
/// @custom:key invariant sender != this && closed -> net(sender) - withdrawn == pendingRefund
contract PaymentChannel {
    bytes32 private constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    bytes32 private constant VOUCHER_TYPEHASH = keccak256("Voucher(uint256 cumulativeAmount)");
    /// Upper half of the curve order: a larger `s` is a malleable signature.
    uint256 private constant MAX_S =
        0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0;
    uint256 public constant MIN_DURATION = 1 hours;

    address payable public immutable sender;
    address payable public immutable recipient;
    bytes32 public immutable DOMAIN_SEPARATOR;

    /// Ether locked by the sender over the life of the channel.
    uint256 public deposit;
    /// Cumulative amount paid to the recipient.
    uint256 public withdrawn;
    /// Refund whose delivery failed at closing, for the sender to claim.
    uint256 public pendingRefund;
    uint256 public expiration;
    bool public closed;

    event ChannelOpened(address indexed sender, address indexed recipient, uint256 deposit, uint256 expiration);
    event ToppedUp(uint256 amount, uint256 deposit);
    event Extended(uint256 expiration);
    event Withdrawn(uint256 amount, uint256 cumulativeAmount);
    event ChannelClosed(uint256 paidToRecipient, uint256 refundedToSender);
    event RefundDeferred(uint256 amount);

    error ZeroRecipient();
    error SelfChannel();
    error ZeroDeposit();
    error DurationTooShort(uint256 duration);
    error OnlySender(address caller);
    error OnlyRecipient(address caller);
    error AlreadyClosed();
    error NotExpired(uint256 expiration);
    error ExpirationNotLater(uint256 current, uint256 requested);
    error ExceedsDeposit(uint256 cumulativeAmount, uint256 deposit);
    error StaleVoucher(uint256 cumulativeAmount, uint256 withdrawn);
    error BadSignatureLength(uint256 length);
    error InvalidSignature();
    error NothingToClaim();
    error TransferFailed();

    modifier onlySender() {
        if (msg.sender != sender) revert OnlySender(msg.sender);
        _;
    }

    modifier onlyRecipient() {
        if (msg.sender != recipient) revert OnlyRecipient(msg.sender);
        _;
    }

    modifier whenOpen() {
        if (closed) revert AlreadyClosed();
        _;
    }

    /// @custom:key ensures sender == msg.sender && recipient == recipient_ && recipient_ != 0
    /// @custom:key ensures deposit == msg.value && msg.value > 0
    /// @custom:key ensures withdrawn == 0 && pendingRefund == 0 && !closed
    /// @custom:key ensures duration >= 3600 && expiration == block.timestamp + duration
    constructor(address payable recipient_, uint256 duration) payable {
        if (recipient_ == address(0)) revert ZeroRecipient();
        if (recipient_ == msg.sender) revert SelfChannel();
        if (msg.value == 0) revert ZeroDeposit();
        if (duration < MIN_DURATION) revert DurationTooShort(duration);
        sender = payable(msg.sender);
        recipient = recipient_;
        deposit = msg.value;
        expiration = block.timestamp + duration;
        DOMAIN_SEPARATOR = keccak256(
            abi.encode(DOMAIN_TYPEHASH, keccak256("PaymentChannel"), keccak256("1"), block.chainid, address(this))
        );
        emit ChannelOpened(msg.sender, recipient_, msg.value, expiration);
    }

    /// @notice Lock more ether in the open channel.
    /// @custom:key ensures msg.sender == sender && msg.value > 0 && !\old(closed)
    /// @custom:key ensures deposit == \old(deposit) + msg.value
    /// @custom:key assignable deposit
    function topUp() external payable onlySender whenOpen {
        if (msg.value == 0) revert ZeroDeposit();
        deposit += msg.value;
        emit ToppedUp(msg.value, deposit);
    }

    /// @notice Postpone the expiration; it never moves backwards.
    /// @custom:key ensures msg.sender == sender && !\old(closed)
    /// @custom:key ensures expiration == newExpiration && newExpiration > \old(expiration)
    /// @custom:key assignable expiration
    function extend(uint256 newExpiration) external onlySender whenOpen {
        if (newExpiration <= expiration) revert ExpirationNotLater(expiration, newExpiration);
        expiration = newExpiration;
        emit Extended(newExpiration);
    }

    /// @notice Redeem a voucher and keep the channel open.
    /// @custom:key ensures msg.sender == recipient && !closed
    /// @custom:key ensures \old(withdrawn) < cumulativeAmount && cumulativeAmount <= deposit
    /// @custom:key ensures withdrawn == cumulativeAmount
    /// @custom:key ensures recipient != this -> net(recipient) == \old(net(recipient)) - (cumulativeAmount - \old(withdrawn))
    /// @custom:key assignable withdrawn
    function withdraw(uint256 cumulativeAmount, uint8 v, bytes32 r, bytes32 s) external onlyRecipient whenOpen {
        _requireVoucher(cumulativeAmount, v, r, s);
        uint256 amount = _redeem(cumulativeAmount);
        if (amount == 0) revert StaleVoucher(cumulativeAmount, withdrawn);
        emit Withdrawn(amount, cumulativeAmount);
        _pay(recipient, amount);
    }

    /// @notice Settle with the latest voucher: the recipient gets what it still
    /// owes, the sender the rest. A sender that refuses ether cannot block it.
    /// @custom:key ensures msg.sender == recipient && !\old(closed) && closed
    /// @custom:key ensures \old(withdrawn) <= cumulativeAmount && cumulativeAmount <= deposit
    /// @custom:key ensures withdrawn == cumulativeAmount
    /// @custom:key ensures recipient != this -> net(recipient) == \old(net(recipient)) - (cumulativeAmount - \old(withdrawn))
    /// @custom:key ensures sender != this && pendingRefund == 0 -> net(sender) == \old(net(sender)) - (deposit - cumulativeAmount)
    /// @custom:key ensures pendingRefund != 0 -> pendingRefund == deposit - cumulativeAmount && net(sender) == \old(net(sender))
    /// @custom:key assignable withdrawn, closed, pendingRefund
    function close(uint256 cumulativeAmount, uint8 v, bytes32 r, bytes32 s) external onlyRecipient whenOpen {
        _requireVoucher(cumulativeAmount, v, r, s);
        _settle(cumulativeAmount);
    }

    /// @notice `close` with the signature as the 65 bytes `r ++ s ++ v`.
    /// @custom:key ensures msg.sender == recipient && closed && withdrawn == cumulativeAmount
    function closeWithSignature(uint256 cumulativeAmount, bytes calldata signature) external onlyRecipient whenOpen {
        if (signature.length != 65) revert BadSignatureLength(signature.length);
        bytes32 r;
        bytes32 s;
        uint8 v;
        assembly ("memory-safe") {
            r := calldataload(signature.offset)
            s := calldataload(add(signature.offset, 32))
            v := byte(0, calldataload(add(signature.offset, 64)))
        }
        _requireVoucher(cumulativeAmount, v, r, s);
        _settle(cumulativeAmount);
    }

    /// @notice After the expiration, take back everything not yet redeemed.
    /// @custom:key ensures msg.sender == sender && !\old(closed) && closed && \old(expiration) <= block.timestamp
    /// @custom:key ensures sender != this -> net(sender) == \old(net(sender)) - (deposit - withdrawn)
    /// @custom:key assignable closed
    function claimTimeout() external onlySender whenOpen {
        if (block.timestamp < expiration) revert NotExpired(expiration);
        closed = true;
        uint256 refund = remaining();
        emit ChannelClosed(withdrawn, refund);
        _pay(sender, refund);
    }

    /// @notice Claim a refund whose delivery failed when the channel closed.
    /// @custom:key ensures msg.sender == sender && pendingRefund == 0 && \old(pendingRefund) > 0
    /// @custom:key ensures sender != this -> net(sender) == \old(net(sender)) - \old(pendingRefund)
    /// @custom:key assignable pendingRefund
    function claimRefund() external onlySender {
        uint256 refund = pendingRefund;
        if (refund == 0) revert NothingToClaim();
        pendingRefund = 0;
        _pay(sender, refund);
    }

    /// @notice Ether locked and not yet paid to the recipient.
    /// @custom:key ensures \result == deposit - withdrawn
    /// @custom:key assignable \nothing
    function remaining() public view returns (uint256) {
        unchecked {
            return deposit - withdrawn; // withdrawn <= deposit
        }
    }

    /// @notice The EIP-712 digest the sender signs for a cumulative amount.
    /// @custom:key assignable \nothing
    function voucherDigest(uint256 cumulativeAmount) public view returns (bytes32) {
        bytes32 structHash = keccak256(abi.encode(VOUCHER_TYPEHASH, cumulativeAmount));
        return keccak256(abi.encodePacked("\x19\x01", DOMAIN_SEPARATOR, structHash));
    }

    /// @custom:key assignable \nothing
    function _requireVoucher(uint256 cumulativeAmount, uint8 v, bytes32 r, bytes32 s) private view {
        if (uint256(s) > MAX_S) revert InvalidSignature();
        address signer = ecrecover(voucherDigest(cumulativeAmount), v, r, s);
        if (signer == address(0) || signer != sender) revert InvalidSignature();
    }

    /// Book a voucher and return what it adds to the recipient's payments.
    /// @custom:key requires !closed
    /// @custom:key ensures \result == cumulativeAmount - \old(withdrawn) && withdrawn == cumulativeAmount
    /// @custom:key ensures \old(withdrawn) <= cumulativeAmount && cumulativeAmount <= deposit
    /// @custom:key assignable withdrawn
    function _redeem(uint256 cumulativeAmount) private returns (uint256 amount) {
        if (cumulativeAmount > deposit) revert ExceedsDeposit(cumulativeAmount, deposit);
        if (cumulativeAmount < withdrawn) revert StaleVoucher(cumulativeAmount, withdrawn);
        unchecked {
            amount = cumulativeAmount - withdrawn; // checked just above
        }
        withdrawn = cumulativeAmount;
    }

    /// @custom:key requires !closed
    /// @custom:key ensures closed && withdrawn == cumulativeAmount
    function _settle(uint256 cumulativeAmount) private {
        uint256 amount = _redeem(cumulativeAmount);
        closed = true;
        uint256 refund = remaining();
        emit ChannelClosed(cumulativeAmount, refund);
        if (amount > 0) _pay(recipient, amount);
        if (refund > 0) {
            (bool ok, ) = sender.call{value: refund}("");
            if (!ok) {
                pendingRefund = refund;
                emit RefundDeferred(refund);
            }
        }
    }

    function _pay(address payable to, uint256 amount) private {
        (bool ok, ) = to.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}
