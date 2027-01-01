// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// Recurring payments in one ERC-20 token. A merchant publishes a plan, a
/// subscriber approves it, and anyone may then trigger one charge per period.
contract Subscriptions {
    struct Plan {
        address merchant;
        uint64 period;
        bool open;
        uint256 price;
    }

    struct Subscription {
        uint64 nextCharge;
        bool active;
        uint256 price;
    }

    uint256 public constant MAX_FEE_BPS = 1000;
    uint256 private constant BPS = 10000;

    IERC20 public immutable token;
    address public owner;
    address public pendingOwner;
    address public feeRecipient;
    uint256 public feeBps;
    bool public paused;
    bool private locked;
    uint256 public planCount;
    mapping(uint256 => Plan) public plans;
    mapping(uint256 => mapping(address => Subscription)) public subscriptions;

    event PlanCreated(uint256 indexed planId, address indexed merchant, uint256 price, uint64 period);
    event PlanClosed(uint256 indexed planId);
    event PriceChanged(uint256 indexed planId, uint256 price);
    event Subscribed(uint256 indexed planId, address indexed subscriber, uint256 price, uint64 nextCharge);
    event Cancelled(uint256 indexed planId, address indexed subscriber);
    event Charged(uint256 indexed planId, address indexed subscriber, uint256 amount, uint256 fee, uint64 nextCharge);
    event FeeChanged(uint256 feeBps, address feeRecipient);
    event PausedSet(bool paused);
    event OwnershipTransferStarted(address indexed previousOwner, address indexed newOwner);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);

    error NotOwner();
    error NotPendingOwner();
    error NotMerchant();
    error ZeroAddress();
    error InvalidPlan();
    error PlanNotOpen(uint256 planId);
    error PriceTooHigh(uint256 price, uint256 maxPrice);
    error AlreadySubscribed();
    error NotSubscribed();
    error NotDue(uint256 nextCharge);
    error FeeTooHigh(uint256 feeBps);
    error EnforcedPause();
    error Reentrancy();
    error TransferFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner();
        _;
    }

    modifier onlyMerchant(uint256 planId) {
        if (msg.sender != plans[planId].merchant) revert NotMerchant();
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert EnforcedPause();
        _;
    }

    modifier nonReentrant() {
        if (locked) revert Reentrancy();
        locked = true;
        _;
        locked = false;
    }

    /// @custom:key ensures !(feeBps_ > 1000)
    /// @custom:key ensures owner == msg.sender && token == token_ && feeRecipient == feeRecipient_ && feeBps == feeBps_
    /// @custom:key ensures !paused && !locked && planCount == 0 && pendingOwner == address(0)
    /// @custom:key ensures \forall uint256 p; \forall address a; !subscriptions[p][a].active && subscriptions[p][a].nextCharge == 0
    constructor(address token_, address feeRecipient_, uint256 feeBps_) {
        if (token_ == address(0) || feeRecipient_ == address(0)) revert ZeroAddress();
        if (feeBps_ > MAX_FEE_BPS) revert FeeTooHigh(feeBps_);
        token = IERC20(token_);
        feeRecipient = feeRecipient_;
        feeBps = feeBps_;
        owner = msg.sender;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// @custom:key ensures !paused && price != 0 && period != 0 && \result == \old(planCount)
    /// @custom:key ensures plans[\result].merchant == msg.sender && plans[\result].period == period && plans[\result].open && plans[\result].price == price
    /// @custom:key assignable planCount, plans[planCount]
    function createPlan(uint256 price, uint64 period) external whenNotPaused returns (uint256 planId) {
        if (price == 0 || period == 0) revert InvalidPlan();
        planId = planCount;
        plans[planId] = Plan({merchant: msg.sender, period: period, open: true, price: price});
        unchecked {
            planCount = planId + 1;
        }
        emit PlanCreated(planId, msg.sender, price, period);
    }

    /// A new price binds new subscribers only: a subscription keeps the price it approved.
    /// @custom:key ensures plans[planId].merchant == msg.sender && price != 0 && plans[planId].price == price
    /// @custom:key assignable plans[planId].price
    function setPrice(uint256 planId, uint256 price) external onlyMerchant(planId) {
        if (price == 0) revert InvalidPlan();
        plans[planId].price = price;
        emit PriceChanged(planId, price);
    }

    /// @custom:key ensures plans[planId].merchant == msg.sender && !plans[planId].open
    /// @custom:key assignable plans[planId].open
    function closePlan(uint256 planId) external onlyMerchant(planId) {
        plans[planId].open = false;
        emit PlanClosed(planId);
    }

    /// Subscribing again after a cancellation keeps the end of the period already paid.
    /// @custom:key ensures !paused && plans[planId].open && !\old(subscriptions[planId][msg.sender].active) && !(plans[planId].price > maxPrice)
    /// @custom:key ensures subscriptions[planId][msg.sender].active && subscriptions[planId][msg.sender].price == plans[planId].price
    /// @custom:key ensures subscriptions[planId][msg.sender].nextCharge == \old(subscriptions[planId][msg.sender].nextCharge) || \old(subscriptions[planId][msg.sender].nextCharge) < block.timestamp
    /// @custom:key ensures \old(subscriptions[planId][msg.sender].nextCharge) < block.timestamp -> block.timestamp <= 18446744073709551615 -> subscriptions[planId][msg.sender].nextCharge == block.timestamp
    /// @custom:key ensures token == \old(token) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && feeRecipient == \old(feeRecipient) && feeBps == \old(feeBps) && paused == \old(paused) && locked == \old(locked) && planCount == \old(planCount)
    /// @custom:key ensures \forall uint256 p; plans[p].merchant == \old(plans[p].merchant) && plans[p].period == \old(plans[p].period) && plans[p].open == \old(plans[p].open) && plans[p].price == \old(plans[p].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; p != planId -> subscriptions[p][a].nextCharge == \old(subscriptions[p][a].nextCharge) && subscriptions[p][a].active == \old(subscriptions[p][a].active) && subscriptions[p][a].price == \old(subscriptions[p][a].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; a != msg.sender -> subscriptions[p][a].nextCharge == \old(subscriptions[p][a].nextCharge) && subscriptions[p][a].active == \old(subscriptions[p][a].active) && subscriptions[p][a].price == \old(subscriptions[p][a].price)
    function subscribe(uint256 planId, uint256 maxPrice) external whenNotPaused {
        Plan storage plan = plans[planId];
        Subscription storage sub = subscriptions[planId][msg.sender];
        if (!plan.open) revert PlanNotOpen(planId);
        if (sub.active) revert AlreadySubscribed();
        if (plan.price > maxPrice) revert PriceTooHigh(plan.price, maxPrice);
        sub.active = true;
        sub.price = plan.price;
        if (sub.nextCharge < block.timestamp) {
            sub.nextCharge = uint64(block.timestamp);
        }
        emit Subscribed(planId, msg.sender, sub.price, sub.nextCharge);
    }

    /// @custom:key ensures \old(subscriptions[planId][msg.sender].active) && !subscriptions[planId][msg.sender].active
    /// @custom:key ensures token == \old(token) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && feeRecipient == \old(feeRecipient) && feeBps == \old(feeBps) && paused == \old(paused) && locked == \old(locked) && planCount == \old(planCount)
    /// @custom:key ensures \forall uint256 p; plans[p].merchant == \old(plans[p].merchant) && plans[p].period == \old(plans[p].period) && plans[p].open == \old(plans[p].open) && plans[p].price == \old(plans[p].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; subscriptions[p][a].nextCharge == \old(subscriptions[p][a].nextCharge) && subscriptions[p][a].price == \old(subscriptions[p][a].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; p != planId -> subscriptions[p][a].active == \old(subscriptions[p][a].active)
    /// @custom:key ensures \forall uint256 p; \forall address a; a != msg.sender -> subscriptions[p][a].active == \old(subscriptions[p][a].active)
    function cancel(uint256 planId) external {
        _cancel(planId, msg.sender);
    }

    /// @custom:key ensures plans[planId].merchant == msg.sender && \old(subscriptions[planId][subscriber].active) && !subscriptions[planId][subscriber].active
    /// @custom:key ensures token == \old(token) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && feeRecipient == \old(feeRecipient) && feeBps == \old(feeBps) && paused == \old(paused) && locked == \old(locked) && planCount == \old(planCount)
    /// @custom:key ensures \forall uint256 p; plans[p].merchant == \old(plans[p].merchant) && plans[p].period == \old(plans[p].period) && plans[p].open == \old(plans[p].open) && plans[p].price == \old(plans[p].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; subscriptions[p][a].nextCharge == \old(subscriptions[p][a].nextCharge) && subscriptions[p][a].price == \old(subscriptions[p][a].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; p != planId -> subscriptions[p][a].active == \old(subscriptions[p][a].active)
    /// @custom:key ensures \forall uint256 p; \forall address a; a != subscriber -> subscriptions[p][a].active == \old(subscriptions[p][a].active)
    function cancelFor(uint256 planId, address subscriber) external onlyMerchant(planId) {
        _cancel(planId, subscriber);
    }

    /// @custom:key ensures !paused && \old(subscriptions[planId][subscriber].active) && !(block.timestamp < \old(subscriptions[planId][subscriber].nextCharge))
    /// @custom:key ensures block.timestamp <= 18446744073709551615 -> subscriptions[planId][subscriber].nextCharge == block.timestamp + plans[planId].period
    /// @custom:key ensures !locked
    /// @custom:key ensures token == \old(token) && owner == \old(owner) && pendingOwner == \old(pendingOwner) && feeRecipient == \old(feeRecipient) && feeBps == \old(feeBps) && paused == \old(paused) && locked == \old(locked) && planCount == \old(planCount)
    /// @custom:key ensures \forall uint256 p; plans[p].merchant == \old(plans[p].merchant) && plans[p].period == \old(plans[p].period) && plans[p].open == \old(plans[p].open) && plans[p].price == \old(plans[p].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; subscriptions[p][a].active == \old(subscriptions[p][a].active) && subscriptions[p][a].price == \old(subscriptions[p][a].price)
    /// @custom:key ensures \forall uint256 p; \forall address a; p != planId -> subscriptions[p][a].nextCharge == \old(subscriptions[p][a].nextCharge)
    /// @custom:key ensures \forall uint256 p; \forall address a; a != subscriber -> subscriptions[p][a].nextCharge == \old(subscriptions[p][a].nextCharge)
    function charge(uint256 planId, address subscriber) external whenNotPaused nonReentrant {
        _charge(planId, subscriber);
    }

    /// @custom:key ensures !paused && plans[planId].period == \old(plans[planId].period)
    /// @custom:key ensures \forall address a; subscriptions[planId][a].nextCharge == \old(subscriptions[planId][a].nextCharge) || (\old(subscriptions[planId][a].active) && block.timestamp >= \old(subscriptions[planId][a].nextCharge))
    function chargeMany(uint256 planId, address[] calldata subscribers) external whenNotPaused nonReentrant {
        for (uint256 i = 0; i < subscribers.length; ) {
            _charge(planId, subscribers[i]);
            unchecked {
                ++i;
            }
        }
    }

    /// @custom:key ensures \result == (subscriptions[planId][subscriber].active && block.timestamp >= subscriptions[planId][subscriber].nextCharge)
    /// @custom:key assignable \nothing
    function isDue(uint256 planId, address subscriber) external view returns (bool) {
        Subscription storage sub = subscriptions[planId][subscriber];
        return sub.active && block.timestamp >= sub.nextCharge;
    }

    /// @custom:key ensures owner == msg.sender && feeBps_ <= 1000 && feeRecipient_ != address(0) && feeBps == feeBps_ && feeRecipient == feeRecipient_
    /// @custom:key assignable feeBps, feeRecipient
    function setFee(uint256 feeBps_, address feeRecipient_) external onlyOwner {
        if (feeBps_ > MAX_FEE_BPS) revert FeeTooHigh(feeBps_);
        if (feeRecipient_ == address(0)) revert ZeroAddress();
        feeBps = feeBps_;
        feeRecipient = feeRecipient_;
        emit FeeChanged(feeBps_, feeRecipient_);
    }

    /// @custom:key ensures owner == msg.sender && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures owner == msg.sender && pendingOwner == newOwner
    /// @custom:key assignable pendingOwner
    function transferOwnership(address newOwner) external onlyOwner {
        pendingOwner = newOwner;
        emit OwnershipTransferStarted(owner, newOwner);
    }

    /// @custom:key ensures \old(pendingOwner) == msg.sender && owner == msg.sender && pendingOwner == address(0)
    /// @custom:key assignable owner, pendingOwner
    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotPendingOwner();
        emit OwnershipTransferred(owner, msg.sender);
        owner = msg.sender;
        delete pendingOwner;
    }

    function _cancel(uint256 planId, address subscriber) private {
        Subscription storage sub = subscriptions[planId][subscriber];
        if (!sub.active) revert NotSubscribed();
        sub.active = false;
        emit Cancelled(planId, subscriber);
    }

    /// The schedule moves before the token is called.
    function _charge(uint256 planId, address subscriber) private {
        Plan storage plan = plans[planId];
        Subscription storage sub = subscriptions[planId][subscriber];
        if (!sub.active) revert NotSubscribed();
        if (block.timestamp < sub.nextCharge) revert NotDue(sub.nextCharge);
        uint64 next = uint64(block.timestamp) + plan.period;
        sub.nextCharge = next;
        uint256 amount = sub.price;
        uint256 fee = (amount * feeBps) / BPS;
        emit Charged(planId, subscriber, amount, fee, next);
        _pull(subscriber, plan.merchant, amount - fee);
        if (fee != 0) _pull(subscriber, feeRecipient, fee);
    }

    /// `if (!token.transferFrom(...)) revert TransferFailed();`, in the form the import accepts.
    function _pull(address from, address to, uint256 amount) private {
        try token.transferFrom(from, to, amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch {
            revert TransferFailed();
        }
    }
}
