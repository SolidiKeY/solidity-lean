// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// @title A binary prediction market in ether.
/// @notice One wei buys one share of YES or NO until `closeTime`. The oracle then names the
/// winning side, whose holders split the pot pro rata, rounded down; the dust stays here. If nobody
/// holds the winning side, or the oracle misses `resolveBy`, the market is void and stakes go back.
/// The owner is trusted: they may replace the oracle until it has resolved.
contract PredictionMarket {
    enum Outcome { Open, Yes, No, Void }

    uint256 public constant MIN_STAKE = 1000;

    address public owner;
    address public oracle;
    uint256 public immutable closeTime;
    uint256 public immutable resolveBy;
    Outcome public outcome;
    bool public paused;
    bool private entered;

    uint256 public totalYes;
    uint256 public totalNo;
    uint256 public paidOut;
    mapping(address => uint256) public yesShares;
    mapping(address => uint256) public noShares;

    event Bought(address indexed account, bool indexed yes, uint256 amount);
    event Resolved(Outcome outcome, uint256 pot);
    event Redeemed(address indexed account, uint256 shares, uint256 payout);
    event Refunded(address indexed account, uint256 amount);
    event OracleChanged(address indexed oldOracle, address indexed newOracle);
    event PausedSet(bool paused);

    error NotOwner(address caller);
    error NotOracle(address caller);
    error ZeroAddress();
    error BadSchedule(uint256 closeTime, uint256 resolveBy);
    error IsPaused();
    error Reentered();
    error StakeTooSmall(uint256 amount);
    error MarketClosed();
    error MarketNotClosed();
    error WrongOutcome(Outcome outcome);
    error TooEarly(uint256 resolveBy);
    error TooLate(uint256 resolveBy);
    error NoShares();
    error TransferFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier onlyOracle() {
        if (msg.sender != oracle) revert NotOracle(msg.sender);
        _;
    }

    modifier inOutcome(Outcome expected) {
        if (outcome != expected) revert WrongOutcome(outcome);
        _;
    }

    modifier nonReentrant() {
        if (entered) revert Reentered();
        entered = true;
        _;
        entered = false;
    }

    /// @custom:key ensures owner == msg.sender && oracle == oracle_ && oracle_ != address(0)
    /// @custom:key ensures closeTime == closeTime_ && resolveBy == resolveBy_
    /// @custom:key ensures !(closeTime_ <= block.timestamp) && !(resolveBy_ <= closeTime_)
    /// @custom:key ensures outcome == Outcome.Open && !paused && !entered
    /// @custom:key ensures totalYes == 0 && totalNo == 0 && paidOut == 0
    /// @custom:key ensures \forall address a; yesShares[a] == 0 && noShares[a] == 0
    constructor(address oracle_, uint256 closeTime_, uint256 resolveBy_) {
        if (oracle_ == address(0)) revert ZeroAddress();
        if (closeTime_ <= block.timestamp || resolveBy_ <= closeTime_) {
            revert BadSchedule(closeTime_, resolveBy_);
        }
        owner = msg.sender;
        oracle = oracle_;
        closeTime = closeTime_;
        resolveBy = resolveBy_;
        emit OracleChanged(address(0), oracle_);
    }

    /// @notice Buy `msg.value` shares of one side.
    /// @custom:key requires yesShares[msg.sender] <= totalYes && noShares[msg.sender] <= totalNo
    /// @custom:key ensures \old(outcome) == Outcome.Open && !\old(paused) && !(block.timestamp >= closeTime) && !(msg.value < 1000)
    /// @custom:key ensures yes -> yesShares[msg.sender] == \old(yesShares[msg.sender]) + msg.value && totalYes == \old(totalYes) + msg.value
    /// @custom:key ensures yes -> noShares[msg.sender] == \old(noShares[msg.sender]) && totalNo == \old(totalNo)
    /// @custom:key ensures !yes -> noShares[msg.sender] == \old(noShares[msg.sender]) + msg.value && totalNo == \old(totalNo) + msg.value
    /// @custom:key ensures !yes -> yesShares[msg.sender] == \old(yesShares[msg.sender]) && totalYes == \old(totalYes)
    /// @custom:key ensures \forall address a; a != msg.sender -> yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures outcome == \old(outcome) && paidOut == \old(paidOut) && owner == \old(owner) && oracle == \old(oracle)
    /// @custom:key ensures paused == \old(paused) && entered == \old(entered)
    function buy(bool yes) external payable inOutcome(Outcome.Open) {
        if (paused) revert IsPaused();
        if (block.timestamp >= closeTime) revert MarketClosed();
        if (msg.value < MIN_STAKE) revert StakeTooSmall(msg.value);
        if (yes) {
            totalYes += msg.value;
            unchecked {
                yesShares[msg.sender] += msg.value; // at most totalYes
            }
        } else {
            totalNo += msg.value;
            unchecked {
                noShares[msg.sender] += msg.value; // at most totalNo
            }
        }
        emit Bought(msg.sender, yes, msg.value);
    }

    /// @notice The oracle names the winner, between `closeTime` and `resolveBy`.
    /// @custom:key ensures msg.sender == oracle && \old(outcome) == Outcome.Open
    /// @custom:key ensures !(block.timestamp < closeTime) && !(block.timestamp > resolveBy)
    /// @custom:key ensures yesWon && totalYes != 0 -> outcome == Outcome.Yes
    /// @custom:key ensures !yesWon && totalNo != 0 -> outcome == Outcome.No
    /// @custom:key ensures yesWon && totalYes == 0 || !yesWon && totalNo == 0 -> outcome == Outcome.Void
    /// @custom:key ensures \forall address a; yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures totalYes == \old(totalYes) && totalNo == \old(totalNo) && paidOut == \old(paidOut) && oracle == \old(oracle)
    /// @custom:key ensures owner == \old(owner) && paused == \old(paused) && entered == \old(entered)
    function resolve(bool yesWon) external onlyOracle inOutcome(Outcome.Open) {
        if (block.timestamp < closeTime) revert MarketNotClosed();
        if (block.timestamp > resolveBy) revert TooLate(resolveBy);
        if ((yesWon ? totalYes : totalNo) == 0) {
            outcome = Outcome.Void;
        } else {
            outcome = yesWon ? Outcome.Yes : Outcome.No;
        }
        emit Resolved(outcome, pot());
    }

    /// @notice Anyone may void a market the oracle left open.
    /// @custom:key ensures \old(outcome) == Outcome.Open && !(block.timestamp <= resolveBy) && outcome == Outcome.Void
    /// @custom:key ensures \forall address a; yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures totalYes == \old(totalYes) && totalNo == \old(totalNo) && paidOut == \old(paidOut)
    /// @custom:key ensures owner == \old(owner) && oracle == \old(oracle) && paused == \old(paused) && entered == \old(entered)
    function voidExpired() external inOutcome(Outcome.Open) {
        if (block.timestamp <= resolveBy) revert TooEarly(resolveBy);
        outcome = Outcome.Void;
        emit Resolved(Outcome.Void, pot());
    }

    /// @notice Burn the caller's winning shares for their part of the pot.
    /// @custom:key ensures !\old(entered) && !entered && outcome == \old(outcome) && \result > 0
    /// @custom:key ensures outcome == Outcome.Yes || outcome == Outcome.No
    /// @custom:key ensures outcome == Outcome.Yes -> yesShares[msg.sender] == 0 && noShares[msg.sender] == \old(noShares[msg.sender])
    /// @custom:key ensures outcome == Outcome.No -> noShares[msg.sender] == 0 && yesShares[msg.sender] == \old(yesShares[msg.sender])
    /// @custom:key ensures outcome == Outcome.Yes -> \result == (totalYes + totalNo) * \old(yesShares[msg.sender]) / totalYes
    /// @custom:key ensures outcome == Outcome.No -> \result == (totalYes + totalNo) * \old(noShares[msg.sender]) / totalNo
    /// @custom:key ensures paidOut == \old(paidOut) + \result && totalYes == \old(totalYes) && totalNo == \old(totalNo)
    /// @custom:key ensures \forall address a; a != msg.sender -> yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures owner == \old(owner) && oracle == \old(oracle) && paused == \old(paused)
    function redeem() external nonReentrant returns (uint256 payout) {
        payout = previewRedeem(msg.sender);
        if (payout == 0) revert NoShares();
        uint256 shares;
        if (outcome == Outcome.Yes) {
            shares = yesShares[msg.sender];
            yesShares[msg.sender] = 0;
        } else {
            shares = noShares[msg.sender];
            noShares[msg.sender] = 0;
        }
        paidOut += payout;
        emit Redeemed(msg.sender, shares, payout);
        (bool ok, ) = msg.sender.call{value: payout}("");
        if (!ok) revert TransferFailed();
    }

    /// @notice Take back both stakes from a void market.
    /// @custom:key ensures \old(outcome) == Outcome.Void && outcome == Outcome.Void && !\old(entered) && !entered
    /// @custom:key ensures amount > 0 && amount == \old(yesShares[msg.sender]) + \old(noShares[msg.sender])
    /// @custom:key ensures yesShares[msg.sender] == 0 && noShares[msg.sender] == 0
    /// @custom:key ensures paidOut == \old(paidOut) + amount && totalYes == \old(totalYes) && totalNo == \old(totalNo)
    /// @custom:key ensures \forall address a; a != msg.sender -> yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures owner == \old(owner) && oracle == \old(oracle) && paused == \old(paused)
    function refund() external nonReentrant inOutcome(Outcome.Void) returns (uint256 amount) {
        amount = yesShares[msg.sender] + noShares[msg.sender];
        if (amount == 0) revert NoShares();
        delete yesShares[msg.sender];
        delete noShares[msg.sender];
        paidOut += amount;
        emit Refunded(msg.sender, amount);
        (bool ok, ) = payable(msg.sender).call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    /// @custom:key ensures msg.sender == \old(owner) && newOracle != address(0) && oracle == newOracle
    /// @custom:key ensures outcome == \old(outcome) && outcome == Outcome.Open && owner == \old(owner)
    /// @custom:key ensures totalYes == \old(totalYes) && totalNo == \old(totalNo) && paidOut == \old(paidOut)
    /// @custom:key ensures \forall address a; yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures paused == \old(paused) && entered == \old(entered)
    function setOracle(address newOracle) external onlyOwner inOutcome(Outcome.Open) {
        if (newOracle == address(0)) revert ZeroAddress();
        emit OracleChanged(oracle, newOracle);
        oracle = newOracle;
    }

    /// @notice Stop or resume buying; settlement cannot be paused.
    /// @custom:key ensures msg.sender == \old(owner) && paused == paused_ && owner == \old(owner) && oracle == \old(oracle)
    /// @custom:key ensures outcome == \old(outcome) && totalYes == \old(totalYes) && totalNo == \old(totalNo) && paidOut == \old(paidOut)
    /// @custom:key ensures \forall address a; yesShares[a] == \old(yesShares[a]) && noShares[a] == \old(noShares[a])
    /// @custom:key ensures entered == \old(entered)
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @notice What `redeem` would pay `account` now.
    /// @custom:key ensures outcome == Outcome.Yes || outcome == Outcome.No
    /// @custom:key ensures outcome == Outcome.Yes -> \result == (totalYes + totalNo) * yesShares[account] / totalYes
    /// @custom:key ensures outcome == Outcome.No -> \result == (totalYes + totalNo) * noShares[account] / totalNo
    function previewRedeem(address account) public view returns (uint256) {
        if (outcome == Outcome.Yes) return pot() * yesShares[account] / totalYes;
        if (outcome == Outcome.No) return pot() * noShares[account] / totalNo;
        revert WrongOutcome(outcome);
    }

    /// @notice Everything ever staked.
    /// @custom:key ensures \result == totalYes + totalNo
    function pot() public view returns (uint256) {
        return totalYes + totalNo;
    }
}
