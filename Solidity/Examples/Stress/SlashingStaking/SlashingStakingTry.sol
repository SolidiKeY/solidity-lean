// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// Staking with an unbonding queue. A slash takes the same fraction, each cut rounded
/// down, of an account's active stake and of every entry it still has in the queue.
contract SlashingStakingTry {
    struct Unbonding {
        uint256 amount;
        uint256 releaseTime;
    }

    uint256 public constant BPS = 10000;

    IERC20 public immutable token;
    uint256 public immutable unbondingPeriod;

    address public owner;
    address public slasher;
    address public treasury;
    bool public paused;
    uint256 private _status;

    /// Active stake, stake in the queues, and slashed tokens not yet swept.
    uint256 public totalStaked;
    uint256 public totalUnbonding;
    uint256 public totalSlashed;

    mapping(address => uint256) public stakeOf;
    mapping(address => Unbonding[]) private _queue;
    mapping(address => uint256) private _head;

    event Staked(address indexed account, uint256 amount);
    event UnbondingStarted(address indexed account, uint256 amount, uint256 releaseTime);
    event Withdrawn(address indexed account, uint256 amount);
    event Slashed(address indexed account, uint256 fromStake, uint256 fromQueue);
    event Swept(address indexed treasury, uint256 amount);
    event SlasherChanged(address indexed previous, address indexed current);
    event PausedSet(bool paused);

    error NotOwner(address caller);
    error NotSlasher(address caller);
    error EnforcedPause();
    error Reentrancy();
    error ZeroAmount();
    error ZeroAddress();
    error InvalidFraction(uint256 bps);
    error InsufficientStake(uint256 available, uint256 wanted);
    error NothingToWithdraw();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier onlySlasher() {
        if (msg.sender != slasher) revert NotSlasher(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert EnforcedPause();
        _;
    }

    modifier nonReentrant() {
        if (_status == 2) revert Reentrancy();
        _status = 2;
        _;
        _status = 1;
    }

    /// @custom:key ensures owner == msg.sender && slasher == slasher_ && treasury == treasury_ && !paused
    /// @custom:key ensures slasher_ != address(0) && treasury_ != address(0)
    /// @custom:key ensures unbondingPeriod == unbondingPeriod_
    /// @custom:key ensures totalStaked == 0 && totalUnbonding == 0 && totalSlashed == 0
    constructor(IERC20 token_, address slasher_, address treasury_, uint256 unbondingPeriod_) {
        if (slasher_ == address(0) || treasury_ == address(0)) revert ZeroAddress();
        token = token_;
        owner = msg.sender;
        slasher = slasher_;
        treasury = treasury_;
        unbondingPeriod = unbondingPeriod_;
        _status = 1;
    }

    /// @custom:key ensures amount > 0 && !paused && \old(_status) != 2 && _status == 1
    /// @custom:key ensures stakeOf[msg.sender] == \old(stakeOf[msg.sender]) + amount
    /// @custom:key ensures \forall address a; a != msg.sender -> stakeOf[a] == \old(stakeOf[a])
    /// @custom:key ensures totalStaked == \old(totalStaked) + amount
    /// @custom:key ensures totalUnbonding == \old(totalUnbonding) && totalSlashed == \old(totalSlashed)
    function stake(uint256 amount) external nonReentrant whenNotPaused {
        if (amount == 0) revert ZeroAmount();
        stakeOf[msg.sender] += amount;
        totalStaked += amount;
        emit Staked(msg.sender, amount);
        try token.transferFrom(msg.sender, address(this), amount) returns (bool ok) {
            require(ok);
        } catch {
            revert();
        }
    }

    /// @custom:key ensures amount > 0 && amount <= \old(stakeOf[msg.sender])
    /// @custom:key ensures stakeOf[msg.sender] == \old(stakeOf[msg.sender]) - amount
    /// @custom:key ensures \forall address a; a != msg.sender -> stakeOf[a] == \old(stakeOf[a])
    /// @custom:key ensures totalStaked == \old(totalStaked) - amount
    /// @custom:key ensures totalUnbonding == \old(totalUnbonding) + amount && totalSlashed == \old(totalSlashed)
    /// @custom:key ensures _queue[msg.sender].length == \old(_queue[msg.sender].length) + 1
    /// @custom:key ensures _queue[msg.sender][_queue[msg.sender].length - 1].amount == amount
    /// @custom:key ensures _queue[msg.sender][_queue[msg.sender].length - 1].releaseTime == block.timestamp + unbondingPeriod
    function unstake(uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        uint256 available = stakeOf[msg.sender];
        if (available < amount) revert InsufficientStake(available, amount);
        unchecked {
            stakeOf[msg.sender] = available - amount;
        }
        totalStaked -= amount;
        totalUnbonding += amount;
        uint256 releaseTime = block.timestamp + unbondingPeriod;
        _queue[msg.sender].push(Unbonding({amount: amount, releaseTime: releaseTime}));
        emit UnbondingStarted(msg.sender, amount, releaseTime);
    }

    /// @custom:key ensures \result > 0 && totalUnbonding == \old(totalUnbonding) - \result
    /// @custom:key ensures totalStaked == \old(totalStaked) && totalSlashed == \old(totalSlashed)
    /// @custom:key ensures _head[msg.sender] >= \old(_head[msg.sender])
    /// @custom:key ensures \forall address a; stakeOf[a] == \old(stakeOf[a])
    /// @custom:key ensures \forall address a; a != msg.sender -> _head[a] == \old(_head[a])
    function withdraw() external nonReentrant returns (uint256 amount) {
        Unbonding[] storage queue = _queue[msg.sender];
        uint256 i = _head[msg.sender];
        uint256 end = queue.length;
        /// @custom:key invariant i >= _head[msg.sender]
        /// @custom:key decreases end - i
        while (i < end && queue[i].releaseTime <= block.timestamp) {
            amount += queue[i].amount;
            delete queue[i];
            unchecked {
                ++i;
            }
        }
        if (amount == 0) revert NothingToWithdraw();
        _head[msg.sender] = i;
        totalUnbonding -= amount;
        emit Withdrawn(msg.sender, amount);
        try token.transfer(msg.sender, amount) returns (bool ok) {
            require(ok);
        } catch {
            revert();
        }
    }

    /// @custom:key ensures \old(slasher) == msg.sender && 0 < bps && bps <= 10000
    /// @custom:key ensures fromStake == \old(stakeOf[account]) * bps / 10000
    /// @custom:key ensures stakeOf[account] == \old(stakeOf[account]) - fromStake
    /// @custom:key ensures \forall address a; a != account -> stakeOf[a] == \old(stakeOf[a])
    /// @custom:key ensures totalStaked == \old(totalStaked) - fromStake
    /// @custom:key ensures totalUnbonding == \old(totalUnbonding) - fromQueue
    /// @custom:key ensures totalSlashed == \old(totalSlashed) + fromStake + fromQueue
    /// @custom:key ensures _queue[account].length == \old(_queue[account].length)
    /// @custom:key ensures \forall uint256 j; \old(_head[account]) <= j && j < _queue[account].length -> _queue[account][j].amount == \old(_queue[account][j].amount) - \old(_queue[account][j].amount) * bps / 10000
    function slash(address account, uint256 bps)
        external
        onlySlasher
        nonReentrant
        returns (uint256 fromStake, uint256 fromQueue)
    {
        if (bps == 0 || bps > BPS) revert InvalidFraction(bps);
        fromStake = (stakeOf[account] * bps) / BPS;
        stakeOf[account] -= fromStake;
        Unbonding[] storage queue = _queue[account];
        uint256 end = queue.length;
        /// @custom:key invariant _head[account] <= i && queue.length == end
        /// @custom:key decreases end - i
        for (uint256 i = _head[account]; i < end; ++i) {
            uint256 cut = (queue[i].amount * bps) / BPS;
            queue[i].amount -= cut;
            fromQueue += cut;
        }
        totalStaked -= fromStake;
        totalUnbonding -= fromQueue;
        totalSlashed += fromStake + fromQueue;
        emit Slashed(account, fromStake, fromQueue);
    }

    /// @custom:key ensures \old(owner) == msg.sender && \result == \old(totalSlashed) && totalSlashed == 0
    /// @custom:key ensures totalStaked == \old(totalStaked) && totalUnbonding == \old(totalUnbonding)
    function sweepSlashed() external onlyOwner nonReentrant returns (uint256 amount) {
        amount = totalSlashed;
        if (amount == 0) revert ZeroAmount();
        totalSlashed = 0;
        emit Swept(treasury, amount);
        try token.transfer(treasury, amount) returns (bool ok) {
            require(ok);
        } catch {
            revert();
        }
    }

    /// @custom:key ensures \old(owner) == msg.sender && slasher == newSlasher && newSlasher != address(0)
    /// @custom:key assignable slasher
    function setSlasher(address newSlasher) external onlyOwner {
        if (newSlasher == address(0)) revert ZeroAddress();
        emit SlasherChanged(slasher, newSlasher);
        slasher = newSlasher;
    }

    /// @custom:key ensures \old(owner) == msg.sender && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures \result == _queue[account].length - _head[account]
    /// @custom:key assignable \nothing
    function pendingEntries(address account) external view returns (uint256) {
        return _queue[account].length - _head[account];
    }

    /// @custom:key ensures amount == _queue[account][index].amount && releaseTime == _queue[account][index].releaseTime
    /// @custom:key assignable \nothing
    function unbondingAt(address account, uint256 index)
        external
        view
        returns (uint256 amount, uint256 releaseTime)
    {
        Unbonding storage entry = _queue[account][index];
        return (entry.amount, entry.releaseTime);
    }
}
