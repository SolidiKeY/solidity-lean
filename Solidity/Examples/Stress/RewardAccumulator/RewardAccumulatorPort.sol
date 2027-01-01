// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// Splits a reward stream over staking pools by allocation points.
/// Each pool accumulates its reward per staked unit; a position stores the
/// part it is not entitled to (its reward debt).
contract RewardAccumulator {
    struct Pool {
        address stakeToken;
        uint256 allocPoint;
        uint256 lastRewardTime;
        uint256 accRewardPerShare;
        uint256 totalStaked;
    }

    struct Position {
        uint256 amount;
        uint256 rewardDebt;
    }

    uint256 private constant PRECISION = 1e12;

    IERC20 public immutable rewardToken;
    address public owner;
    address public pendingOwner;
    bool public paused;
    uint256 private _entered;

    uint256 public rewardPerSecond;
    uint256 public totalAllocPoint;
    uint256 public totalEmitted;
    uint256 public totalPaid;

    Pool[] public pools;
    mapping(uint256 => mapping(address => Position)) public positions;

    event OwnershipTransferStarted(address indexed from, address indexed to);
    event OwnershipTransferred(address indexed from, address indexed to);
    event PausedSet(bool paused);
    event RewardRateSet(uint256 rewardPerSecond);
    event PoolAdded(uint256 indexed pid, address indexed stakeToken, uint256 allocPoint);
    event PoolSet(uint256 indexed pid, uint256 allocPoint);
    event PoolUpdated(uint256 indexed pid, uint256 reward, uint256 accRewardPerShare);
    event Deposited(address indexed account, uint256 indexed pid, uint256 amount);
    event Withdrawn(address indexed account, uint256 indexed pid, uint256 amount);
    event Harvested(address indexed account, uint256 indexed pid, uint256 reward);
    event EmergencyWithdrawn(address indexed account, uint256 indexed pid, uint256 amount);

    error Unauthorized(address caller);
    error ZeroAddress();
    error EnforcedPause();
    error Reentrancy();
    error UnknownPool(uint256 pid);
    error InsufficientStake(uint256 staked, uint256 requested);
    error TransferFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert Unauthorized(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert EnforcedPause();
        _;
    }

    modifier nonReentrant() {
        if (_entered != 0) revert Reentrancy();
        _entered = 1;
        _;
        _entered = 0;
    }

    modifier poolExists(uint256 pid) {
        if (pid >= pools.length) revert UnknownPool(pid);
        _;
    }

    /// @custom:key ensures rewardToken_ != 0 && rewardToken == rewardToken_ && rewardPerSecond == rewardPerSecond_ && owner == msg.sender
    /// @custom:key ensures pendingOwner == 0 && !paused && totalAllocPoint == 0 && totalEmitted == 0 && totalPaid == 0 && pools.length == 0
    constructor(address rewardToken_, uint256 rewardPerSecond_) {
        if (rewardToken_ == address(0)) revert ZeroAddress();
        rewardToken = IERC20(rewardToken_);
        rewardPerSecond = rewardPerSecond_;
        owner = msg.sender;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// @custom:key ensures \old(owner) == msg.sender && owner == \old(owner) && pendingOwner == newOwner
    /// @custom:key ensures paused == \old(paused) && rewardPerSecond == \old(rewardPerSecond) && totalAllocPoint == \old(totalAllocPoint) && totalEmitted == \old(totalEmitted) && totalPaid == \old(totalPaid) && pools.length == \old(pools.length)
    function transferOwnership(address newOwner) external onlyOwner {
        pendingOwner = newOwner;
        emit OwnershipTransferStarted(owner, newOwner);
    }

    /// @custom:key ensures \old(pendingOwner) == msg.sender && owner == msg.sender && pendingOwner == 0
    /// @custom:key ensures paused == \old(paused) && rewardPerSecond == \old(rewardPerSecond) && totalAllocPoint == \old(totalAllocPoint) && totalEmitted == \old(totalEmitted) && totalPaid == \old(totalPaid) && pools.length == \old(pools.length)
    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert Unauthorized(msg.sender);
        emit OwnershipTransferred(owner, msg.sender);
        owner = msg.sender;
        delete pendingOwner;
    }

    /// @custom:key ensures \old(owner) == msg.sender && paused == paused_ && owner == \old(owner)
    /// @custom:key ensures pendingOwner == \old(pendingOwner) && rewardPerSecond == \old(rewardPerSecond) && totalAllocPoint == \old(totalAllocPoint) && totalEmitted == \old(totalEmitted) && totalPaid == \old(totalPaid) && pools.length == \old(pools.length)
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    function setRewardPerSecond(uint256 rewardPerSecond_) external onlyOwner {
        massUpdatePools();
        rewardPerSecond = rewardPerSecond_;
        emit RewardRateSet(rewardPerSecond_);
    }

    function addPool(address stakeToken, uint256 allocPoint) external onlyOwner {
        if (stakeToken == address(0)) revert ZeroAddress();
        massUpdatePools();
        totalAllocPoint += allocPoint;
        pools.push(Pool({
            stakeToken: stakeToken,
            allocPoint: allocPoint,
            lastRewardTime: block.timestamp,
            accRewardPerShare: 0,
            totalStaked: 0
        }));
        emit PoolAdded(pools.length - 1, stakeToken, allocPoint);
    }

    function setPool(uint256 pid, uint256 allocPoint) external onlyOwner poolExists(pid) {
        massUpdatePools();
        totalAllocPoint = totalAllocPoint - pools[pid].allocPoint + allocPoint;
        pools[pid].allocPoint = allocPoint;
        emit PoolSet(pid, allocPoint);
    }

    /// @custom:key ensures \result == pools.length
    function poolCount() external view returns (uint256) {
        return pools.length;
    }

    function pendingReward(uint256 pid, address account)
        external
        view
        poolExists(pid)
        returns (uint256)
    {
        Pool storage pool = pools[pid];
        Position storage position = positions[pid][account];
        uint256 acc = pool.accRewardPerShare;
        if (block.timestamp > pool.lastRewardTime && pool.totalStaked != 0) {
            acc += _poolReward(pool) * PRECISION / pool.totalStaked;
        }
        return position.amount * acc / PRECISION - position.rewardDebt;
    }

    function massUpdatePools() public {
        uint256 length = pools.length;
        for (uint256 pid = 0; pid < length;) {
            updatePool(pid);
            unchecked { ++pid; }
        }
    }

    function updatePool(uint256 pid) public poolExists(pid) {
        Pool storage pool = pools[pid];
        if (block.timestamp <= pool.lastRewardTime) return;
        if (pool.totalStaked != 0 && pool.allocPoint != 0) {
            uint256 reward = _poolReward(pool);
            totalEmitted += reward;
            pool.accRewardPerShare += reward * PRECISION / pool.totalStaked;
            emit PoolUpdated(pid, reward, pool.accRewardPerShare);
        }
        pool.lastRewardTime = block.timestamp;
    }

    function deposit(uint256 pid, uint256 amount) external whenNotPaused nonReentrant {
        updatePool(pid);
        Pool storage pool = pools[pid];
        Position storage position = positions[pid][msg.sender];
        uint256 reward = _settle(position, pool.accRewardPerShare);
        position.amount += amount;
        pool.totalStaked += amount;
        position.rewardDebt = position.amount * pool.accRewardPerShare / PRECISION;
        _payReward(pid, reward);
        try IERC20(pool.stakeToken).transferFrom(msg.sender, address(this), amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch { revert TransferFailed(); }
        emit Deposited(msg.sender, pid, amount);
    }

    function withdraw(uint256 pid, uint256 amount) external nonReentrant {
        updatePool(pid);
        Pool storage pool = pools[pid];
        Position storage position = positions[pid][msg.sender];
        uint256 staked = position.amount;
        if (staked < amount) revert InsufficientStake(staked, amount);
        uint256 reward = _settle(position, pool.accRewardPerShare);
        unchecked { position.amount = staked - amount; }
        pool.totalStaked -= amount;
        position.rewardDebt = position.amount * pool.accRewardPerShare / PRECISION;
        _payReward(pid, reward);
        try IERC20(pool.stakeToken).transfer(msg.sender, amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch { revert TransferFailed(); }
        emit Withdrawn(msg.sender, pid, amount);
    }

    function harvest(uint256 pid) external nonReentrant {
        updatePool(pid);
        Position storage position = positions[pid][msg.sender];
        uint256 acc = pools[pid].accRewardPerShare;
        uint256 reward = _settle(position, acc);
        position.rewardDebt = position.amount * acc / PRECISION;
        _payReward(pid, reward);
    }

    /// @custom:key ensures pid < pools.length
    /// @custom:key ensures positions[pid][msg.sender].amount == 0 && positions[pid][msg.sender].rewardDebt == 0
    /// @custom:key ensures pools[pid].totalStaked == \old(pools[pid].totalStaked) - \old(positions[pid][msg.sender].amount)
    /// @custom:key ensures totalPaid == \old(totalPaid) && totalEmitted == \old(totalEmitted)
    /// @custom:key ensures \old(_entered) == 0 && _entered == 0 && owner == \old(owner) && pools.length == \old(pools.length) && pools[pid].accRewardPerShare == \old(pools[pid].accRewardPerShare) && pools[pid].lastRewardTime == \old(pools[pid].lastRewardTime) && pools[pid].allocPoint == \old(pools[pid].allocPoint)
    function emergencyWithdraw(uint256 pid) external nonReentrant poolExists(pid) {
        Pool storage pool = pools[pid];
        uint256 amount = positions[pid][msg.sender].amount;
        delete positions[pid][msg.sender];
        pool.totalStaked -= amount;
        try IERC20(pool.stakeToken).transfer(msg.sender, amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch { revert TransferFailed(); }
        emit EmergencyWithdrawn(msg.sender, pid, amount);
    }

    function _poolReward(Pool storage pool) private view returns (uint256) {
        if (totalAllocPoint == 0) return 0;
        uint256 elapsed = block.timestamp - pool.lastRewardTime;
        return elapsed * rewardPerSecond * pool.allocPoint / totalAllocPoint;
    }

    function _settle(Position storage position, uint256 acc) private view returns (uint256) {
        return position.amount * acc / PRECISION - position.rewardDebt;
    }

    function _payReward(uint256 pid, uint256 reward) private {
        if (reward == 0) return;
        totalPaid += reward;
        try rewardToken.transfer(msg.sender, reward) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch { revert TransferFailed(); }
        emit Harvested(msg.sender, pid, reward);
    }
}
