// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

/// @title VoteEscrow.sol with its three token calls written as try statements.
/// @custom:key invariant \forall address a; locks[a].end > block.timestamp -> locks[a].end - block.timestamp <= 126144000
contract VoteEscrowTry {
    struct Lock {
        uint256 amount;
        uint256 end;
    }

    uint256 public constant MAX_TIME = 4 * 365 days;

    IERC20 public immutable token;
    address public owner;
    bool public paused;
    bool private entered;
    uint256 public totalLocked;
    mapping(address => Lock) public locks;

    event Deposited(address indexed account, uint256 amount, uint256 end);
    event Extended(address indexed account, uint256 oldEnd, uint256 newEnd);
    event Withdrawn(address indexed account, uint256 amount);
    event PausedSet(bool paused);
    event OwnershipTransferred(address indexed oldOwner, address indexed newOwner);

    error NotOwner(address caller);
    error IsPaused();
    error Reentered();
    error ZeroAddress();
    error ZeroAmount();
    error LockExists();
    error NoLock();
    error LockExpired(uint256 end);
    error LockActive(uint256 end);
    error EndNotLater(uint256 end, uint256 newEnd);
    error EndTooFar(uint256 newEnd, uint256 maxEnd);
    error TransferFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert IsPaused();
        _;
    }

    modifier nonReentrant() {
        if (entered) revert Reentered();
        entered = true;
        _;
        entered = false;
    }

    /// @custom:key ensures owner == msg.sender && token == token_ && token_ != 0
    /// @custom:key ensures totalLocked == 0 && !paused && !entered
    /// @custom:key ensures \forall address a; locks[a].amount == 0 && locks[a].end == 0
    constructor(address token_) {
        if (token_ == address(0)) revert ZeroAddress();
        token = IERC20(token_);
        owner = msg.sender;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// @custom:key ensures amount > 0 && !\old(paused) && !\old(entered)
    /// @custom:key ensures \old(locks[msg.sender].amount) == 0
    /// @custom:key ensures end > block.timestamp && end <= block.timestamp + 126144000
    /// @custom:key ensures locks[msg.sender].amount == amount && locks[msg.sender].end == end
    /// @custom:key ensures totalLocked == \old(totalLocked) + amount
    /// @custom:key ensures \forall address a; a != msg.sender -> locks[a].amount == \old(locks[a].amount) && locks[a].end == \old(locks[a].end)
    /// @custom:key ensures owner == \old(owner) && token == \old(token) && paused == \old(paused) && !entered
    function createLock(uint256 amount, uint256 end) external nonReentrant whenNotPaused {
        if (amount == 0) revert ZeroAmount();
        if (locks[msg.sender].amount != 0) revert LockExists();
        _checkEnd(block.timestamp, end);
        locks[msg.sender] = Lock({amount: amount, end: end});
        totalLocked += amount;
        emit Deposited(msg.sender, amount, end);
        try token.transferFrom(msg.sender, address(this), amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch {
            revert TransferFailed();
        }
    }

    /// @custom:key ensures amount > 0 && !\old(paused) && !\old(entered)
    /// @custom:key ensures \old(locks[msg.sender].amount) > 0 && \old(locks[msg.sender].end) > block.timestamp
    /// @custom:key ensures locks[msg.sender].amount == \old(locks[msg.sender].amount) + amount
    /// @custom:key ensures totalLocked == \old(totalLocked) + amount
    /// @custom:key ensures \forall address a; locks[a].end == \old(locks[a].end)
    /// @custom:key ensures \forall address a; a != msg.sender -> locks[a].amount == \old(locks[a].amount)
    /// @custom:key ensures owner == \old(owner) && token == \old(token) && paused == \old(paused) && !entered
    function increaseAmount(uint256 amount) external nonReentrant whenNotPaused {
        if (amount == 0) revert ZeroAmount();
        Lock storage lock = locks[msg.sender];
        _checkActive(lock.amount, lock.end);
        lock.amount += amount;
        totalLocked += amount;
        emit Deposited(msg.sender, amount, lock.end);
        try token.transferFrom(msg.sender, address(this), amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch {
            revert TransferFailed();
        }
    }

    /// @custom:key ensures !\old(paused) && !\old(entered)
    /// @custom:key ensures \old(locks[msg.sender].amount) > 0 && \old(locks[msg.sender].end) > block.timestamp
    /// @custom:key ensures newEnd > \old(locks[msg.sender].end) && newEnd <= block.timestamp + 126144000
    /// @custom:key ensures locks[msg.sender].end == newEnd
    /// @custom:key ensures \forall address a; locks[a].amount == \old(locks[a].amount)
    /// @custom:key ensures \forall address a; a != msg.sender -> locks[a].end == \old(locks[a].end)
    /// @custom:key ensures totalLocked == \old(totalLocked) && owner == \old(owner) && token == \old(token) && paused == \old(paused) && !entered
    function extendLock(uint256 newEnd) external nonReentrant whenNotPaused {
        Lock storage lock = locks[msg.sender];
        uint256 oldEnd = lock.end;
        _checkActive(lock.amount, oldEnd);
        _checkEnd(oldEnd, newEnd);
        lock.end = newEnd;
        emit Extended(msg.sender, oldEnd, newEnd);
    }

    /// @custom:key requires locks[msg.sender].amount <= totalLocked
    /// @custom:key ensures !\old(entered)
    /// @custom:key ensures \old(locks[msg.sender].amount) > 0 && \old(locks[msg.sender].end) <= block.timestamp
    /// @custom:key ensures locks[msg.sender].amount == 0 && locks[msg.sender].end == 0
    /// @custom:key ensures totalLocked == \old(totalLocked) - \old(locks[msg.sender].amount)
    /// @custom:key ensures \forall address a; a != msg.sender -> locks[a].amount == \old(locks[a].amount) && locks[a].end == \old(locks[a].end)
    /// @custom:key ensures owner == \old(owner) && token == \old(token) && paused == \old(paused) && !entered
    function withdraw() external nonReentrant {
        Lock memory lock = locks[msg.sender];
        if (lock.amount == 0) revert NoLock();
        if (block.timestamp < lock.end) revert LockActive(lock.end);
        delete locks[msg.sender];
        unchecked {
            totalLocked -= lock.amount; // the sum of locks covers each lock
        }
        emit Withdrawn(msg.sender, lock.amount);
        try token.transfer(msg.sender, lock.amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch {
            revert TransferFailed();
        }
    }

    /// @custom:key ensures \result <= locks[account].amount
    /// @custom:key ensures locks[account].end <= block.timestamp -> \result == 0
    /// @custom:key ensures locks[account].end > block.timestamp -> \result == locks[account].amount * (locks[account].end - block.timestamp) / 126144000
    function votingPower(address account) external view returns (uint256) {
        return votingPowerAt(account, block.timestamp);
    }

    /// @custom:key ensures timestamp >= block.timestamp && \result <= locks[account].amount
    /// @custom:key ensures locks[account].end <= timestamp -> \result == 0
    /// @custom:key ensures locks[account].end > timestamp -> \result == locks[account].amount * (locks[account].end - timestamp) / 126144000
    function votingPowerAt(address account, uint256 timestamp) public view returns (uint256) {
        require(timestamp >= block.timestamp, "VoteEscrow: past time");
        Lock storage lock = locks[account];
        if (timestamp >= lock.end) return 0;
        uint256 remaining;
        unchecked {
            remaining = lock.end - timestamp;
        }
        return lock.amount * remaining / MAX_TIME;
    }

    /// @custom:key ensures msg.sender == \old(owner) && paused == paused_
    /// @custom:key ensures \forall address a; locks[a].amount == \old(locks[a].amount) && locks[a].end == \old(locks[a].end)
    /// @custom:key ensures totalLocked == \old(totalLocked) && owner == \old(owner) && token == \old(token) && entered == \old(entered)
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures msg.sender == \old(owner) && newOwner != 0 && owner == newOwner
    /// @custom:key ensures \forall address a; locks[a].amount == \old(locks[a].amount) && locks[a].end == \old(locks[a].end)
    /// @custom:key ensures totalLocked == \old(totalLocked) && paused == \old(paused) && token == \old(token) && entered == \old(entered)
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @custom:key ensures amount > 0 && end > block.timestamp
    function _checkActive(uint256 amount, uint256 end) private view {
        if (amount == 0) revert NoLock();
        if (end <= block.timestamp) revert LockExpired(end);
    }

    /// @custom:key ensures newEnd > after_ && newEnd <= block.timestamp + 126144000
    function _checkEnd(uint256 after_, uint256 newEnd) private view {
        if (newEnd <= after_) revert EndNotLater(after_, newEnd);
        uint256 maxEnd = block.timestamp + MAX_TIME;
        if (newEnd > maxEnd) revert EndTooFar(newEnd, maxEnd);
    }
}
