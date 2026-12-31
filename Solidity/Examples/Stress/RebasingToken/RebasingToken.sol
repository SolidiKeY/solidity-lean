// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.0;

contract RebasingToken {
    string public constant name = "Rebasing Token";
    string public constant symbol = "REB";
    uint8 public constant decimals = 18;
    uint256 public constant ONE = 1e18;

    address public owner;
    address public pendingOwner;
    bool public paused;
    uint256 public index = ONE;
    uint256 public totalShares;
    mapping(address => uint256) public sharesOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event TransferShares(address indexed from, address indexed to, uint256 shares);
    event Approval(address indexed holder, address indexed spender, uint256 value);
    event Rebase(uint256 oldIndex, uint256 newIndex);
    event OwnershipTransferStarted(address indexed from, address indexed to);
    event OwnershipTransferred(address indexed from, address indexed to);
    event PausedSet(bool paused);

    error NotOwner(address caller);
    error NotPendingOwner(address caller);
    error EnforcedPause();
    error ZeroAddress();
    error ZeroIndex();
    error InsufficientShares(address holder, uint256 held, uint256 needed);
    error InsufficientAllowance(address spender, uint256 allowed, uint256 needed);

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert EnforcedPause();
        _;
    }

    constructor(address initialOwner) {
        if (initialOwner == address(0)) revert ZeroAddress();
        owner = initialOwner;
        emit OwnershipTransferred(address(0), initialOwner);
    }

    function totalSupply() external view returns (uint256) {
        return totalShares * index / ONE;
    }

    function balanceOf(address account) external view returns (uint256) {
        return sharesOf[account] * index / ONE;
    }

    function toShares(uint256 amount) public view returns (uint256) {
        return amount * ONE / index;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        if (spender == address(0)) revert ZeroAddress();
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external whenNotPaused returns (bool) {
        _moveShares(msg.sender, to, toShares(amount));
        emit Transfer(msg.sender, to, amount);
        return true;
    }

    function transferShares(address to, uint256 shares) external whenNotPaused returns (bool) {
        _moveShares(msg.sender, to, shares);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external whenNotPaused returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) {
            if (allowed < amount) revert InsufficientAllowance(msg.sender, allowed, amount);
            unchecked {
                allowance[from][msg.sender] = allowed - amount;
            }
        }
        _moveShares(from, to, toShares(amount));
        emit Transfer(from, to, amount);
        return true;
    }

    function mint(address to, uint256 amount) external onlyOwner whenNotPaused returns (uint256) {
        if (to == address(0)) revert ZeroAddress();
        uint256 shares = toShares(amount);
        totalShares += shares;
        unchecked {
            // no overflow: the shares of one holder are at most totalShares
            sharesOf[to] += shares;
        }
        emit Transfer(address(0), to, amount);
        emit TransferShares(address(0), to, shares);
        return shares;
    }

    function burnShares(uint256 shares) external whenNotPaused {
        uint256 held = sharesOf[msg.sender];
        if (held < shares) revert InsufficientShares(msg.sender, held, shares);
        unchecked {
            sharesOf[msg.sender] = held - shares;
            // no underflow: shares <= held <= totalShares
            totalShares -= shares;
        }
        emit TransferShares(msg.sender, address(0), shares);
    }

    function rebase(uint256 newIndex) external onlyOwner {
        if (newIndex == 0) revert ZeroIndex();
        emit Rebase(index, newIndex);
        index = newIndex;
    }

    function setPaused(bool value) external onlyOwner {
        paused = value;
        emit PausedSet(value);
    }

    function transferOwnership(address newOwner) external onlyOwner {
        pendingOwner = newOwner;
        emit OwnershipTransferStarted(owner, newOwner);
    }

    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotPendingOwner(msg.sender);
        emit OwnershipTransferred(owner, msg.sender);
        owner = msg.sender;
        delete pendingOwner;
    }

    function _moveShares(address from, address to, uint256 shares) internal {
        if (to == address(0)) revert ZeroAddress();
        uint256 held = sharesOf[from];
        if (held < shares) revert InsufficientShares(from, held, shares);
        unchecked {
            // no overflow: the two holders' shares sum to at most totalShares
            sharesOf[from] = held - shares;
            sharesOf[to] += shares;
        }
        emit TransferShares(from, to, shares);
    }
}
