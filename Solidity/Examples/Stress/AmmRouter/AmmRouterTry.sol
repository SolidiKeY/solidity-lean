// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

interface IPair {
    function token0() external view returns (address);
    function getReserves() external view returns (uint256 reserve0, uint256 reserve1, uint256 updatedAt);
    function swap(uint256 amount0Out, uint256 amount1Out, address to) external;
}

/// Exact-input router over two constant-product pairs, tokenA -> tokenB -> tokenC.
/// The input goes from the caller to the first pair, the first pair pays the second,
/// the second pays the receiver. The deployer passes pairs of exactly these tokens.
contract AmmRouterTry {
    error Expired(uint256 deadline, uint256 timestamp);
    error InsufficientOutput(uint256 amountOut, uint256 amountOutMin);
    error InsufficientLiquidity();
    error NotOwner(address caller);
    error Paused();
    error Reentrancy();
    error TransferFailed(address token);
    error WrongPair(address pair);
    error ZeroAddress();
    error ZeroAmount();

    event Swapped(address indexed sender, address indexed to, uint256 amountIn, uint256 amountOut);
    event PausedSet(bool paused);
    event OwnershipTransferStarted(address indexed owner, address indexed pendingOwner);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event Swept(address indexed token, address indexed to, uint256 amount);

    uint256 private constant FEE_NUMERATOR = 997;
    uint256 private constant FEE_DENOMINATOR = 1000;

    address public immutable tokenA;
    address public immutable tokenC;
    IPair public immutable pairAB;
    IPair public immutable pairBC;
    bool public immutable aIsToken0;
    bool public immutable bIsToken0;

    address public owner;
    address public pendingOwner;
    bool public paused;
    bool private locked;
    uint256 public swapCount;

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier ensure(uint256 deadline) {
        if (block.timestamp > deadline) revert Expired(deadline, block.timestamp);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert Paused();
        _;
    }

    modifier nonReentrant() {
        if (locked) revert Reentrancy();
        locked = true;
        _;
        locked = false;
    }

    /// @custom:key ensures owner == msg.sender && pendingOwner == address(0)
    /// @custom:key ensures !paused && !locked && swapCount == 0
    /// @custom:key ensures tokenA == tokenA_ && tokenC == tokenC_
    constructor(address tokenA_, address tokenB_, address tokenC_, IPair pairAB_, IPair pairBC_) {
        if (tokenA_ == address(0) || tokenB_ == address(0) || tokenC_ == address(0)) revert ZeroAddress();
        if (address(pairAB_) == address(pairBC_)) revert WrongPair(address(pairBC_));
        tokenA = tokenA_;
        tokenC = tokenC_;
        pairAB = pairAB_;
        pairBC = pairBC_;
        try pairAB_.token0() returns (address token) { aIsToken0 = token == tokenA_; } catch { revert(); }
        try pairBC_.token0() returns (address token) { bIsToken0 = token == tokenB_; } catch { revert(); }
        owner = msg.sender;
    }

    /// @custom:key ensures amountIn > 0 && reserveIn > 0 && reserveOut > 0
    /// @custom:key ensures \result == amountIn * 997 * reserveOut / (reserveIn * 1000 + amountIn * 997)
    function getAmountOut(uint256 amountIn, uint256 reserveIn, uint256 reserveOut)
        public
        pure
        returns (uint256 amountOut)
    {
        if (amountIn == 0) revert ZeroAmount();
        if (reserveIn == 0 || reserveOut == 0) revert InsufficientLiquidity();
        uint256 amountInWithFee = amountIn * FEE_NUMERATOR;
        amountOut = (amountInWithFee * reserveOut) / (reserveIn * FEE_DENOMINATOR + amountInWithFee);
    }

    /// @custom:key ensures amountIn > 0
    function quoteExactInput(uint256 amountIn) public view returns (uint256 amountMid, uint256 amountOut) {
        (uint256 reserveA, uint256 reserveB) = _reserves(pairAB, aIsToken0);
        amountMid = getAmountOut(amountIn, reserveA, reserveB);
        (uint256 reserveB2, uint256 reserveC) = _reserves(pairBC, bIsToken0);
        amountOut = getAmountOut(amountMid, reserveB2, reserveC);
    }

    /// @custom:key ensures \result >= amountOutMin && amountIn > 0 && to != address(0)
    /// @custom:key ensures block.timestamp <= deadline && !\old(paused) && !\old(locked)
    /// @custom:key ensures !locked && !paused && owner == \old(owner) && pendingOwner == \old(pendingOwner)
    function swapExactTokensForTokens(uint256 amountIn, uint256 amountOutMin, address to, uint256 deadline)
        external
        ensure(deadline)
        whenNotPaused
        nonReentrant
        returns (uint256 amountOut)
    {
        if (to == address(0)) revert ZeroAddress();
        uint256 amountMid;
        (amountMid, amountOut) = quoteExactInput(amountIn);
        if (amountOut < amountOutMin) revert InsufficientOutput(amountOut, amountOutMin);

        _safeTransferFrom(tokenA, msg.sender, address(pairAB), amountIn);
        _swap(pairAB, aIsToken0, amountMid, address(pairBC));
        _swap(pairBC, bIsToken0, amountOut, to);

        unchecked {
            ++swapCount;
        }
        emit Swapped(msg.sender, to, amountIn, amountOut);
    }

    /// @custom:key ensures msg.sender == \old(owner) && paused == paused_
    /// @custom:key ensures owner == \old(owner) && pendingOwner == \old(pendingOwner) && swapCount == \old(swapCount)
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures msg.sender == \old(owner) && pendingOwner == newOwner && newOwner != address(0)
    /// @custom:key ensures owner == \old(owner) && paused == \old(paused) && swapCount == \old(swapCount)
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        pendingOwner = newOwner;
        emit OwnershipTransferStarted(owner, newOwner);
    }

    /// @custom:key ensures msg.sender == \old(pendingOwner) && owner == msg.sender && pendingOwner == address(0)
    /// @custom:key ensures paused == \old(paused) && swapCount == \old(swapCount)
    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotOwner(msg.sender);
        emit OwnershipTransferred(owner, msg.sender);
        owner = msg.sender;
        delete pendingOwner;
    }

    /// Pays out tokens the router holds: sent by mistake, or by a swap whose receiver is the router.
    /// @custom:key ensures msg.sender == \old(owner) && to != address(0)
    /// @custom:key ensures owner == \old(owner) && paused == \old(paused) && swapCount == \old(swapCount)
    function sweep(address token, address to) external onlyOwner nonReentrant returns (uint256 amount) {
        if (to == address(0)) revert ZeroAddress();
        try IERC20(token).balanceOf(address(this)) returns (uint256 held) { amount = held; } catch { revert(); }
        _safeTransfer(token, to, amount);
        emit Swept(token, to, amount);
    }

    function _reserves(IPair pair, bool forward) private view returns (uint256 reserveIn, uint256 reserveOut) {
        try pair.getReserves() returns (uint256 reserve0, uint256 reserve1, uint256) {
            (reserveIn, reserveOut) = forward ? (reserve0, reserve1) : (reserve1, reserve0);
        } catch { revert(); }
    }

    function _swap(IPair pair, bool forward, uint256 amountOut, address to) private {
        (uint256 amount0Out, uint256 amount1Out) = forward ? (uint256(0), amountOut) : (amountOut, uint256(0));
        pair.swap(amount0Out, amount1Out, to);
    }

    function _safeTransfer(address token, address to, uint256 amount) private {
        try IERC20(token).transfer(to, amount) returns (bool ok) {
            if (!ok) revert TransferFailed(token);
        } catch { revert(); }
    }

    function _safeTransferFrom(address token, address from, address to, uint256 amount) private {
        try IERC20(token).transferFrom(from, to, amount) returns (bool ok) {
            if (!ok) revert TransferFailed(token);
        } catch { revert(); }
    }
}
