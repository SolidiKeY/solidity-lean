// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IPriceOracle {
    /// The price of 1 ETH in stable tokens, 18 decimals, and when it was set.
    function latestPrice() external view returns (uint256 price, uint256 updatedAt);
}

interface IStableToken {
    function mint(address to, uint256 amount) external;
    function burnFrom(address from, uint256 amount) external;
}

/// Collateralized debt positions: ETH is locked, a stable token is minted against it.
contract CdpVaultTry {
    struct Position {
        uint256 collateral;
        uint256 debt;
    }

    uint256 public constant MAX_PRICE_AGE = 1 hours;
    uint256 public constant MIN_DEBT = 100e18;
    uint256 public constant LIQUIDATION_BONUS = 1.1e18;

    IPriceOracle public immutable oracle;
    IStableToken public immutable stable;
    /// Collateral value over debt a position must keep, 18 decimals.
    uint256 public immutable minRatio;

    address public owner;
    address public pendingOwner;
    bool public paused;
    bool private entered;
    uint256 public debtCeiling;
    uint256 public totalCollateral;
    uint256 public totalDebt;
    /// The last price the oracle reported to a call that used one.
    uint256 public lastPrice;
    mapping(address => Position) public positions;

    event Deposited(address indexed account, uint256 amount);
    event Withdrawn(address indexed account, uint256 amount);
    event Minted(address indexed account, uint256 amount);
    event Repaid(address indexed account, uint256 amount);
    event Liquidated(address indexed account, address indexed liquidator, uint256 debt, uint256 seized);
    event PriceUpdated(uint256 price);
    event PausedSet(bool paused);
    event DebtCeilingSet(uint256 ceiling);
    event OwnershipTransferred(address indexed from, address indexed to);

    error ZeroAddress();
    error ZeroAmount();
    error BadRatio(uint256 ratio);
    error NotOwner(address caller);
    error Paused();
    error Reentered();
    error BadPrice(uint256 price, uint256 updatedAt);
    error InsufficientCollateral(uint256 held, uint256 wanted);
    error ExcessRepayment(uint256 debt, uint256 amount);
    error DebtTooSmall(uint256 debt);
    error CeilingExceeded(uint256 total, uint256 ceiling);
    error Undercollateralized(uint256 collateral, uint256 debt, uint256 price);
    error NotLiquidatable(address account);
    error EtherTransferFailed();
    error OracleCallFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert Paused();
        _;
    }

    modifier nonReentrant() {
        if (entered) revert Reentered();
        entered = true;
        _;
        entered = false;
    }

    /// @custom:key ensures oracle == oracle_ && stable == stable_ && minRatio == minRatio_ && debtCeiling == debtCeiling_
    /// @custom:key ensures oracle != address(0) && stable != address(0) && minRatio > 1100000000000000000
    /// @custom:key ensures owner == msg.sender && !paused && !entered && totalDebt == 0 && totalCollateral == 0
    /// @custom:key ensures \forall address a; positions[a].debt == 0 && positions[a].collateral == 0
    constructor(address oracle_, address stable_, uint256 minRatio_, uint256 debtCeiling_) {
        if (oracle_ == address(0) || stable_ == address(0)) revert ZeroAddress();
        if (minRatio_ <= LIQUIDATION_BONUS) revert BadRatio(minRatio_);
        oracle = IPriceOracle(oracle_);
        stable = IStableToken(stable_);
        minRatio = minRatio_;
        debtCeiling = debtCeiling_;
        owner = msg.sender;
    }

    /// @custom:key ensures msg.sender == owner && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures msg.sender == owner && debtCeiling == ceiling
    /// @custom:key assignable debtCeiling
    function setDebtCeiling(uint256 ceiling) external onlyOwner {
        debtCeiling = ceiling;
        emit DebtCeilingSet(ceiling);
    }

    /// @custom:key ensures msg.sender == owner && pendingOwner == next
    /// @custom:key assignable pendingOwner
    function transferOwnership(address next) external onlyOwner {
        pendingOwner = next;
    }

    /// @custom:key ensures msg.sender == \old(pendingOwner) && owner == msg.sender && pendingOwner == address(0)
    /// @custom:key assignable owner, pendingOwner
    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotOwner(msg.sender);
        emit OwnershipTransferred(owner, msg.sender);
        owner = msg.sender;
        pendingOwner = address(0);
    }

    /// Lock ETH in the caller's position.
    /// @custom:key ensures msg.value > 0 && !\old(paused) && !\old(entered)
    /// @custom:key ensures positions[msg.sender].collateral == \old(positions[msg.sender].collateral) + msg.value
    /// @custom:key ensures totalCollateral == \old(totalCollateral) + msg.value
    /// @custom:key assignable positions[msg.sender].collateral, totalCollateral
    function deposit() external payable nonReentrant whenNotPaused {
        if (msg.value == 0) revert ZeroAmount();
        positions[msg.sender].collateral += msg.value;
        totalCollateral += msg.value;
        emit Deposited(msg.sender, msg.value);
    }

    /// Take ETH out; what stays must still cover the debt at the ratio.
    /// @custom:key ensures amount > 0 && amount <= \old(positions[msg.sender].collateral) && !\old(entered)
    /// @custom:key ensures positions[msg.sender].collateral == \old(positions[msg.sender].collateral) - amount
    /// @custom:key ensures totalCollateral == \old(totalCollateral) - amount
    /// @custom:key ensures positions[msg.sender].debt == 0 || positions[msg.sender].collateral * lastPrice >= positions[msg.sender].debt * minRatio
    /// @custom:key assignable positions[msg.sender].collateral, totalCollateral, lastPrice
    function withdraw(uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        Position storage position = positions[msg.sender];
        uint256 held = position.collateral;
        if (held < amount) revert InsufficientCollateral(held, amount);
        unchecked {
            position.collateral = held - amount;
        }
        totalCollateral -= amount;
        if (position.debt != 0) {
            uint256 price = _fetchPrice();
            _requireSafe(position.collateral, position.debt, price);
        }
        _sendEther(msg.sender, amount);
        emit Withdrawn(msg.sender, amount);
    }

    /// Mint stable tokens to the caller against the caller's collateral.
    /// @custom:key ensures amount > 0 && !\old(paused) && !\old(entered)
    /// @custom:key ensures positions[msg.sender].debt == \old(positions[msg.sender].debt) + amount && positions[msg.sender].debt >= 100000000000000000000
    /// @custom:key ensures totalDebt == \old(totalDebt) + amount && totalDebt <= debtCeiling
    /// @custom:key ensures positions[msg.sender].collateral * lastPrice >= positions[msg.sender].debt * minRatio && lastPrice > 0
    /// @custom:key assignable positions[msg.sender].debt, totalDebt, lastPrice
    function mint(uint256 amount) external nonReentrant whenNotPaused {
        if (amount == 0) revert ZeroAmount();
        Position storage position = positions[msg.sender];
        uint256 debt = position.debt + amount;
        uint256 total = totalDebt + amount;
        if (debt < MIN_DEBT) revert DebtTooSmall(debt);
        if (total > debtCeiling) revert CeilingExceeded(total, debtCeiling);
        uint256 price = _fetchPrice();
        _requireSafe(position.collateral, debt, price);
        position.debt = debt;
        totalDebt = total;
        stable.mint(msg.sender, amount);
        emit Minted(msg.sender, amount);
    }

    /// Burn the caller's stable tokens against the caller's debt.
    /// @custom:key ensures amount > 0 && amount <= \old(positions[msg.sender].debt) && !\old(entered)
    /// @custom:key ensures positions[msg.sender].debt == \old(positions[msg.sender].debt) - amount && totalDebt == \old(totalDebt) - amount
    /// @custom:key ensures positions[msg.sender].debt == 0 || positions[msg.sender].debt >= 100000000000000000000
    /// @custom:key assignable positions[msg.sender].debt, totalDebt
    function repay(uint256 amount) external nonReentrant {
        if (amount == 0) revert ZeroAmount();
        Position storage position = positions[msg.sender];
        uint256 debt = position.debt;
        if (debt < amount) revert ExcessRepayment(debt, amount);
        unchecked {
            debt -= amount;
        }
        if (debt != 0 && debt < MIN_DEBT) revert DebtTooSmall(debt);
        position.debt = debt;
        totalDebt -= amount;
        stable.burnFrom(msg.sender, amount);
        emit Repaid(msg.sender, amount);
    }

    /// Repay all debt of a position below the ratio, for its value in ETH plus the bonus.
    /// @custom:key ensures !\old(entered) && \old(positions[account].debt) > 0
    /// @custom:key ensures \old(positions[account].collateral) * lastPrice < \old(positions[account].debt) * minRatio
    /// @custom:key ensures positions[account].debt == 0 && positions[account].collateral == \old(positions[account].collateral) - \result
    /// @custom:key ensures \result <= \old(positions[account].collateral) && \result <= \old(positions[account].debt) * 1100000000000000000 / lastPrice
    /// @custom:key ensures totalDebt == \old(totalDebt) - \old(positions[account].debt) && totalCollateral == \old(totalCollateral) - \result
    /// @custom:key assignable positions[account], totalDebt, totalCollateral, lastPrice
    function liquidate(address account) external nonReentrant returns (uint256 seized) {
        Position storage position = positions[account];
        uint256 debt = position.debt;
        uint256 held = position.collateral;
        uint256 price = _fetchPrice();
        if (debt == 0 || _isSafe(held, debt, price)) revert NotLiquidatable(account);
        seized = debt * LIQUIDATION_BONUS / price;
        if (seized > held) seized = held;
        position.debt = 0;
        unchecked {
            position.collateral = held - seized;
        }
        totalDebt -= debt;
        totalCollateral -= seized;
        stable.burnFrom(msg.sender, debt);
        _sendEther(msg.sender, seized);
        emit Liquidated(account, msg.sender, debt, seized);
    }

    /// Whether a position is below the ratio at the oracle's price, however old that price is.
    /// @custom:key ensures positions[account].debt == 0 -> \result == false
    /// @custom:key assignable \nothing
    function isLiquidatable(address account) external view returns (bool) {
        Position storage position = positions[account];
        try oracle.latestPrice() returns (uint256 price, uint256) {
            return position.debt != 0 && !_isSafe(position.collateral, position.debt, price);
        } catch {
            revert OracleCallFailed();
        }
    }

    /// @custom:key ensures \result == (collateral * price >= debt * minRatio)
    function _isSafe(uint256 collateral, uint256 debt, uint256 price) internal view returns (bool) {
        return collateral * price >= debt * minRatio;
    }

    function _requireSafe(uint256 collateral, uint256 debt, uint256 price) internal view {
        if (!_isSafe(collateral, debt, price)) revert Undercollateralized(collateral, debt, price);
    }

    function _fetchPrice() internal returns (uint256 price) {
        try oracle.latestPrice() returns (uint256 reported, uint256 updatedAt) {
            if (reported == 0 || updatedAt > block.timestamp || block.timestamp - updatedAt > MAX_PRICE_AGE) {
                revert BadPrice(reported, updatedAt);
            }
            price = reported;
        } catch {
            revert OracleCallFailed();
        }
        lastPrice = price;
        emit PriceUpdated(price);
    }

    function _sendEther(address to, uint256 amount) internal {
        (bool ok, ) = to.call{value: amount}("");
        if (!ok) revert EtherTransferFailed();
    }
}
