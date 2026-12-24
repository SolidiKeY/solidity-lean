// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// @title Single-asset lending pool: deposits earn shares, loans accrue by an index.
contract LendingPool {
    struct Loan {
        uint256 principal;
        uint256 index;
    }

    uint256 private constant WAD = 1e18;

    IERC20 public immutable asset;
    address public owner;
    bool public paused;
    bool private locked;

    uint256 public ratePerSecond;
    uint256 public reserveFactor;
    uint256 public collateralFactor;
    uint256 public liquidationBonus;

    uint256 public cash;
    uint256 public totalBorrows;
    uint256 public reserves;
    uint256 public borrowIndex;
    uint256 public lastAccrual;
    uint256 public totalShares;
    mapping(address => uint256) public sharesOf;
    mapping(address => Loan) public loans;

    event Accrued(uint256 interest, uint256 borrowIndex);
    event Deposited(address indexed account, uint256 assets, uint256 shares);
    event Withdrawn(address indexed account, uint256 assets, uint256 shares);
    event Borrowed(address indexed account, uint256 amount);
    event Repaid(address indexed account, uint256 amount);
    event Liquidated(address indexed liquidator, address indexed borrower, uint256 amount, uint256 seized);
    event ParametersSet(uint256 ratePerSecond, uint256 reserveFactor, uint256 collateralFactor, uint256 bonus);
    event PausedSet(bool paused);
    event OwnershipTransferred(address indexed from, address indexed to);
    event ReservesCollected(address indexed to, uint256 amount);

    error NotOwner(address caller);
    error Paused();
    error Reentrancy();
    error ZeroAddress();
    error InvalidAmount();
    error InvalidParameter();
    error InsufficientCash(uint256 available, uint256 requested);
    error UnhealthyPosition(address account);
    error HealthyPosition(address account);
    error TransferFailed();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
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

    constructor(address asset_, uint256 rate, uint256 reserveShare, uint256 factor, uint256 bonus) {
        if (asset_ == address(0)) revert ZeroAddress();
        if (reserveShare > WAD || factor > WAD || bonus > WAD) revert InvalidParameter();
        asset = IERC20(asset_);
        owner = msg.sender;
        ratePerSecond = rate;
        reserveFactor = reserveShare;
        collateralFactor = factor;
        liquidationBonus = bonus;
        borrowIndex = WAD;
        lastAccrual = block.timestamp;
    }

    function totalAssets() public view returns (uint256) {
        return cash + totalBorrows - reserves;
    }

    function convertToShares(uint256 assets) public view returns (uint256) {
        return assets * (totalShares + 1) / (totalAssets() + 1);
    }

    function convertToAssets(uint256 shares) public view returns (uint256) {
        return shares * (totalAssets() + 1) / (totalShares + 1);
    }

    function debtOf(address account) public view returns (uint256) {
        Loan storage loan = loans[account];
        if (loan.principal == 0) return 0;
        return loan.principal * borrowIndex / loan.index;
    }

    function isHealthy(address account) public view returns (bool) {
        return debtOf(account) * WAD <= convertToAssets(sharesOf[account]) * collateralFactor;
    }

    function accrue() public {
        uint256 elapsed = block.timestamp - lastAccrual;
        if (elapsed == 0) return;
        uint256 growth = ratePerSecond * elapsed;
        uint256 interest = totalBorrows * growth / WAD;
        lastAccrual = block.timestamp;
        totalBorrows += interest;
        reserves += interest * reserveFactor / WAD;
        borrowIndex += borrowIndex * growth / WAD;
        emit Accrued(interest, borrowIndex);
    }

    function deposit(uint256 assets) external nonReentrant whenNotPaused returns (uint256 shares) {
        accrue();
        shares = convertToShares(assets);
        if (shares == 0) revert InvalidAmount();
        cash += assets;
        totalShares += shares;
        unchecked {
            sharesOf[msg.sender] += shares;
        }
        _pull(assets);
        emit Deposited(msg.sender, assets, shares);
    }

    function withdraw(uint256 shares) external nonReentrant returns (uint256 assets) {
        accrue();
        assets = convertToAssets(shares);
        if (assets == 0) revert InvalidAmount();
        if (assets > cash) revert InsufficientCash(cash, assets);
        sharesOf[msg.sender] -= shares;
        totalShares -= shares;
        unchecked {
            cash -= assets;
        }
        if (!isHealthy(msg.sender)) revert UnhealthyPosition(msg.sender);
        _push(assets);
        emit Withdrawn(msg.sender, assets, shares);
    }

    function borrow(uint256 amount) external nonReentrant whenNotPaused {
        accrue();
        if (amount == 0) revert InvalidAmount();
        if (amount > cash) revert InsufficientCash(cash, amount);
        loans[msg.sender] = Loan({principal: debtOf(msg.sender) + amount, index: borrowIndex});
        totalBorrows += amount;
        unchecked {
            cash -= amount;
        }
        if (!isHealthy(msg.sender)) revert UnhealthyPosition(msg.sender);
        _push(amount);
        emit Borrowed(msg.sender, amount);
    }

    function repay(uint256 amount) external nonReentrant {
        accrue();
        _repay(msg.sender, amount);
        _pull(amount);
        emit Repaid(msg.sender, amount);
    }

    function liquidate(address borrower, uint256 amount) external nonReentrant whenNotPaused returns (uint256 seized) {
        accrue();
        if (isHealthy(borrower)) revert HealthyPosition(borrower);
        seized = convertToShares(amount * (WAD + liquidationBonus) / WAD);
        _repay(borrower, amount);
        sharesOf[borrower] -= seized;
        unchecked {
            sharesOf[msg.sender] += seized;
        }
        _pull(amount);
        emit Liquidated(msg.sender, borrower, amount, seized);
    }

    function setParameters(uint256 rate, uint256 reserveShare, uint256 factor, uint256 bonus) external onlyOwner {
        if (reserveShare > WAD || factor > WAD || bonus > WAD) revert InvalidParameter();
        accrue();
        ratePerSecond = rate;
        reserveFactor = reserveShare;
        collateralFactor = factor;
        liquidationBonus = bonus;
        emit ParametersSet(rate, reserveShare, factor, bonus);
    }

    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    function collectReserves(address to, uint256 amount) external onlyOwner nonReentrant {
        if (to == address(0)) revert ZeroAddress();
        accrue();
        if (amount > cash) revert InsufficientCash(cash, amount);
        reserves -= amount;
        unchecked {
            cash -= amount;
        }
        if (!asset.transfer(to, amount)) revert TransferFailed();
        emit ReservesCollected(to, amount);
    }

    /// Rounding can leave the sum of the loans above `totalBorrows`: clip at zero.
    function _repay(address borrower, uint256 amount) private {
        uint256 debt = debtOf(borrower);
        if (amount == 0 || amount > debt) revert InvalidAmount();
        unchecked {
            loans[borrower] = Loan({principal: debt - amount, index: borrowIndex});
            totalBorrows = totalBorrows > amount ? totalBorrows - amount : 0;
        }
        cash += amount;
    }

    function _pull(uint256 amount) private {
        if (!asset.transferFrom(msg.sender, address(this), amount)) revert TransferFailed();
    }

    function _push(uint256 amount) private {
        if (!asset.transfer(msg.sender, amount)) revert TransferFailed();
    }
}
