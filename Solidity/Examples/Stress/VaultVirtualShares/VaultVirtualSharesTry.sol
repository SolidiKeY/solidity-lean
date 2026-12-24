// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// ERC-4626 vault hardened against the inflation attack by virtual shares
/// (decimals offset 3) and one virtual asset; holdings are the token balance.
/// Written for this stress test from EIP-20 and EIP-4626.
/// Differs from VaultVirtualShares.sol only in `totalAssets`, `_pull` and `_push`:
/// their token calls are written `try … returns`, which the frontend admits.
/// @custom:key invariant asset != address(this)
contract VaultVirtualSharesTry {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares);
    event PausedSet(bool paused);
    event GuardianChanged(address indexed previous, address indexed next);

    error Unauthorized(address caller);
    error EnforcedPause();
    error Reentrancy();
    error ZeroAddress();
    error InvalidAsset();
    error ZeroShares();
    error InsufficientBalance(address account, uint256 balance, uint256 needed);
    error InsufficientAllowance(address spender, uint256 allowed, uint256 needed);
    error TokenCallFailed();

    string public constant name = "Virtual Share Vault";
    string public constant symbol = "vsVLT";
    uint8 public constant decimals = 21;
    uint256 private constant VIRTUAL_SHARES = 10 ** 3;
    uint256 private constant VIRTUAL_ASSETS = 1;

    IERC20 public immutable asset;
    address public guardian;
    bool public paused;
    bool private entered;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    modifier onlyGuardian() {
        if (msg.sender != guardian) revert Unauthorized(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert EnforcedPause();
        _;
    }

    modifier nonReentrant() {
        if (entered) revert Reentrancy();
        entered = true;
        _;
        entered = false;
    }

    /// @custom:key ensures asset == asset_ && asset_ != address(0) && guardian == msg.sender
    /// @custom:key ensures !paused && !entered && totalSupply == 0
    /// @custom:key ensures \forall address a; balanceOf[a] == 0
    constructor(address asset_) {
        if (asset_ == address(0) || asset_ == address(this)) revert InvalidAsset();
        asset = IERC20(asset_);
        guardian = msg.sender;
    }

    /// @custom:key ensures \old(guardian) == msg.sender && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyGuardian {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures \old(guardian) == msg.sender && next != address(0) && guardian == next
    /// @custom:key assignable guardian
    function setGuardian(address next) external onlyGuardian {
        if (next == address(0)) revert ZeroAddress();
        emit GuardianChanged(guardian, next);
        guardian = next;
    }

    /// @custom:key ensures \result && allowance[msg.sender][spender] == value
    /// @custom:key assignable allowance
    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    /// @custom:key ensures \result && to != address(0)
    /// @custom:key assignable balanceOf[msg.sender], balanceOf[to]
    function transfer(address to, uint256 value) external returns (bool) {
        _transfer(msg.sender, to, value);
        return true;
    }

    /// @custom:key ensures \result && to != address(0)
    /// @custom:key assignable balanceOf[from], balanceOf[to], allowance
    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        _spendAllowance(from, msg.sender, value);
        _transfer(from, to, value);
        return true;
    }

    /// @custom:key assignable \nothing
    function totalAssets() public view returns (uint256) {
        try asset.balanceOf(address(this)) returns (uint256 held) {
            return held;
        } catch {
            revert TokenCallFailed();
        }
    }

    /// @custom:key assignable \nothing
    function convertToShares(uint256 assets) public view returns (uint256) {
        return _sharesDown(assets, totalSupply, totalAssets());
    }

    /// @custom:key assignable \nothing
    function convertToAssets(uint256 shares) public view returns (uint256) {
        return _assetsDown(shares, totalSupply, totalAssets());
    }

    /// @custom:key ensures paused -> \result == 0
    /// @custom:key ensures !paused -> \result == 115792089237316195423570985008687907853269984665640564039457584007913129639935
    function maxDeposit(address) external view returns (uint256) {
        return paused ? 0 : type(uint256).max;
    }

    /// @custom:key ensures paused -> \result == 0
    /// @custom:key ensures !paused -> \result == 115792089237316195423570985008687907853269984665640564039457584007913129639935
    function maxMint(address) external view returns (uint256) {
        return paused ? 0 : type(uint256).max;
    }

    /// @custom:key ensures paused -> \result == 0
    /// @custom:key assignable \nothing
    function maxWithdraw(address owner) external view returns (uint256) {
        return paused ? 0 : convertToAssets(balanceOf[owner]);
    }

    /// @custom:key ensures paused -> \result == 0
    /// @custom:key ensures !paused -> \result == balanceOf[owner]
    function maxRedeem(address owner) external view returns (uint256) {
        return paused ? 0 : balanceOf[owner];
    }

    /// @custom:key assignable \nothing
    function previewDeposit(uint256 assets) public view returns (uint256) {
        return _sharesDown(assets, totalSupply, totalAssets());
    }

    /// @custom:key assignable \nothing
    function previewMint(uint256 shares) public view returns (uint256) {
        return _assetsUp(shares, totalSupply, totalAssets());
    }

    /// @custom:key assignable \nothing
    function previewWithdraw(uint256 assets) public view returns (uint256) {
        return _sharesUp(assets, totalSupply, totalAssets());
    }

    /// @custom:key assignable \nothing
    function previewRedeem(uint256 shares) public view returns (uint256) {
        return _assetsDown(shares, totalSupply, totalAssets());
    }

    /// @custom:key ensures shares > 0 && receiver != address(0) && !\old(paused) && !\old(entered)
    /// @custom:key ensures totalSupply == \old(totalSupply) + shares
    /// @custom:key assignable totalSupply, balanceOf[receiver]
    function deposit(uint256 assets, address receiver) external nonReentrant whenNotPaused returns (uint256 shares) {
        shares = previewDeposit(assets);
        if (shares == 0) revert ZeroShares();
        _pull(msg.sender, assets);
        _mint(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    /// @custom:key ensures shares > 0 && receiver != address(0) && !\old(paused) && !\old(entered)
    /// @custom:key ensures totalSupply == \old(totalSupply) + shares
    /// @custom:key assignable totalSupply, balanceOf[receiver]
    function mint(uint256 shares, address receiver) external nonReentrant whenNotPaused returns (uint256 assets) {
        if (shares == 0) revert ZeroShares();
        assets = previewMint(shares);
        _pull(msg.sender, assets);
        _mint(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    /// @custom:key ensures shares <= \old(balanceOf[owner]) && !\old(paused) && !\old(entered)
    /// @custom:key ensures msg.sender != owner -> shares <= \old(allowance[owner][msg.sender])
    /// @custom:key ensures balanceOf[owner] == \old(balanceOf[owner]) - shares
    /// @custom:key ensures shares <= \old(totalSupply) -> totalSupply == \old(totalSupply) - shares
    /// @custom:key assignable totalSupply, balanceOf[owner], allowance[owner][msg.sender]
    function withdraw(uint256 assets, address receiver, address owner)
        external nonReentrant whenNotPaused returns (uint256 shares)
    {
        shares = previewWithdraw(assets);
        if (msg.sender != owner) _spendAllowance(owner, msg.sender, shares);
        _burn(owner, shares);
        _push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    /// @custom:key ensures shares <= \old(balanceOf[owner]) && !\old(paused) && !\old(entered)
    /// @custom:key ensures msg.sender != owner -> shares <= \old(allowance[owner][msg.sender])
    /// @custom:key ensures balanceOf[owner] == \old(balanceOf[owner]) - shares
    /// @custom:key ensures shares <= \old(totalSupply) -> totalSupply == \old(totalSupply) - shares
    /// @custom:key assignable totalSupply, balanceOf[owner], allowance[owner][msg.sender]
    function redeem(uint256 shares, address receiver, address owner)
        external nonReentrant whenNotPaused returns (uint256 assets)
    {
        assets = previewRedeem(shares);
        if (msg.sender != owner) _spendAllowance(owner, msg.sender, shares);
        _burn(owner, shares);
        _push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    /// @custom:key ensures \result == assets * (supply + 1000) / (held + 1)
    function _sharesDown(uint256 assets, uint256 supply, uint256 held) internal pure returns (uint256) {
        return assets * (supply + VIRTUAL_SHARES) / (held + VIRTUAL_ASSETS);
    }

    function _sharesUp(uint256 assets, uint256 supply, uint256 held) internal pure returns (uint256) {
        return _divUp(assets * (supply + VIRTUAL_SHARES), held + VIRTUAL_ASSETS);
    }

    /// @custom:key ensures \result == shares * (held + 1) / (supply + 1000)
    function _assetsDown(uint256 shares, uint256 supply, uint256 held) internal pure returns (uint256) {
        return shares * (held + VIRTUAL_ASSETS) / (supply + VIRTUAL_SHARES);
    }

    function _assetsUp(uint256 shares, uint256 supply, uint256 held) internal pure returns (uint256) {
        return _divUp(shares * (held + VIRTUAL_ASSETS), supply + VIRTUAL_SHARES);
    }

    /// @custom:key ensures d > 0 && (n % d == 0 -> \result == n / d) && (n % d != 0 -> \result == n / d + 1)
    function _divUp(uint256 n, uint256 d) internal pure returns (uint256 q) {
        q = n / d;
        unchecked {
            if (n % d != 0) q += 1;
        }
    }

    function _transfer(address from, address to, uint256 value) internal {
        if (to == address(0)) revert ZeroAddress();
        uint256 balance = balanceOf[from];
        if (balance < value) revert InsufficientBalance(from, balance, value);
        unchecked {
            balanceOf[from] = balance - value;
            balanceOf[to] += value;
        }
        emit Transfer(from, to, value);
    }

    function _spendAllowance(address owner, address spender, uint256 value) internal {
        uint256 allowed = allowance[owner][spender];
        if (allowed != type(uint256).max) {
            if (allowed < value) revert InsufficientAllowance(spender, allowed, value);
            unchecked {
                allowance[owner][spender] = allowed - value;
            }
        }
    }

    function _mint(address to, uint256 value) internal {
        if (to == address(0)) revert ZeroAddress();
        totalSupply += value;
        unchecked {
            balanceOf[to] += value;
        }
        emit Transfer(address(0), to, value);
    }

    function _burn(address from, uint256 value) internal {
        uint256 balance = balanceOf[from];
        if (balance < value) revert InsufficientBalance(from, balance, value);
        unchecked {
            balanceOf[from] = balance - value;
            totalSupply -= value;
        }
        emit Transfer(from, address(0), value);
    }

    function _pull(address from, uint256 value) internal {
        try asset.transferFrom(from, address(this), value) returns (bool ok) {
            if (!ok) revert TokenCallFailed();
        } catch {
            revert TokenCallFailed();
        }
    }

    function _push(address to, uint256 value) internal {
        try asset.transfer(to, value) returns (bool ok) {
            if (!ok) revert TokenCallFailed();
        } catch {
            revert TokenCallFailed();
        }
    }
}

interface IERC20 {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

/// The same vault with each token call written as `try … returns`, the only
/// form of an external call with a result that the frontend admits.
