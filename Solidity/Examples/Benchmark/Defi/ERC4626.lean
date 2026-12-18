import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# DeFi: tokenized vault share accounting (variable share price)

Source: OpenZeppelin Contracts v4.9.6, `token/ERC20/extensions/ERC4626.sol`
(with `ERC20._mint`/`_burn` of the same release):
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/token/ERC20/extensions/ERC4626.sol>.

This is the vault's share arithmetic, not the ERC4626 API. Changes: the
underlying token is another contract in the source, so the vault's holding
`_asset.balanceOf(address(this))` is the counter `totalAssets`, and
`safeTransferFrom`/`safeTransfer` are its `+=`/`-=`; caller, receiver and
owner are `msg.sender` (no allowance); `_decimalsOffset()` is its default
`0`, so the virtual share and asset are the source's `+ 10 ** 0` and `+ 1`;
`Math.mulDiv(x, y, d, Rounding.Down)` is `x * y / d`, which reverts where the
512-bit product of the source would not and agrees with it otherwise (the
`Rounding` argument of `_convertToShares`/`_convertToAssets` is dropped with it);
`deposit`'s `require(assets <= maxDeposit(receiver))` is dropped, `maxDeposit`
being `type(uint256).max`;
`_mint`/`_burn` are inlined with checked arithmetic (the source's `unchecked`
steps rely on the ERC20 supply invariant; `Benchmark/Defi/WrappedEther.lean`
records what they do without it); `mint`/`withdraw` (rounding up), the
`max*`/`preview*` views and events are omitted. `FixedRateVault` is the 1:1 vault.

The clauses state the two conversions and the exact effect of `deposit` and
`redeem` on holdings, supply and the caller's shares. Two further obligations
state what the rounding is for: a deposit redeemed at once returns no more
than was put in, and a deposit does not lower the share price.

Verdicts: both conversions, `deposit` and `redeem` proved; the round trip
and the share-price obligation unknown.
-/
namespace Solidity.Examples.Benchmark.Defi.ERC4626

def ERC4626 : Contract := contract!{
  uint256 public asset;
  uint256 public totalAssets;
  uint256 public totalSupply;
  mapping(address => uint256) public balanceOf;
  ensures \result == assets * (totalSupply + 1) / (totalAssets + 1);
  function _convertToShares(uint256 assets) internal view returns (uint256) {
    return assets * (totalSupply + 1) / (totalAssets + 1);
  }
  ensures \result == shares * (totalAssets + 1) / (totalSupply + 1);
  function _convertToAssets(uint256 shares) internal view returns (uint256) {
    return shares * (totalAssets + 1) / (totalSupply + 1);
  }
  ensures \result == \old(assets * (totalSupply + 1) / (totalAssets + 1));
  ensures totalAssets == \old(totalAssets) + assets;
  ensures totalSupply == \old(totalSupply) + \result;
  ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) + \result;
  function deposit(uint256 assets) public returns (uint256) {
    uint256 shares = _convertToShares(assets);
    try I(asset).transferFrom(msg.sender, address(this), assets) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    totalAssets += assets;
    totalSupply += shares;
    balanceOf[msg.sender] += shares;
    return shares;
  }
  ensures shares <= \old(balanceOf[msg.sender]);
  ensures \result == \old(shares * (totalAssets + 1) / (totalSupply + 1));
  ensures totalAssets == \old(totalAssets) - \result;
  ensures totalSupply == \old(totalSupply) - shares;
  ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - shares;
  function redeem(uint256 shares) public returns (uint256) {
    require(shares <= balanceOf[msg.sender], "ERC4626: redeem more than max");
    uint256 assets = _convertToAssets(shares);
    balanceOf[msg.sender] -= shares;
    totalSupply -= shares;
    try I(asset).transfer (msg.sender, assets) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    totalAssets -= assets;
    return assets;
  }
}
local instance : InContract := ⟨ERC4626⟩
open scoped Scoped

/-- Assets to shares at the current price, rounded down. -/
theorem _convertToShares_spec : ⊢ spec!{ _convertToShares } := by sol_prove
/-- Shares to assets at the current price, rounded down. -/
theorem _convertToAssets_spec : ⊢ spec!{ _convertToAssets } := by sol_prove
/-- `deposit` takes the assets and mints the converted shares to the caller. -/
theorem deposit_spec : ⊢ spec!{ deposit } := by sol_prove
/-- `redeem` burns the caller's shares and releases the converted assets. -/
theorem redeem_spec : ⊢ spec!{ redeem } := by sol_prove

/-- A deposit redeemed at once returns no more than was deposited. Unknown:
`sol_auto` stops at the leaf `b <= a` with
`s = a * (S + 1) / (A + 1)` and `b = s * (A + a + 1) / (S + s + 1)`
(`A`, `S` the holdings and supply before). Missing: the floor laws
`(n / d) * d <= n` and `n / d <= q` from `n < (q + 1) * d`, with the
nonlinear step between them, in `sol_close`. -/
def roundTrip : Fml ERC4626 [] := dl!{
    [ uint256 s = deposit(a); uint256 b = redeem(s); ] b <= a }
/-- A deposit does not lower the share price `(totalAssets + 1) / (totalSupply + 1)`,
cross-multiplied, for holdings, supply and deposit up to `2 ^ 120` (the
products are checked `uint` products, and an overflowing side would make the
comparison false). Unknown: the leaf is `(A + a + 1) * (S + 1) >= (A + 1) * (S + s + 1)` with
`s = a * (S + 1) / (A + 1)`. Missing: the floor law `(n / d) * d <= n`. -/
def deposit_price : Fml ERC4626 [] := dl!{
    ta == totalAssets && ts == totalSupply &&
      ta <= 1329227995784915872903807060280344576 && ts <= 1329227995784915872903807060280344576 &&
      a <= 1329227995784915872903807060280344576 →
    [ uint256 s = deposit(a); ] (totalAssets + 1) * (ts + 1) >= (ta + 1) * (totalSupply + 1) }

end Solidity.Examples.Benchmark.Defi.ERC4626
