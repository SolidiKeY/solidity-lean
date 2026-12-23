import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.CallPatterns.Sound

/-!
# DeFi: tokenized vault share accounting (variable share price)

Source: OpenZeppelin Contracts v4.9.6, `token/ERC20/extensions/ERC4626.sol`
(with `ERC20._mint`/`_burn` of the same release):
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/token/ERC20/extensions/ERC4626.sol>.

This is the vault's share arithmetic, not the ERC4626 API. Changes: the
underlying token `_asset` is the address `asset`, called through the
SafeERC20 patterns (`Calculus/CallPatterns/ERC20.lean`):
`_asset.safeTransferFrom(caller, address(this), assets)` and
`_asset.safeTransfer(receiver, assets)` are
`try I(asset).f(…) returns (bool ok) { require(ok); } catch { revert(); }`
(`transfer (` spaced, as `.transfer(` is the native ether transfer). The
vault's holding `_asset.balanceOf(address(this))` is the counter
`totalAssets`; `deposit_tokens`/`redeem_tokens` below show that the token's
move matches its `+=`/`-=` under named premises (a statement about the call
pattern and a ghost ledger, not an invariant proved at the call site; with
`msg.sender == address(this)` the `balanceAccounting` premise is false);
caller, receiver and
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
and the share-price obligation unknown. The token calls are SafeERC20 under
`standardERC20`, and the token's move matches the `totalAssets` update under
`balanceAccounting` and (for `deposit`) `noFeeOnTransfer`; denying one of
them refuses the claim in Lean's policy (`deposit_tokens_denied`).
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

/-! ## The token calls

`deposit` and `redeem` read `asset` into a fresh local and call the token
through the SafeERC20 pattern: the source spelling is `SafeCall.stmt`. -/

open Solidity.CallPatterns

/-- `deposit`'s call, at the local holding `asset` and the parameter `assets`. -/
def depositCall {Γ : Ctx} (token assets : Idx Γ (.val .uint)) : SafeCall ERC4626 Γ :=
  ⟨.local token, .transferFrom (.env .msgSender rfl) (.env .selfAddress rfl) (.local assets)⟩

/-- `redeem`'s call. -/
def redeemCall {Γ : Ctx} (token assets : Idx Γ (.val .uint)) : SafeCall ERC4626 Γ :=
  ⟨.local token, .transfer (.env .msgSender rfl) (.local assets)⟩

example : ∃ init, (sol{ uint256 assets = 5; uint256 token = asset;
    try I(token).transferFrom(msg.sender, address(this), assets) returns (bool ok) {
      require(ok);
    } catch { revert(); } } : Prog ERC4626 [] _) =
    .cons (.declLocal .uint (.user "assets") (some (.simple (.lit 5 rfl))))
      (.cons (.declLocal .uint (.user "token") init)
        (.cons (depositCall .here (.there .here)).stmt .nil)) := ⟨_, rfl⟩

example : ∃ init, (sol{ uint256 assets = 5; uint256 token = asset;
    try I(token).transfer (msg.sender, assets) returns (bool ok) {
      require(ok);
    } catch { revert(); } } : Prog ERC4626 [] _) =
    .cons (.declLocal .uint (.user "assets") (some (.simple (.lit 5 rfl))))
      (.cons (.declLocal .uint (.user "token") init)
        (.cons (redeemCall .here (.there .here)).stmt .nil)) := ⟨_, rfl⟩

/-- The premises `deposit`'s token claim names: the token is standard, and
the move it makes keeps its books and takes no fee. -/
def depositPremises {Γ : Ctx} (c : SafeCall ERC4626 Γ) (σ : State ERC4626 Γ) (m : TokenMove) :
    List ProtocolPremise :=
  c.safePremises σ ++ [m.accountingPremise, m.feePremise]

/-- `deposit`'s token call is SafeERC20's `safeTransferFrom`, and when it is
accepted the vault's balance grows by `assets`, as `totalAssets` does
(`deposit_spec`), under `standardERC20`, `balanceAccounting` and
`noFeeOnTransfer`. -/
theorem deposit_tokens {Γ : Ctx} (token assets : Idx Γ (.val .uint)) (σ : State ERC4626 Γ)
    (m : TokenMove)
    (hm : (depositCall token assets).move σ m.pre m.post m.credit = some m) :
    ProtocolProof (depositPremises (depositCall token assets) σ m)
      ((depositCall token assets).stmt.runR σ = (depositCall token assets).safeResult σ ∧
        m.post σ.tx.selfAddress.1.toNat = m.pre σ.tx.selfAddress.1.toNat + m.amount) := by
  refine ProtocolProof.and ((depositCall token assets).run_safe σ) (m.mirror_in _ ?_)
  simp only [SafeCall.move, depositCall, Option.some.injEq] at hm
  rw [← hm]; rfl

/-- `redeem`'s token call is SafeERC20's `safeTransfer`, and when it is
accepted the vault's balance falls by `assets`, as `totalAssets` does, under
`standardERC20` and `balanceAccounting`: a fee is the receiver's loss. -/
theorem redeem_tokens {Γ : Ctx} (token assets : Idx Γ (.val .uint)) (σ : State ERC4626 Γ)
    (m : TokenMove)
    (hm : (redeemCall token assets).move σ m.pre m.post m.credit = some m) :
    ProtocolProof ((redeemCall token assets).safePremises σ ++ [m.accountingPremise])
      ((redeemCall token assets).stmt.runR σ = (redeemCall token assets).safeResult σ ∧
        m.post σ.tx.selfAddress.1.toNat = m.pre σ.tx.selfAddress.1.toNat - m.amount) := by
  refine ProtocolProof.and ((redeemCall token assets).run_safe σ) (m.mirror_out _ ?_)
  simp only [SafeCall.move, redeemCall, Option.some.injEq] at hm
  rw [← hm]

/-- The keys of `depositPremises`, the premise list of `deposit_tokens`'s type (`verify` rows' `protocolAssumptions`,
`docs/cli.md`; `scripts/solidity-lean.test.mjs` replays them). -/
theorem deposit_tokens_keys {Γ : Ctx} (c : SafeCall ERC4626 Γ) (σ : State ERC4626 Γ) (m : TokenMove) :
    ProtocolPremise.reportKeys (depositPremises c σ m) =
      ["standardERC20", "balanceAccounting", "noFeeOnTransfer"] := rfl

/-- `--deny noFeeOnTransfer=assumed` refuses `deposit_tokens`, and so does
denying any other key it names. -/
theorem deposit_tokens_denied {Γ : Ctx} (c : SafeCall ERC4626 Γ) (σ : State ERC4626 Γ) (m : TokenMove) :
    ∀ key ∈ (depositPremises c σ m).map ProtocolPremise.assumption,
      ProtocolAssumption.allows [] [key] ((depositPremises c σ m).map ProtocolPremise.assumption) =
        false :=
  fun key h => ProtocolAssumption.deny_refuses _ key h

example {Γ : Ctx} (c : SafeCall ERC4626 Γ) (σ : State ERC4626 Γ) (m : TokenMove) :
    ProtocolAssumption.allows [] [.noFeeOnTransfer]
      ((depositPremises c σ m).map ProtocolPremise.assumption) = false := rfl

/-- The denied premise is needed: a token that keeps its books but takes a
fee breaks the mirror `deposit_tokens` concludes. -/
example : feeMove.Accounting ∧ feeMove.post feeMove.dst ≠ feeMove.pre feeMove.dst + feeMove.amount :=
  ⟨feeMove_accounting, feeMove_breaks⟩

end Solidity.Examples.Benchmark.Defi.ERC4626
