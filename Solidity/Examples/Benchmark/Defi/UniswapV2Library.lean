import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# DeFi: Uniswap v2 library pricing (0.3% fee)

Source: Uniswap v2-periphery `contracts/libraries/UniswapV2Library.sol`:
<https://github.com/Uniswap/v2-periphery/blob/0335e8f7e1bd1e8d8329fd300aea2ef2f36dd19f/contracts/libraries/UniswapV2Library.sol>.

Changes: the three pricing functions only (`sortTokens`, `pairFor`,
`getReserves` and the path functions call other contracts and are omitted);
the library is a contract; SafeMath's `a.mul(b)`, `a.add(b)`, `a.sub(b)` are
Solidity 0.8 checked `*`, `+`, `-`, which revert on the same inputs. The
`require` messages, the order of operations and the truncation are the source's.

The clauses state each returned amount exactly and the inputs a returning
call had. Two further obligations state what the fee formula is for: the
output never drains the reserve, and a swap at the quoted output does not
decrease the product k.

Verdicts: `quote` and `getAmountOut` proved; `getAmountIn` unknown; the two
further obligations unknown.
-/
namespace Solidity.Examples.Benchmark.Defi.UniswapV2Library

def UniswapV2Library : Contract := contract!{
  ensures amountA > 0 && reserveA > 0 && reserveB > 0;
  ensures \result == amountA * reserveB / reserveA;
  function quote(uint amountA, uint reserveA, uint reserveB) internal pure returns (uint amountB) {
    require(amountA > 0, "UniswapV2Library: INSUFFICIENT_AMOUNT");
    require(reserveA > 0 && reserveB > 0, "UniswapV2Library: INSUFFICIENT_LIQUIDITY");
    amountB = amountA * reserveB / reserveA;
  }
  ensures amountIn > 0 && reserveIn > 0 && reserveOut > 0;
  ensures \result == amountIn * 997 * reserveOut / (reserveIn * 1000 + amountIn * 997);
  function getAmountOut(uint amountIn, uint reserveIn, uint reserveOut) internal pure returns (uint amountOut) {
    require(amountIn > 0, "UniswapV2Library: INSUFFICIENT_INPUT_AMOUNT");
    require(reserveIn > 0 && reserveOut > 0, "UniswapV2Library: INSUFFICIENT_LIQUIDITY");
    uint amountInWithFee = amountIn * 997;
    uint numerator = amountInWithFee * reserveOut;
    uint denominator = reserveIn * 1000 + amountInWithFee;
    amountOut = numerator / denominator;
  }
  ensures amountOut > 0 && amountOut < reserveOut && reserveIn > 0;
  ensures \result == reserveIn * amountOut * 1000 / ((reserveOut - amountOut) * 997) + 1;
  function getAmountIn(uint amountOut, uint reserveIn, uint reserveOut) internal pure returns (uint amountIn) {
    require(amountOut > 0, "UniswapV2Library: INSUFFICIENT_OUTPUT_AMOUNT");
    require(reserveIn > 0 && reserveOut > 0, "UniswapV2Library: INSUFFICIENT_LIQUIDITY");
    uint numerator = reserveIn * amountOut * 1000;
    uint denominator = (reserveOut - amountOut) * 997;
    amountIn = numerator / denominator + 1;
  }
}
local instance : InContract := ⟨UniswapV2Library⟩
open scoped Scoped

/-- `quote`: the pro-rata amount at the reserve ratio, on positive inputs. -/
theorem quote_spec : ⊢ spec!{ quote } := by sol_prove
/-- `getAmountOut`: the constant-product output after the 0.3% fee. -/
theorem getAmountOut_spec : ⊢ spec!{ getAmountOut } := by sol_prove
/-- `getAmountIn`: the constant-product input before the fee, rounded up, on
an output below the reserve. Unknown: `sol_auto` stops at the one leaf, at the
conjunct `amountOut < reserveOut`. It holds because the checked
`reserveOut - amountOut` and the division by `denominator` return, but the
leaf has only `{ se11 := se3 - se1 }` and `{ se12 := se5 / se6 }`. Missing:
the no-underflow and nonzero-divisor facts of a checked `-` and `/` that returned. -/
def getAmountIn_obligation : Fml UniswapV2Library [] := spec!{ getAmountIn }

/-- `getAmountOut` never drains the output reserve. Unknown: the leaf is
`y < r` under `{ se4 := se6 / se7 }`, `se6 = a * 997 * r`,
`se7 = x * 1000 + a * 997`, `x > 0`. Missing: the quotient bound
`n / d < r` from `n < r * d` (nonlinear), in `sol_close`. -/
def getAmountOut_below_reserve : Fml UniswapV2Library [] := dl!{
    [ uint y = getAmountOut(a, x, r); ] y < r }
/-- A swap at the quoted output does not decrease k, for amounts and reserves
within the pair's `uint112` (the products are checked `uint` products, and
an overflowing side would make the comparison false). Unknown: the leaf is
`(x + a) * (r - y) >= x * r` under the same bindings. Missing: the floor law
`(n / d) * d <= n` and the nonlinear rearrangement after it. -/
def getAmountOut_k : Fml UniswapV2Library [] := dl!{
    a <= 5192296858534827628530496329220095 && x <= 5192296858534827628530496329220095 &&
      r <= 5192296858534827628530496329220095 →
    [ uint y = getAmountOut(a, x, r); ] (x + a) * (r - y) >= x * r }

end Solidity.Examples.Benchmark.Defi.UniswapV2Library
