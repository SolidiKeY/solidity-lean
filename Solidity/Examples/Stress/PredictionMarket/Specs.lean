import Solidity.Examples.Stress.PredictionMarket.Source

/-! # The specification of each function, by the automation

`spec!{ f }` is the `@custom:key` contract of `f` in `PredictionMarket.sol`. The obligations
are boxes: they say what holds when a call returns, so `ensures c` over the entry state reads
"reverts unless `c`"; none says that a call succeeds. `buy` is in `Runs` (`buy_spec`). -/

namespace Solidity.Examples.Stress.PredictionMarket
open scoped Scoped
set_option Elab.async false

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
theorem resolve_spec : ⊢ spec!{ resolve } := by sol_prove
theorem voidExpired_spec : ⊢ spec!{ voidExpired } := by sol_prove
theorem redeem_spec : ⊢ spec!{ redeem } := by sol_prove
theorem refund_spec : ⊢ spec!{ refund } := by sol_prove
theorem setOracle_spec : ⊢ spec!{ setOracle } := by sol_prove
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
theorem previewRedeem_spec : ⊢ spec!{ previewRedeem } := by sol_prove
theorem pot_spec : ⊢ spec!{ pot } := by sol_prove
end Solidity.Examples.Stress.PredictionMarket
