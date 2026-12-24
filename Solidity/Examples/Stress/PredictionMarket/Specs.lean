import Solidity.Examples.Stress.PredictionMarket.Source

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
