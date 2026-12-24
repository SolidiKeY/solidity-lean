import Solidity.Examples.Stress.CdpVault.Contract
/-! # CdpVault: two clauses of `liquidate`, by `sol_prove`

Not proved: the ratio test, what is seized, the totals and the frame. -/
namespace Solidity.Examples.Stress.CdpVault.Liquidate
open scoped Scoped
local instance : InContract := ⟨CdpVaultTry⟩
theorem liquidate_no_debt : ⊢ dl!{ positions[x].debt == 0 → [ uint s = liquidate(x); ] false } := by sol_prove
/-- `liquidate` leaves the account no debt. -/
theorem liquidate_debt : ⊢ dl!{ true → [ uint s = liquidate(x); ] positions[x].debt == 0 } := by sol_prove
end Solidity.Examples.Stress.CdpVault.Liquidate
