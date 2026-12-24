import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Examples.TotalSpecs.Support

/-!
# The router in the form the frontend accepts, and what `sol_prove` closes

`AmmRouterTry.sol` is `AmmRouter.sol` with 14 lines changed, one of them the contract's name
(`Stress/AmmRouter.lean` lists them). All twelve functions elaborate. `sol_prove` closes the
source specification of the constructor and of five functions below. For `quoteExactInput` it
needs about 220 s, all but a second of it kernel evaluation of the branches refuted after the
nonlinear quote, so no proof is recorded here; for `swapExactTokensForTokens` it exceeds the standard
heartbeat budget, and `AmmRouter/Swap.lean` proves the specification from the runs.
-/

solc_import "AmmRouterTry.ast.json" hash 0x45326384c14681d6
  as Solidity.Examples.Stress.AmmRouter.AmmRouterTry testing

namespace Solidity.Examples.Stress.AmmRouter

local instance : InContract := ⟨AmmRouterTry⟩
open scoped Scoped

set_option Elab.async false

#guard AmmRouterTry.report.length == 12 && AmmRouterTry.report.all (·.status == .elaborated)

/-- The deployer owns the router; unpaused, unlocked, no swap counted, both end tokens bound. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
/-- The constant-product output with the 0.3% fee, rounded down; no zero argument passes. -/
theorem getAmountOut_spec : ⊢ spec!{ getAmountOut } := by sol_prove
/-- Only the owner pauses, and nothing else changes. -/
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
/-- Only the owner names a successor, who is not the zero address; the owner stays. -/
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
/-- Only the named successor takes over, and the offer is cleared. -/
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_prove
/-- Only the owner sweeps, never to the zero address; the administration is unchanged. -/
theorem sweep_spec : ⊢ spec!{ sweep } := by sol_prove

end Solidity.Examples.Stress.AmmRouter
