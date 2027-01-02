import Solidity.Examples.Stress.LendingPool.Import

/-!
# The lending pool: functions proved against their annotated specification

Each theorem is the function's own `@custom:key` lines, read by `spec!`: what it returns or changes, and
(`assignable`) what it keeps.  All are about runs that return; the `require`-like conditions among
the postconditions say when a function reverts.
-/
namespace Solidity.Examples.Stress.LendingPool.Adapted
local instance functionsContract : InContract := ⟨LendingPool⟩
open scoped Scoped

/-- `constructor`: a non-zero asset, parameters at most one, every parameter set, no
cash, borrows, reserves or shares in total, the index at one and the accrual at the block's time. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_auto
/-- `totalAssets`: cash plus borrows minus reserves. -/
theorem totalAssets_spec : ⊢ spec!{ totalAssets } := by sol_auto
/-- `convertToShares`: the share price, rounded down. -/
theorem convertToShares_spec : ⊢ spec!{ convertToShares } := by sol_auto
/-- `convertToAssets`: the asset price, rounded down. -/
theorem convertToAssets_spec : ⊢ spec!{ convertToAssets } := by sol_auto
/-- `debtOf`: the principal scaled by the index's growth, zero without a loan. -/
theorem debtOf_spec : ⊢ spec!{ debtOf } := by sol_auto
/-- `isHealthy`: the debt is within the collateral's borrowing power. -/
theorem isHealthy_spec : ⊢ spec!{ isHealthy } := by sol_auto
/-- `setPaused`: by the owner only, and only `paused` changes. -/
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_auto
/-- `transferOwnership`: by the owner only, to a non-zero address, and only `owner` changes. -/
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_auto
/-- `accrue`: the interest formulas for borrows, reserves and index, the time of the accrual, and
nothing else changed. -/
theorem accrue_spec : ⊢ spec!{ accrue } := by sol_auto

/-- The theorems of this module together, for one axiom pin. -/
def functions_checked :=
  And.intro constructor_spec <| And.intro totalAssets_spec <| And.intro convertToShares_spec <|
    And.intro convertToAssets_spec <| And.intro debtOf_spec <| And.intro isHealthy_spec <| And.intro
    setPaused_spec <| And.intro transferOwnership_spec <| accrue_spec

/--
info: 'Solidity.Examples.Stress.LendingPool.Adapted.functions_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms functions_checked

end Solidity.Examples.Stress.LendingPool.Adapted
