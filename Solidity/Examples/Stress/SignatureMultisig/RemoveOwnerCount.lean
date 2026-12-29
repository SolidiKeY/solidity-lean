import Solidity.Examples.Stress.SignatureMultisig.Port

/-!
# What `removeOwner` leaves in `ownerCount`

The clause `ownerCount == \old(ownerCount) - 1` does not close (`Decrement` in `Refusals.lean`).
-/

namespace Solidity.SignatureMultisig.RemoveOwnerCount
open scoped Solidity.Scoped
local instance : InContract := ⟨SignatureMultisig⟩

/-- `removeOwner(owner)` leaves `threshold <= ownerCount`, given the `uint` ranges of both. -/
theorem threshold : ⊨ᶠ dl!{
    0 <= threshold ∧ 0 <= ownerCount ∧
    ownerCount <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    [ removeOwner(owner); ] threshold <= ownerCount } := by sol_spec

/-- `removeOwner(owner)` lowers `ownerCount`, given the `uint` ranges: the part proved of the clause
`ownerCount == \old(ownerCount) - 1`. -/
theorem count : ⊨ᶠ dl!{
    0 <= threshold ∧ 0 <= ownerCount ∧
    ownerCount <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    { old := storage } [ removeOwner(owner); ] ownerCount < find(old, ownerCount) } := by sol_spec

end Solidity.SignatureMultisig.RemoveOwnerCount
