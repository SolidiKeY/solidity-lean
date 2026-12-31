import Solidity.Examples.Stress.NftMarketplace.Contract
import Solidity.Examples.Stress.NftMarketplace.Clauses

/-!
# NftMarketplace: the functions proved in full

`f_spec` is the whole of `f`'s specification in the source: every `ensures`, the contract's
invariant `feeBps <= MAX_FEE_BPS`, and the frame of its `assignable` clause. A box says these of
the runs that commit, so `ensures c` on `\old` is "reverts unless `c`"; it does not say that a call
commits. An external call changes nothing here, so these are the calls that nobody re-enters: under
`withdraw`'s payment a receiver may call `cancelOffer` and be credited again.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open scoped Scoped
local instance : InContract := ⟨NftMarketplaceTry⟩

/-! ## By `sol_auto` alone -/
theorem constructor_spec : ⊨ᶠ spec!{ constructor } := by sol_auto
theorem cancelOffer_spec : ⊨ᶠ spec!{ cancelOffer } := by sol_auto
theorem setFee_spec : ⊨ᶠ spec!{ setFee } := by sol_auto
theorem setPaused_spec : ⊨ᶠ spec!{ setPaused } := by sol_auto
theorem transferOwnership_spec : ⊨ᶠ spec!{ transferOwnership } := by sol_auto
theorem feeOf_spec : ⊨ᶠ spec!{ feeOf } := by sol_auto

/-! ## By `sol_auto`, a few clauses at a time -/
clauses_theorem list_spec 9 : spec!{ list }
clauses_theorem updatePrice_spec 9 : spec!{ updatePrice }
clauses_theorem cancelListing_spec 9 : spec!{ cancelListing }
clauses_theorem withdraw_spec 5 : spec!{ withdraw }
clauses_theorem makeOffer_spec₀ 6 : unbooked% spec!{ makeOffer }
theorem makeOffer_spec : ⊨ᶠ spec!{ makeOffer } := fun σ _ _ _ h =>
  unbooked fun nt sb => makeOffer_spec₀ { σ with net := nt, selfBalance := sb } _ _ _ h

/-- info: 'Solidity.Examples.Stress.NftMarketplace.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.list_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms list_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.updatePrice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms updatePrice_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.cancelListing_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cancelListing_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.makeOffer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms makeOffer_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.cancelOffer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cancelOffer_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.withdraw_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.setFee_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setFee_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.setPaused_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPaused_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.transferOwnership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferOwnership_spec
/-- info: 'Solidity.Examples.Stress.NftMarketplace.feeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms feeOf_spec

end Solidity.Examples.Stress.NftMarketplace
