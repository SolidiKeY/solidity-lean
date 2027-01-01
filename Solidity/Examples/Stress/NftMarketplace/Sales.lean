import Solidity.Examples.Stress.NftMarketplace.Contract
import Solidity.Examples.Stress.NftMarketplace.Clauses

/-!
# NftMarketplace: the two sales, in part

`buy` has 24 clauses. Here are 0 to 8 (who may buy, at what price, the listing gone, nobody else
credited) and 12 to 16 (the plain state variables kept). Missing are 9 to 11, what the seller and
the fee recipient are credited, past the closer's bounds (`Blockers.lean`), and 17 to 23, the other
listings and the offers kept, left out for their checking time. Of `acceptOffer` there is one
clause, that it is not re-entered. As in `Specs.lean` the token call changes nothing: a buyer who
lists the token again from `onERC721Received` leaves a listing that `buy`'s specification excludes.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open scoped Scoped
local instance salesIn : InContract := ⟨NftMarketplaceTry⟩

clauses_theorem buy_sale₀ 3 : unbooked% (clauses% 0 7 spec!{ buy })
theorem buy_sale : ⊨ᶠ clauses% 0 7 spec!{ buy } := fun σ _ _ h =>
  unbooked fun nt sb => buy_sale₀ { σ with net := nt, selfBalance := sb } _ _ h
clauses_theorem buy_others₀ 1 : unbooked% (clauses% 8 8 spec!{ buy })
theorem buy_others : ⊨ᶠ clauses% 8 8 spec!{ buy } := fun σ _ _ h =>
  unbooked fun nt sb => buy_others₀ { σ with net := nt, selfBalance := sb } _ _ h
clauses_theorem buy_kept₀ 5 : unbooked% (clauses% 12 16 spec!{ buy })
theorem buy_kept : ⊨ᶠ clauses% 12 16 spec!{ buy } := fun σ _ _ h =>
  unbooked fun nt sb => buy_kept₀ { σ with net := nt, selfBalance := sb } _ _ h
theorem acceptOffer_not_reentered : ⊨ᶠ clauses% 2 2 spec!{ acceptOffer } := by sol_auto

/-- info: 'Solidity.Examples.Stress.NftMarketplace.buy_sale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buy_sale
/-- info: 'Solidity.Examples.Stress.NftMarketplace.buy_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buy_others
/-- info: 'Solidity.Examples.Stress.NftMarketplace.buy_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buy_kept
/-- info: 'Solidity.Examples.Stress.NftMarketplace.acceptOffer_not_reentered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptOffer_not_reentered

end Solidity.Examples.Stress.NftMarketplace
