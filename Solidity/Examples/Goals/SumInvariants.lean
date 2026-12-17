import Solidity.Examples.SumInvariants.Tokens

/-! Kernel proof of the mapping sum goal, including both benchmark contracts. -/
namespace Solidity.Examples.Goals.SumInvariants

open Solidity.Examples.SumInvariants
open Solidity.MappingSum

/-- Conservation from empty storage and preservation by every named call. -/
theorem mapping_sum_invariants : Solidity.Goals.mappingSumInvariants :=
  ⟨MapSlot.sum_save,
    ⟨initial, solmateTransfer, solmateTransferFrom, solmateMint, solmateBurn⟩,
    ⟨initial, ercTransfer, ercTransferFrom, ercMintCore, ercBurnCore, ercMint, ercBurn⟩⟩

/--
info: proved Solidity.Goals.mappingSumInvariants ← Solidity.Examples.Goals.SumInvariants.mapping_sum_invariants plan si1-sum-invariants
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.mappingSumInvariants

/--
info: 'Solidity.Examples.Goals.SumInvariants.mapping_sum_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mapping_sum_invariants

end Solidity.Examples.Goals.SumInvariants
