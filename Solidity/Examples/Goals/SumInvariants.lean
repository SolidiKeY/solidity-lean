import Solidity.Examples.SumInvariants.Tokens
import Solidity.Calculus.Sum.Formula

/-! Kernel proof of the mapping sum goal, including both benchmark contracts. -/
namespace Solidity.Examples.Goals.SumInvariants
open Solidity.Examples.SumInvariants.Tokens Solidity.Examples.SumInvariants.Accounting
open Solidity.MappingSum
open Solidity.Examples.Benchmark.Tokens.SolmateERC20
private abbrev m := balances (C := SolmateERC20) rfl
private abbrev p := supply (C := SolmateERC20) rfl

example : ∀ s, Formula.sat s dl{ sumRule dl{ bsum m ; p } ⇝
    dl{ committed sumCall[SolmateERC20]{ transfer } ; dl{ bsum m ; p } } } :=
  (sumInvariant m (name := "totalSupply") rfl _).mpr solmateTransfer

example (s : Storage SolmateERC20) (t : State SolmateERC20 []) (k v : Word)
    (hs : s.save (m.cell k) (.prim v) = some t.storage) :
    Formula.sat t dl{ bsum m ; m.cell k } ↔ m.sum s = readWord s (m.cell k) := by
  rw [sumSave hs, m.total, read_save hs, eq_self, true_and]
  omega
variable (P : Prog SolmateERC20 [] [])
/-- info: dl{sumRule dl{bsum m ; p } ⇝ dl{committed P ; dl{bsum m ; p } } } : Formula SolmateERC20 [] -/
#guard_msgs in
#check Formula.imp (.sumEq m p) (.commit P (.sumEq m p))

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
