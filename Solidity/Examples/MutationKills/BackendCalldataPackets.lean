import Solidity.Backend.CalldataPackets.RawBool.Execution
import Solidity.Backend.CalldataPackets.RawUintN.Execution

/-!
# Mutation kills: raw calldata packets

Each theorem states a property of a definition of `Backend/CalldataPackets/RawUint`,
`RawUintN` or `RawBool` that fails under a one-change mutant of that definition, although
the modules naming the definition still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).  The docstrings name the mutant, and the proof
term adapted to it where the old one no longer fitted.
-/

namespace Solidity.Examples.MutationKills.BackendCalldataPackets

open Solidity.Backend.CalldataPackets

/-- The widths of the ABI types `uint<M>` narrower than `uint256` end at `uint248`, since
`M` is a multiple of 8.  Mutant: `Width.narrow` is `bits ≤ 256`
(the bound proof in `Width.intTy` adapted). -/
theorem width_le_248 (n : RawUintN.Width) : n.bits ≤ 248 := by
  have aligned := n.aligned
  have narrow := n.narrow
  omega

/-- The input of the `uint256` view table is the frame's whole calldata, the four selector
bytes included.  Mutant: `table` drops the first four bytes. -/
theorem uint_table_input {D : Source.Layout} (F : Source.Fr) (off len : Nat) :
    (RawUint.table (D := D) F off len).input = F.cd := rfl

/-- The input of the `bool` view table is the frame's whole calldata, the four selector
bytes included.  Mutant: `table` drops the first four bytes. -/
theorem bool_table_input {D : Source.Layout} (F : Source.Fr) (off len : Nat) :
    (RawBool.table (D := D) F off len).input = F.cd := rfl

/-- The views keep the requested offsets and lengths, in order: an offset is absolute in the
calldata already, so nothing is added for the selector.
Mutant: `rawView` records the offset `4 + request.1` (the proof of `rawViews_coherent`
adapted). -/
theorem rawViews_references {D : Source.Layout} (F : Source.Fr) (requests : List (Nat × Nat)) :
    (RawUint.rawViews (D := D) F requests).map (fun v => (v.rawOffset, v.rawLength)) =
      requests := by
  simp only [RawUint.rawViews, RawUint.rawView, List.map_map, Function.comp_def, List.map_id']

/-- A key past the last request refers to no object.
Mutant: `packedViews` answers such a key with the object of the key before it. -/
theorem packedViews_unknown_key {D : Source.Layout} (F : Source.Fr) (requests : List (Nat × Nat))
    (k : Nat) (unknown : requests.length ≤ k) :
    (RawUint.packedViews (D := D) F requests).calldata.objects k = none := by
  change dite _ _ _ = _
  exact dif_neg (by simp only [RawUint.rawViews, List.length_map]; omega)

/-- info: 'Solidity.Examples.MutationKills.BackendCalldataPackets.width_le_248' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms width_le_248
/-- info: 'Solidity.Examples.MutationKills.BackendCalldataPackets.uint_table_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uint_table_input
/-- info: 'Solidity.Examples.MutationKills.BackendCalldataPackets.bool_table_input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bool_table_input
/-- info: 'Solidity.Examples.MutationKills.BackendCalldataPackets.rawViews_references' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rawViews_references
/-- info: 'Solidity.Examples.MutationKills.BackendCalldataPackets.packedViews_unknown_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms packedViews_unknown_key

end Solidity.Examples.MutationKills.BackendCalldataPackets
