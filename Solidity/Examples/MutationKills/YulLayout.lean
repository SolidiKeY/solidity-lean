import Solidity.Yul.Layout.Main

/-!
# Mutation kills: the generic Yul layout vocabulary

Each declaration is a law, or a small checked layout, of a definition of `Yul/Layout/Alloc.lean`,
`Geometry.lean`, `Shared/Recursive.lean` or `Shared/Vocabulary.lean` that one small change of the
definition breaks, where the modules that use the definition still checked. The docstrings name
the change.
-/

namespace Solidity.Examples.MutationKills.YulLayout

open Solidity.Goals.Shrink
open Solidity.Yul.Views
open Solidity.Yul.Layout

/-! ## Storage slots (solc, "Layout of State Variables in Storage") -/

/-- Every element of a packed scalar array lies in a slot the array counts: `32 / w` elements
share a slot and a part slot is a slot.
Mutant: `Layout.slots` of a scalar array does not round up. -/
theorem packedArray_slot_lt {w : Nat} (pos : 0 < w) (le : w ≤ 32) {n i : Nat} (h : i < n) :
    i / (32 / w) < Layout.slots (.fixedArray (.scalar w) n) := by
  have k : 0 < 32 / w := Nat.div_pos le pos
  simp only [Layout.slots]
  rw [Nat.div_lt_iff_lt_mul k]
  have := Nat.lt_div_mul_add (a := n + 32 / w - 1) k
  omega

/-- `uint128[3][2]` takes four slots: each inner array starts a slot and fills two.
Mutant: `Layout.slots` of an array of aggregates counts one slot per element. -/
theorem nestedArray_slots : Layout.slots (.fixedArray (.fixedArray (.scalar 16) 3) 2) = 4 := rfl

/-- A struct takes whole slots, the fewest that hold its members.
Mutant: `Layout.slots` of a struct does not round up. -/
theorem struct_slots (fs : List Layout) :
    Layout.memberEnd fs 0 ≤ 32 * Layout.slots (.struct fs) ∧
      32 * Layout.slots (.struct fs) < Layout.memberEnd fs 0 + 32 := by
  simp only [Layout.slots]
  omega

/-- A scalar, a dynamic array, `bytes` and a mapping each take one slot of their own.
Mutants: `Layout.slots` is `2` for `bytes`, `0` for a dynamic array or a mapping. -/
theorem head_slots (w : Nat) (e : Layout) :
    Layout.slots (.scalar w) = 1 ∧ Layout.slots (.dynArray e) = 1 ∧
      Layout.slots .bytes = 1 ∧ Layout.slots (.mapping e) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A scalar member after the members `fs` is placed by `packedStart` at the end of `fs`.
Mutants: `memberStart` puts a scalar at the cursor, does not pack after a scalar, or counts the
slots of an aggregate as bytes; `memberEnd` forgets the gap before a scalar that does not fit or
does not start an aggregate at a fresh slot. -/
theorem memberStart_scalar (w : Nat) : ∀ (fs : List Layout) (c : Nat),
    Layout.memberStart (fs ++ [.scalar w]) c fs.length = packedStart (Layout.memberEnd fs c) w
  | [], _ => rfl
  | f :: fs, c => by
    cases f <;> simp only [List.cons_append, List.length_cons, Layout.memberStart,
      Layout.memberEnd, memberStart_scalar w fs]

/-- A member that is not a scalar starts at a fresh slot, not before the cursor.
Mutant: `memberStart` puts it at the cursor. -/
theorem aggregate_fresh_slot (f : Layout) (fs : List Layout) (c : Nat) (h : ∀ w, f ≠ .scalar w) :
    Layout.memberStart (f :: fs) c 0 % 32 = 0 ∧ c ≤ Layout.memberStart (f :: fs) c 0 := by
  cases f with
  | scalar w => exact absurd rfl (h w)
  | _ =>
    simp only [Layout.memberStart]
    omega

/-- The members of `struct { uint128; uint160; uint64; bytes; uint8 }` start at slot 0, slot 1,
byte 20 of slot 1, slot 2 and slot 3, and the struct takes four slots, as solc lays it out. -/
theorem struct_members :
    let fs : List Layout := [.scalar 16, .scalar 20, .scalar 8, .bytes, .scalar 1]
    (List.range 5).map (Layout.memberStart fs 0) = [0, 32, 52, 64, 96] ∧
      Layout.slots (.struct fs) = 4 := by
  decide

/-! ## Slot views and cells -/

/-- The slots written to a region are the slots read from it, for every region.
Mutants: `Phys.slots`, or `Phys.withSlots`, sends the memory region to the transient slots. -/
theorem slots_withSlots (m : Phys) (r : Region) (s : SlotView) : (m.withSlots r s).slots r = s := by
  cases r <;> rfl

/-- The memory region has no slots: such a cell holds nothing. Mutant: it holds `1`. -/
theorem byte_memory_slot (m : Phys) (w : Roadmap.Word) (b : Nat) :
    m.byte (.slot .memory w b) = 0 := rfl

/-- A field that does not fit its slot is kept in the low bytes, the model's own convention
(solc never places one there). Mutant: `slotField` keeps it in the high bytes. -/
theorem slotField_unfit {w o : Nat} (pos : 0 < w) (le : w ≤ 32) (over : 32 < o + w) :
    slotField w o = some ⟨0, w, pos, by omega⟩ := by
  unfold slotField
  rw [dif_neg (by omega), dif_pos ⟨pos, le⟩]

/-! ## Memory -/

/-- A mapping counts as one word inline, though no memory object holds one.
Mutant: `memSize` of a mapping is `0`. -/
theorem memSize_mapping (v : Layout) : memSize (.mapping v) = 32 := rfl

/-- Past the last member the offset is the end of the struct.
Mutant: `memberOffset` keeps adding a word per missing member. -/
theorem memberOffset_past : ∀ (fs : List Layout) (i : Nat), fs.length ≤ i →
    memberOffset fs i = memSizes fs
  | [], _, _ => rfl
  | _ :: fs, i + 1, h => by
    simp only [memberOffset, memSizes, memberOffset_past fs i (Nat.le_of_succ_le_succ h)]

/-- An array whose length is not a word is refused, never left unwritten.
Mutant: `allocAt` returns the machine unchanged. -/
theorem allocAt_long (P : Params) (e : Layout) (a : Nat) (xs : List Tree) (m : Phys)
    (long : 2 ^ 256 ≤ xs.length) : allocAt P (.dynArray e) a (.node xs) m = none := by
  simp only [allocAt, if_neg (Nat.not_lt.mpr long)]

/-- The weight of a `bytes` value is its two header words and its bytes; a mapping value, which
memory never holds, weighs nothing. Mutants: `3 + bs.length`; `1` for a mapping. -/
theorem weight_leaves (bs : List UInt8) (f : Roadmap.Word → Option Tree) :
    Tree.weight (.blob bs) = 2 + bs.length ∧ Tree.weight (.keyed f) = 0 := by
  simp only [Tree.weight, and_self]

/-! ## The recursive view -/

/-- A mapping value fits when each entry it holds fits the value layout.
Mutants: every mapping value fits; none does. -/
theorem fits_mapping (v : Layout) (f : Roadmap.Word → Option Tree) :
    Layout.Fits (.mapping v) (.keyed f) ↔ ∀ k t, f k = some t → v.Fits t := by
  simp only [Layout.Fits]

/-- A mapping is not assignable whole, so it has no written footprint.
Mutant: `cellsT` of a tree that does not match its layout is every cell. -/
theorem cellsT_mapping (V : Geometry) (P : Params) (v : Layout) (l : Loc) (t : Tree) (m : Phys)
    (c : Cell) : ¬ V.cellsT P (.mapping v) l t m c := by
  simp only [Geometry.cellsT, not_false_eq_true]

/-- A written scalar reads back with no separation premise: it has no parts to overlap.
Mutant: `Separated` is false of scalars, which leaves `write_read` without content for them. -/
theorem scalar_write_read (P : Params) (w : Nat) (l : Loc) (t : Tree) (m m' : Phys)
    (fits : (Layout.scalar w).Fits t) (h : view.geometry.write P (.scalar w) l t m = some m') :
    view.geometry.read P (.scalar w) l m' = some t :=
  view_laws.write_read P _ l t m m' fits h (by simp only [Geometry.Separated])

/-- info: 'Solidity.Examples.MutationKills.YulLayout.packedArray_slot_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms packedArray_slot_lt
/-- info: 'Solidity.Examples.MutationKills.YulLayout.nestedArray_slots' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms nestedArray_slots
/-- info: 'Solidity.Examples.MutationKills.YulLayout.struct_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms struct_slots
/-- info: 'Solidity.Examples.MutationKills.YulLayout.head_slots' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms head_slots
/-- info: 'Solidity.Examples.MutationKills.YulLayout.memberStart_scalar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms memberStart_scalar
/-- info: 'Solidity.Examples.MutationKills.YulLayout.aggregate_fresh_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms aggregate_fresh_slot
/-- info: 'Solidity.Examples.MutationKills.YulLayout.struct_members' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms struct_members
/-- info: 'Solidity.Examples.MutationKills.YulLayout.slots_withSlots' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms slots_withSlots
/-- info: 'Solidity.Examples.MutationKills.YulLayout.byte_memory_slot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms byte_memory_slot
/-- info: 'Solidity.Examples.MutationKills.YulLayout.slotField_unfit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slotField_unfit
/-- info: 'Solidity.Examples.MutationKills.YulLayout.memSize_mapping' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms memSize_mapping
/-- info: 'Solidity.Examples.MutationKills.YulLayout.memberOffset_past' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms memberOffset_past
/-- info: 'Solidity.Examples.MutationKills.YulLayout.allocAt_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms allocAt_long
/-- info: 'Solidity.Examples.MutationKills.YulLayout.weight_leaves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weight_leaves
/-- info: 'Solidity.Examples.MutationKills.YulLayout.fits_mapping' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fits_mapping
/-- info: 'Solidity.Examples.MutationKills.YulLayout.cellsT_mapping' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cellsT_mapping
/-- info: 'Solidity.Examples.MutationKills.YulLayout.scalar_write_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scalar_write_read

end Solidity.Examples.MutationKills.YulLayout
