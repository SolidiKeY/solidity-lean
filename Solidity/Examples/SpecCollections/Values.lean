import Solidity.Calculus.SpecCollections.Values

/-!
# Finite collections of concrete values

What the operations answer on small collections, and the laws used at them.
-/

namespace Solidity.Examples.SpecCollections.Values

open Solidity.SpecCollections

/-! ## Multisets -/

/-- `{1, 1, 2}`. -/
def bag : MSet Nat := .ofList [1, 1, 2]

-- the order of a list does not matter, the multiplicity does
#guard bag = .ofList [2, 1, 1]
#guard bag ≠ .ofList [1, 2]
#guard bag.card = 3 && bag.count 1 = 2 && bag.count 3 = 0
#guard (bag.add (.ofList [1])).count 1 = 3
#guard bag.diff (.ofList [1, 3]) = .ofList [1, 2]
#guard bag.inter (.ofList [1, 2, 2]) = .ofList [1, 2]
#guard (bag.update 1 5).card = 6 && (bag.update 1 0).card = 1
#guard bag.filter (· < 2) = .ofList [1, 1]
#guard bag.map (· + 1) = .ofList [2, 2, 3]
#guard bag.all (· < 3) && !bag.all (· < 2)

/-- An update sets one multiplicity and keeps the others. -/
example (m : MSet Nat) : (m.update 1 5).count 2 = m.count 2 := by
  rw [MSet.count_update]; rfl

/-- A sum has the elements of both, and its cardinality is the sum. -/
example (m : MSet Nat) : MSet.Mem 1 (m.add bag) ∧ (m.add bag).card = m.card + 3 :=
  ⟨MSet.mem_add.2 (.inr (.head _)), MSet.card_add m bag⟩

/-- A difference stops at zero, an intersection takes the smaller multiplicity. -/
example (m : MSet Nat) : (m.diff bag).count 1 = m.count 1 - 2 ∧
    (m.inter bag).count 1 = min (m.count 1) 2 :=
  ⟨MSet.count_diff 1 m bag, MSet.count_inter 1 m bag⟩

/-- An element of the image comes from an element. -/
example (m : MSet Nat) (h : MSet.Mem 3 (m.map (· + 1))) : MSet.Mem 2 m := by
  obtain ⟨a, ha, e⟩ := MSet.mem_map.1 h
  cases e; exact ha

/-- A filter reads its condition at the elements only. -/
example : bag.filter (· < 3) = bag.filter (fun _ => true) :=
  MSet.filter_congr fun a h => by
    have h : a ∈ [1, 1, 2] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact decide_eq_true (by omega)

/-! ## Sets -/

/-- `{1, 2}`. -/
def pair : FSet Nat := .ofList [1, 2, 1]

#guard pair = .ofList [2, 1] && pair.card = 2
#guard (pair.union (.ofList [2, 3])).card = 3
#guard pair.inter (.ofList [2, 3]) = .ofList [2]
#guard pair.diff (.ofList [2, 3]) = .ofList [1]
#guard pair.image (· / 3) = .ofList [0]
#guard FSet.ofMSet bag = pair && pair.filter (· < 2) = .ofList [1]

/-- An image is no larger than the set. -/
example (f : Nat → Nat) (s : FSet Nat) : (s.image f).card ≤ (s.val.map f).card :=
  FSet.card_ofMSet_le _

/-- An element's image is in the image. -/
example (f : Nat → Nat) (s : FSet Nat) (h : FSet.Mem 1 s) : FSet.Mem (f 1) (s.image f) :=
  FSet.mem_image.2 ⟨1, h, rfl⟩

/-- Inclusion and exclusion. -/
example (s : FSet Nat) : (s.union pair).card + (s.inter pair).card = s.card + 2 :=
  FSet.card_union s pair

/-- An insertion of a new element adds one. -/
example (s : FSet Nat) (h : ¬ FSet.Mem 7 s) : (s.union (.ofList [7])).card = s.card + 1 := by
  rw [FSet.card_insert, if_neg h]

/-! ## Maps -/

/-- `{1 ↦ 10, 2 ↦ 20}`. -/
def table : FMap Nat Nat := (FMap.empty.update 1 10).update 2 20

#guard table = (FMap.empty.update 2 20).update 1 10
/-- The empty map has no value anywhere. -/
example (k : Nat) : FMap.get? FMap.empty k = (none : Option Nat) := rfl

#guard table.get? 1 = some 10 && table.get? 3 = none
#guard (table.remove 1).get? 1 = none && (table.remove 1).get? 2 = some 20
#guard (table.override (FMap.empty.update 2 21)).get? 2 = some 21
#guard table.filter (· < 2) = FMap.empty.update 1 10
#guard FMap.ofFun pair (· * 10) = table

end Solidity.Examples.SpecCollections.Values
