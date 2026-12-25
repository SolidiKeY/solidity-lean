import Solidity.Storage.Representation.GraphRepresentation

/-!
# Mutation kills: typed storage and storage words

Each theorem is about a definition of `Storage/Representation/` that one small change
breaks, where the modules using the definition still checked.  The docstrings name the change.
-/

namespace Solidity.MutationKillsStorageRepresentation

open Solidity.Storage.Representation

private def seven : PrimTy.uint.Denote := ⟨7, by decide⟩
private def nine : PrimTy.uint.Denote := ⟨9, by decide⟩
private def oneVar : Contract := { vars := [("x", Ty.uint)] }

/-- A contract whose one variable `x` holds `7` is not represented by words that are all `9`.
Mutant: `StoreRep` holds as soon as some words represent the storage. -/
theorem storeRep_wrong_words :
    ¬ StoreRep (C := oneVar) (.cons (.prim seven) .nil) [.word] (.root 0) (fun _ => nine) := by
  intro h
  cases h with
  | cons _ _ _ _ _ _ head _ =>
    have bad : (9 : Int) = 7 := congrArg Subtype.val (scalar_read head)
    omega

open Solidity.Storage.Representation.Graph

variable {n : Nat} {G : TypeGraph.Schema n} {p : PrimTy} {m : TypeGraph.FixedSize}

private theorem split_offset {i i' j j' m : Nat} (hj : j < m) (hj' : j' < m)
    (h : i * m + j = i' * m + j') : i = i' ∧ j = j' := by
  have hm : 0 < m := by omega
  have hd := congrArg (· / m) h
  simp only [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
    Nat.add_zero] at hd
  subst hd
  exact ⟨rfl, by omega⟩

/-- In a dynamic array of `m`-slot arrays, `a[i][j]` and `a[i'][j']` share a slot only when
the indices agree.  Mutant: `stepLoc` puts element `i` at slot `i`, whatever its size. -/
theorem index_fixed_separate (i i' j j' : TypeGraph.Index) (l : Storage.Loc)
    (hj : j.val < m.val) (hj' : j'.val < m.val)
    (h : pathLoc (G := G) (A := .array (.fixed (.prim p) m)) (B := .prim p)
        (.cons (.index i) (.cons (.fixed j) .nil)) l =
      pathLoc (G := G) (A := .array (.fixed (.prim p) m)) (B := .prim p)
        (.cons (.index i') (.cons (.fixed j') .nil)) l) : i = i' ∧ j = j' := by
  simp only [pathLoc, stepLoc, inlineSize_fixed, inlineSize_prim, Nat.mul_one, Storage.Loc.add,
    Storage.Loc.data.injEq, true_and] at h
  obtain ⟨hi, hk⟩ := split_offset hj hj' h
  exact ⟨Fin.ext hi, Fin.ext hk⟩

/-- In a fixed array of `m`-slot arrays, `a[i][j]` and `a[i'][j']` share a slot only when
the indices agree.  Mutant: `stepLoc` moves element `i` by `i` slots, whatever its size. -/
theorem fixed_fixed_separate {k : TypeGraph.FixedSize} (i i' j j' : TypeGraph.Index) (l : Storage.Loc)
    (hj : j.val < m.val) (hj' : j'.val < m.val)
    (h : pathLoc (G := G) (A := .fixed (.fixed (.prim p) m) k) (B := .prim p)
        (.cons (.fixed i) (.cons (.fixed j) .nil)) l =
      pathLoc (G := G) (A := .fixed (.fixed (.prim p) m) k) (B := .prim p)
        (.cons (.fixed i') (.cons (.fixed j') .nil)) l) : i = i' ∧ j = j' := by
  simp only [pathLoc, stepLoc, inlineSize_fixed, inlineSize_prim, Nat.mul_one, Storage.Loc.add_add] at h
  have offsets : i.val * m.val + j.val = i'.val * m.val + j'.val := by
    cases l <;> simp only [Storage.Loc.add, Storage.Loc.root.injEq, Storage.Loc.hash.injEq, Storage.Loc.data.injEq, true_and] at h <;>
      omega
  obtain ⟨hi, hk⟩ := split_offset hj hj' offsets
  exact ⟨Fin.ext hi, Fin.ext hk⟩

/-- No words represent a query of a fixed array at its own size.
Mutant: `StepSupported` allows the index `m` in an array of `m` elements. -/
theorem fixed_size_index_rejected (source : TypeGraph.Value G (.fixed (.prim p) m))
    (i : TypeGraph.Index) (hi : i.val = m.val) (l : Storage.Loc) (w : Store) :
    ¬ Represented source [.word (.cons (.fixed i) .nil)] l w := by
  intro h
  have supported : i.val < m.val ∧ True := (h _ (List.mem_singleton.mpr rfl)).1
  omega

end Solidity.MutationKillsStorageRepresentation
/-- info: 'Solidity.MutationKillsStorageRepresentation.storeRep_wrong_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.storeRep_wrong_words
/-- info: 'Solidity.MutationKillsStorageRepresentation.index_fixed_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.index_fixed_separate
/-- info: 'Solidity.MutationKillsStorageRepresentation.fixed_fixed_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.fixed_fixed_separate
/-- info: 'Solidity.MutationKillsStorageRepresentation.fixed_size_index_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.fixed_size_index_rejected
