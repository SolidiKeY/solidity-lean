import Solidity.Storage.Representation.GraphLayout
import Solidity.Storage.Representation.Transport

/-!
# Mutation kills: typed storage and storage words

Each theorem states a fact about `StoreRep`, `FiniteRun` or `stepLoc` that one small change
of the definition makes false.  When the mutants were run no statement excluded these changes:
`StoreRep` had no user then, and the other changes only broke steps inside proofs of statements that stay true.
The docstrings name the change.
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

/-- A hash function that reaches the word count `N` gives no finite run, even when no location
is touched.  Mutant: `FiniteRun.hash_bound` is `H p ≤ N`. -/
theorem finiteRun_hash_at_bound {N L R : Nat} {H : Storage.Pre → Nat} {P : List Storage.Pre}
    {xs : List Storage.Loc} (q : Storage.Pre) (at_bound : H q = N) :
    ¬ FiniteRun N L R H P xs := fun run =>
  Nat.lt_irrefl N (at_bound ▸ run.hash_bound q)

/-- Regions one slot longer than the words there are give no finite run, even when no location
is touched.  Mutant: `FiniteRun.region_bound` is `L ≤ N + 1`. -/
theorem finiteRun_region_past_bound {N R : Nat} {H : Storage.Pre → Nat} {P : List Storage.Pre}
    {xs : List Storage.Loc} : ¬ FiniteRun N (N + 1) R H P xs := fun run =>
  Nat.not_succ_le_self N run.region_bound

open Solidity.Storage.Representation.Graph

variable {n : Nat} {G : TypeGraph.Schema n} {p : PrimTy} {m : TypeGraph.FixedSize}

/-- In a fixed array of `m`-element fixed arrays of a primitive type, `a[i][j]` and `a[i'][j']`
with `j, j' < m` share a slot only when the indices agree.  Mutant: the `fixed` case of `stepLoc`
moves element `i` by `i` slots, whatever its size. -/
theorem fixed_fixed_separate {k : TypeGraph.FixedSize} (i i' j j' : TypeGraph.Index)
    (l : Storage.Loc) (hj : j.val < m.val) (hj' : j'.val < m.val)
    (h : pathLoc (G := G) (A := .fixed (.fixed (.prim p) m) k) (B := .prim p)
        (.cons (.fixed i) (.cons (.fixed j) .nil)) l =
      pathLoc (G := G) (A := .fixed (.fixed (.prim p) m) k) (B := .prim p)
        (.cons (.fixed i') (.cons (.fixed j') .nil)) l) : i = i' ∧ j = j' := by
  simp only [pathLoc, stepLoc, inlineSize_fixed, inlineSize_prim, Nat.mul_one,
    Storage.Loc.add_add] at h
  have offsets : i.val * m.val + j.val = i'.val * m.val + j'.val := by
    cases l <;> simp only [Storage.Loc.add, Storage.Loc.root.injEq, Storage.Loc.hash.injEq,
      Storage.Loc.data.injEq, true_and] at h <;> omega
  have hi : i.val = i'.val := Storage.index_eq_of_mul_add hj hj' offsets
  rw [hi] at offsets
  exact ⟨Fin.ext hi, Fin.ext (Nat.add_left_cancel offsets)⟩

end Solidity.MutationKillsStorageRepresentation

/-- info: 'Solidity.MutationKillsStorageRepresentation.storeRep_wrong_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.storeRep_wrong_words
/-- info: 'Solidity.MutationKillsStorageRepresentation.finiteRun_hash_at_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.finiteRun_hash_at_bound
/-- info: 'Solidity.MutationKillsStorageRepresentation.finiteRun_region_past_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.finiteRun_region_past_bound
/-- info: 'Solidity.MutationKillsStorageRepresentation.fixed_fixed_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsStorageRepresentation.fixed_fixed_separate
