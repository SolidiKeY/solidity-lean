import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.Benchmark.Algorithms.LeafKit

/-!
# Binary search in a sorted array

Source: Cormen et al., *Introduction to Algorithms*, 3rd edition (2009),
exercise 2.3-5. Adaptation: half-open interval and overflow-safe midpoint;
the array length denotes absence. No uniqueness of equal keys is assumed.
`search` is the exercise's loop with its early `return`; `lowerBound` is the
standard return-free lower-bound variant (the leftmost insertion point, as
C++ `std::lower_bound`), specified by the two sides of the returned index.
Its step leaf is past one declaration's heartbeats even for `algo_leaf`, so
the passes are staged, one `lowerBoundStepN` each, the loop body set aside
(`generalize`) while the rest is evaluated.
-/
namespace Solidity.Examples.Benchmark.Algorithms.BinarySearch

def BinarySearch : Contract := contract!{
  requires \forall uint i; \forall uint j; i < j && j < xs.length -> xs[i] <= xs[j];
  ensures \result <= xs.length;
  ensures \result < xs.length -> xs[\result] == key;
  ensures \result == xs.length -> (\forall uint j; j < xs.length -> xs[j] != key);
  function search(uint[] memory xs, uint key) public pure returns (uint) {
    uint lo = 0; uint hi = xs.length;
    /// @custom:key invariant lo <= hi && hi <= xs.length
    /// @custom:key invariant \forall uint j; j < lo -> xs[j] < key
    /// @custom:key invariant \forall uint j; hi <= j && j < xs.length -> key < xs[j]
    /// @custom:key decreases hi - lo
    while (lo < hi) {
      uint mid = lo + (hi - lo) / 2;
      if (xs[mid] < key) { lo = mid + 1; }
      else { if (key < xs[mid]) { hi = mid; } else { return mid; } }
    }
    return xs.length;
  }
  requires \forall uint i; \forall uint j; i < j && j < xs.length -> xs[i] <= xs[j];
  ensures \result <= xs.length;
  ensures \forall uint j; j < \result -> xs[j] < key;
  ensures \forall uint j; \result <= j && j < xs.length -> key <= xs[j];
  function lowerBound(uint[] memory xs, uint key) public pure returns (uint) {
    uint lo = 0; uint hi = xs.length;
    /// @custom:key invariant lo <= hi && hi <= xs.length
    /// @custom:key invariant \forall uint j; j < lo -> xs[j] < key
    /// @custom:key invariant \forall uint j; hi <= j && j < xs.length -> key <= xs[j]
    /// @custom:key decreases hi - lo
    while (lo < hi) {
      uint mid = lo + (hi - lo) / 2;
      if (xs[mid] < key) { lo = mid + 1; } else { hi = mid; }
    }
    return lo;
  }
}

local instance : InContract := ⟨BinarySearch⟩
open scoped Scoped

/-- Unknown.  The early `return mid` lowers to a flag and a
result slot the loop invariant cannot name, so after the returning iteration
the exit leaf knows nothing about the slot: the same gap as `find` in
`LinearSearch.lean`. -/
def correctnessTarget := spec!{ search }

/-- `lowerBound`'s walk, its three leaves handed back. -/
def lowerBoundLeaves :
    (Init : Prop) ×' (Step : Prop) ×' (Exit : Prop) ×' (Init → Step → Exit → ⊢ spec!{ lowerBound }) := by
  apply PSigma.mk; apply PSigma.mk; apply PSigma.mk; intro init step exit
  sol_prove
  case leaf1 => sol_leaf_keep; exact init
  case leaf2 => sol_leaf_keep; exact step
  case leaf3 => sol_leaf_keep; exact exit

/-- The initialization: an empty prefix and an empty suffix. -/
theorem lowerBound_init : lowerBoundLeaves.1 := by
  algo_leaf
  exact ⟨fun _ => Int.le_refl _, fun h => h (uint_nonneg _), fun n n0 _ h => by omega,
    fun n _ _ h1 h2 => absurd (h1 (Decidable.not_not.mp h2)) (Int.not_lt.mpr (Decidable.not_not.mp h2))⟩

/-- The step leaf with all but the loop body evaluated (`algo_leaf`'s first
pass), the body's six updates set aside as `φ`. -/
def lowerBoundStep1 : (P : Prop) ×' (P → lowerBoundLeaves.2.1) := by
  apply PSigma.mk; intro p
  show Fml.Valid _
  sol_close_unwrap_th
  intro σ
  generalize hφ : Fml.upd _ _ (Fml.upd _ _ (Fml.upd _ _ (Fml.upd _ _ (Fml.upd _ _
    (Fml.upd _ _ (Fml.and _ _)))))) = φ
  sol_close_eval; subst hφ; revert σ; exact p

/-- Its write facts outside the body. -/
def lowerBoundStep2 : (P : Prop) ×' (P → lowerBoundStep1.1) := by
  apply PSigma.mk; intro p σ
  generalize hφ : Fml.upd _ _ (Fml.upd _ _ (Fml.upd _ _ (Fml.upd _ _ (Fml.upd _ _
    (Fml.upd _ _ (Fml.and _ _)))))) = φ
  sol_close_facts; subst hφ; revert σ; exact p

/-- The body evaluated. -/
def lowerBoundStep3 : (P : Prop) ×' (P → lowerBoundStep2.1) := by
  apply PSigma.mk; intro p σ; sol_close_eval; revert σ; exact p

/-- The body's write facts. -/
def lowerBoundStep4 : (P : Prop) ×' (P → lowerBoundStep3.1) := by
  apply PSigma.mk; intro p σ; sol_close_facts; revert σ; exact p

/-- The reads. -/
def lowerBoundStep5 : (P : Prop) ×' (P → lowerBoundStep4.1) := by
  apply PSigma.mk; intro p σ
  simp (config := { maxSteps := 400000 }) only [close_rw_s, close_rw_s_last]
  revert σ; exact p

/-- The value under two equal `some`s. -/
theorem some_val {a : PrimTy.uint.Denote} {n : Int} {h} (e : some a = some ⟨n, h⟩) : a.val = n := by
  cases e; rfl

/-- The step: `xs[mid] < key` moves `lo` past `mid`, else `hi` down to it;
sortedness carries the comparison to the rest of the prefix or suffix. -/
theorem lowerBound_step : lowerBoundLeaves.2.1 := by
  refine lowerBoundStep1.2 (lowerBoundStep2.2 (lowerBoundStep3.2 (lowerBoundStep4.2
    (lowerBoundStep5.2 fun σ => ?_))))
  sol_close_landed
  intros
  rename_i key _ _ _ _ _ _ hsorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hle hlohi hlow hhigh
    _ hlt _ _ _ _ _ _ _ _ _ _ hsub _ _ _ _ _ _ hM0 hM1 _ _ _ _ _ _ n2 _ _ hread _ _ _ n1 _ _ hlo
    n _ _ hhi _ _ _
  simp only [Int.tdiv_eq_ediv_of_nonneg hsub] at hM0 hM1 hread hlo hhi
  have hlh := Decidable.not_not.mp hlohi
  have hlen := hle hlh
  generalize hM : (b ⟨_, Idx.here.there⟩).val +
    ((b ⟨_, Idx.here⟩).val - (b ⟨_, Idx.here.there⟩).val) / 2 = M at hM0 hM1 hread hlo hhi
  have hMl : (b ⟨_, Idx.here.there⟩).val ≤ M ∧ M < (b ⟨_, Idx.here⟩).val := by omega
  have hu : CloseS.uintOf M = ⟨M, CloseS.inRange_uint_of hM0 hM1⟩ :=
    Subtype.ext (CloseS.uintOf_val ⟨hM0, hM1⟩)
  rw [hu] at hread
  by_cases hc : n2 < key
  · simp only [hc, decide_true, cond_true] at hlo hhi
    split at hlo
    rotate_left
    · cases hlo
    rename_i hr
    have e1 := some_val hlo
    rw [CloseS.uintOf_val hr] at e1
    have e2 := some_val hhi
    subst e1 e2
    refine ⟨by omega, by omega, fun k k0 k1 hk => ?_, hhigh⟩
    by_cases hk' : k < M
    · obtain ⟨a, ha, a1, ha1, hle1⟩ := hsorted k k0 k1 M hM0 hM1 hk' (by omega)
      cases ha1.symm.trans hread
      exact ⟨a, ha, Int.lt_of_le_of_lt hle1 hc⟩
    · obtain rfl : k = M := by omega
      exact ⟨_, hread, hc⟩
  · simp only [hc, decide_false, cond_false] at hlo hhi
    have e1 := some_val hlo
    have e2 := some_val hhi
    rw [CloseS.uintOf_val ⟨hM0, hM1⟩] at e2
    subst e1 e2
    refine ⟨by omega, by omega, hlow, fun k k0 k1 hk1 hk2 => ?_⟩
    have hMk := Decidable.not_not.mp hk2
    have hkl := hk1 hMk
    by_cases hk' : M < k
    · obtain ⟨a, ha, a1, ha1, hle1⟩ := hsorted M hM0 hM1 k k0 k1 hk' (by omega)
      cases ha.symm.trans hread
      exact ⟨a1, ha1, Int.le_trans (Int.not_lt.mp hc) hle1⟩
    · obtain rfl : k = M := by omega
      exact ⟨_, hread, Int.not_lt.mp hc⟩

/-- The exit: at `lo == hi` the suffix clause is the third `ensures`. -/
theorem lowerBound_exit : lowerBoundLeaves.2.2.1 := by
  algo_leaf
  rename_i b hle hlohi hlow hhigh _ hge _ _
  have hlh := Decidable.not_not.mp hlohi
  have hlen := hle hlh
  exact ⟨by omega, fun n n0 n1 h1 h2 => hhigh n n0 n1 (fun _ => h2) (fun h => h (by omega))⟩

/-- `lowerBound`: proved, the three clauses. -/
theorem spec_lowerBound : ⊢ spec!{ lowerBound } :=
  lowerBoundLeaves.2.2.2 lowerBound_init lowerBound_step lowerBound_exit

end Solidity.Examples.Benchmark.Algorithms.BinarySearch
