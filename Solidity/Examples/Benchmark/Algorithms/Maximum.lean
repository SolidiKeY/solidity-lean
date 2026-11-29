import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.Benchmark.Algorithms.LeafKit

/-!
# Maximum of a nonempty array

Source: David Gries, *The Science of Programming* (Springer, 1981),
loop-invariant method; the standard prefix-maximum scan.
Adaptation: uint256 memory array and zero-based indices; a local witness
index records where the current maximum was seen.
The natural specification says the result is an element and bounds every
input element, rather than merely asserting an upper bound.
The step leaf is past one declaration's heartbeats even for `algo_leaf`, so
its passes are staged: each `maximumStepN` runs one pass and hands back the
resulting statement, as `maximumLeaves` does for the walk.
-/
namespace Solidity.Examples.Benchmark.Algorithms.Maximum

def Maximum : Contract := contract!{
  requires xs.length > 0;
  ensures \forall uint j; j < xs.length -> xs[j] <= \result;
  ensures \exists uint j; j < xs.length && xs[j] == \result;
  function maximum(uint[] memory xs) public pure returns (uint) {
    uint m = xs[0]; uint i = 1; uint witness = 0;
    /// @custom:key invariant 1 <= i && i <= xs.length
    /// @custom:key invariant witness < i && xs[witness] == m
    /// @custom:key invariant \forall uint j; j < i -> xs[j] <= m
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (m < xs[i]) { m = xs[i]; witness = i; }
      i++;
    }
    return m;
  }
}

local instance : InContract := ⟨Maximum⟩
open scoped Scoped

/-- `maximum`'s walk, its three leaves handed back. -/
def maximumLeaves :
    (Init : Prop) ×' (Step : Prop) ×' (Exit : Prop) ×' (Init → Step → Exit → ⊢ spec!{ maximum }) := by
  apply PSigma.mk; apply PSigma.mk; apply PSigma.mk; intro init step exit
  sol_prove
  case leaf1 => sol_leaf_keep; exact init
  case leaf2 => sol_leaf_keep; exact step
  case leaf3 => sol_leaf_keep; exact exit

/-- The witness clause of the invariant, opened: its guards hold. -/
theorem inv_open {p q r s : Prop} (hw : p → (q → (r → s) ∧ (¬r → False)) ∧ (¬q → False))
    (hp : ¬p → False) : q ∧ r ∧ s :=
  have h2 := hw (Classical.byContradiction hp)
  have hq := Classical.byContradiction h2.2
  have h3 := h2.1 hq
  have hr := Classical.byContradiction h3.2
  ⟨hq, hr, h3.1 hr⟩

/-- The initialization: `xs[0]` bounds the prefix of length one. -/
theorem maximum_init : maximumLeaves.1 := by
  algo_leaf
  rename_i n h0 h1 hread _ _ _ _ _ _ _ _ _
  refine ⟨fun _ => uint_witness _ h0 h1, by omega, fun k k0 k1 hk => ?_⟩
  obtain rfl : k = 0 := by omega
  exact ⟨_, hread, Int.le_refl _⟩

/-- The step leaf evaluated (`algo_leaf`'s first pass), as its own declaration. -/
def maximumStep1 : (P : Prop) ×' (P → maximumLeaves.2.1) := by
  apply PSigma.mk; intro p
  show Fml.Valid _
  sol_close_unwrap_th
  intro σ; sol_close_eval; revert σ; exact p

/-- Its write facts. -/
def maximumStep2 : (P : Prop) ×' (P → maximumStep1.1) := by
  apply PSigma.mk; intro p σ; sol_close_facts; revert σ; exact p

/-- Its reads, first without the context. -/
def maximumStep3 : (P : Prop) ×' (P → maximumStep2.1) := by
  apply PSigma.mk; intro p σ
  simp (config := { maxSteps := 400000 }) only [close_rw_s, close_rw_s_last]
  revert σ; exact p

/-- Its reads under the context. -/
def maximumStep4 : (P : Prop) ×' (P → maximumStep3.1) := by
  apply PSigma.mk; intro p σ; sol_close_reads; revert σ; exact p

/-- The step: the new `m` is `xs[i]` or the old `m`, with its witness. -/
theorem maximum_step : maximumLeaves.2.1 := by
  refine maximumStep1.2 (maximumStep2.2 (maximumStep3.2 (maximumStep4.2 fun σ => ?_)))
  sol_close_landed
  intros
  rename_i b hw hi hall _ hlt _ _ _ _ _ n2 _ _ hread _ _ _ _ _ n1 _ _ hm _ n _ _ hwit _ _ _ _ _ hov _ _
  obtain ⟨hlen, hwi, hex⟩ := inv_open hw hi
  by_cases hc : (b ⟨_, Idx.here.there.there⟩).val < n2 <;>
    simp only [hc, decide_true, decide_false, cond_true, cond_false, Option.some.injEq] at hm hwit <;>
    replace hm := congrArg Subtype.val hm <;> replace hwit := congrArg Subtype.val hwit <;>
    dsimp only at hm hwit <;> subst hm hwit <;>
    refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, by omega⟩, by omega⟩, by omega, fun k k0 k1 hk => ?_⟩
  · exact ⟨_, hread, rfl⟩
  · by_cases hk' : k < (b ⟨_, Idx.here.there⟩).val
    · obtain ⟨a, ha, hle⟩ := hall k k0 k1 hk'
      exact ⟨a, ha, by omega⟩
    · obtain rfl : k = (b ⟨_, Idx.here.there⟩).val := by omega
      exact ⟨_, hread, Int.le_refl _⟩
  · exact hex
  · by_cases hk' : k < (b ⟨_, Idx.here.there⟩).val
    · exact hall k k0 k1 hk'
    · obtain rfl : k = (b ⟨_, Idx.here.there⟩).val := by omega
      exact ⟨_, hread, Int.not_lt.mp hc⟩

/-- The exit: at `i == xs.length` the prefix is the array and the witness attains `m`. -/
theorem maximum_exit : maximumLeaves.2.2.1 := by
  algo_leaf
  rename_i b hw hi hall _ hge _ _ _ _ _
  refine ⟨fun n h0 h1 hn => hall n h0 h1 (by omega), fun hno => ?_⟩
  obtain ⟨hlen, hlt, a, ha, he⟩ := inv_open hw hi
  have hb := (b ⟨_, Idx.here⟩).2
  have hb' := a.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at hb hb'
  exact hno _ hb.1 hb.2 (by omega) a.val hb'.1 hb'.2 ha he

/-- `maximum`: proved, both clauses. -/
theorem spec_maximum : ⊢ spec!{ maximum } :=
  maximumLeaves.2.2.2 maximum_init maximum_step maximum_exit

end Solidity.Examples.Benchmark.Algorithms.Maximum
