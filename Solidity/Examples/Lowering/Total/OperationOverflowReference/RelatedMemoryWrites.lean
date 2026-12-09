import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open Solidity.Correctness.Lowering.Unchecked (ResultRel)

example (D : Layout) (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (ys : Fin len → Source.Data D ρ)
    (hxy : ∀ j, DataRep D (xs j) (ys j)) (i : Nat)
    (v : SVal D τ) (w : Source.Val D τ) (hv : project v = some w) :
    ResultRel (DataRep D) ((SData.array (l := l) len hl xs).setElement i v)
      (sourceElementData (.array len hl ys) i w) :=
  dataRep_array_setElement len hl xs ys hxy i v w hv

example (D : Layout) (xs : SDataList D (D.fields d)) (ys : Source.DataList D (D.fields d))
    (hxy : DataListRep D xs ys) (i : Nat)
    (v : SVal D τ) (w : Source.Val D τ) (hv : project v = some w) :
    ResultRel (DataRep D) ((SData.struct (l := l) xs).setElement i v)
      (sourceElementData (.struct ys) i w) := dataRep_struct_setElement xs ys hxy i v w hv

example (D : Layout) (x : SData D σ) (y : Source.Data D σ) (h : DataRep D x y)
    (i : Nat) (v : SVal D τ) (w : Source.Val D τ) (hv : project v = some w) :
    ResultRel (DataRep D) (x.setElement i v) (sourceElementData y i w) :=
  dataRep_setElement h i v w hv

/-- The normal form is the actual Source computation, including its reached state. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (w : Source.Val E.layout τ) :
    (Source.memSet a i w).run s =
      match s.2.heap.get a with
      | none => (.error (.stuck "dangling memory reference"), s)
      | some ⟨σ, d⟩ => match sourceElementData d i w with
        | .error e => (.error e, s)
        | .ok y => (Source.heapPut a ⟨σ, y⟩).run s := source_memSet_run s a i w

example (E : Env) (s : EMState E Γ) (heap : HeapView E) (hh : HeapRep heap s.2.heap)
    (a i : Nat) (v : SVal E.layout τ) (w : Source.Val E.layout τ) (hv : project v = some w) :
    HeapStepRep s (heap.setElement a i v) ((Source.memSet a i w).run s) :=
  setElement_related_run s heap hh a i v w hv

/-- Generalization recovers the original-input law with no extra input condition. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (w : Source.Val E.layout τ) :
    HeapStepRep s ((HeapView.ofHeap s.2.heap).setElement a i (embed w))
      ((Source.memSet a i w).run s) :=
  setElement_related_run s _ (heapRep_original _) a i _ w (project_embed w)

/-- Two original-input writes use the reached heap and short-circuit on the first error. -/
example (E : Env) (s : EMState E Γ) (a i b j : Nat)
    (w : Source.Val E.layout τ) (w' : Source.Val E.layout ρ) :
    HeapStepRep s
      (let first := (HeapView.ofHeap s.2.heap).setElement a i (embed w)
       match first.1 with
       | .error e => (.error e, first.2)
       | .ok _ => first.2.setElement b j (embed w'))
      (((Source.memSet a i w : EM E Γ Unit) >>= fun _ => Source.memSet b j w').run s) :=
  setElement_then_related_run s _ (heapRep_original _) a i b j _ w (project_embed w)
    _ w' (project_embed w')

/-- In-range wide carriers participate without being replaced by original syntax. -/
example (E : Env) (s : EMState E Γ) (heap : HeapView E) (hh : HeapRep heap s.2.heap)
    (a i : Nat) :
    let t : IntTy := ⟨false, 8, by decide⟩
    HeapStepRep s (heap.setElement a i (.wideInt (declared := t) false (.int 42 (by decide))))
      ((Source.memSet a i (.int (t := t) 42 (by decide))).run s) :=
  setElement_related_run s heap hh a i _ _ (project_wide_in_range _ _ _ _ _)

/-- A second bounds error preserves the state reached by the first write, not the initial state.
The first execution equation is a local control input, not a parent success premise. -/
example (E : Env) (s reached : EMState E Γ) (a i b j len : Nat)
    (v : Source.Val E.layout τ) (w : Source.Val E.layout ρ)
    (hfirst : (Source.memSet a i v).run s = (.ok (), reached))
    (hl : ∀ m, n = some m → m = len) (xs : Fin len → Source.Data E.layout σ)
    (hg : reached.2.heap.get b = some ⟨.array l σ n, .array len hl xs⟩)
    (hj : ¬ j < len) :
    (((Source.memSet a i v : EM E Γ Unit) >>= fun _ => Source.memSet b j w).run s) =
      (.error (.revert (panicData .index)), reached) := by
  rw [Source.Hoare.run_bind, hfirst]
  simp only [source_memSet_run, hg, sourceElementData, if_neg hj]
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites
