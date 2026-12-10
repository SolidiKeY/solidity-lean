import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.RelatedMemoryReads
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open Solidity.Correctness.Lowering.Unchecked (ResultRel)

example (D : Layout) (xs : SDataList D σs) (ys : Source.DataList D σs)
    (h : DataListRep D xs ys) (i : Nat) (τ : STy) :
    ResultRel (DataRep D) (xs.nth i τ) (ys.nth i τ) := dataListRep_nth h i τ

example (D : Layout) (x : SData D σ) (y : Source.Data D σ) (h : DataRep D x y)
    (i : Nat) (τ : STy) :
    (x.element i τ).map project = ((embedData y).element i τ).map project :=
  dataRep_element h i τ

example (E : Env) (heap : HeapView E) (original : Source.Heap E.layout)
    (hh : HeapRep heap original) (a i : Nat) (τ : STy) :
    (heap.element a i τ).map project =
      ((HeapView.ofHeap original).element a i τ).map project := heapRep_element hh a i τ

example (E : Env) (s : EMState E Γ) (heap : HeapView E) (hh : HeapRep heap s.2.heap)
    (a i : Nat) (τ : STy) :
    let r := (Source.memElem a i τ : EM E Γ _).run s
    ((heap.element a i τ).map project, s) = (r.1.map some, r.2) :=
  element_related_run s heap hh a i τ

/-- Inspect the actual reached heap after either outcome of a preceding write. -/
example (E : Env) (s : EMState E Γ) (a i b j : Nat) (w : Source.Val E.layout τ) (ρ : STy) :
    let first := (Source.memSet a i w).run s
    let staged := (HeapView.ofHeap s.2.heap).setElement a i (embed w)
    let read := (Source.memElem b j ρ : EM E Γ _).run first.2
    ((staged.2.element b j ρ).map project, first.2) = (read.1.map some, read.2) :=
  element_related_run _ _ (setElement_original_run s a i w).2.1 b j ρ

/-- Actual write-then-read, with an aliasing read at the same address/index. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (w : Source.Val E.layout τ) (ρ : STy) :
    let first := (HeapView.ofHeap s.2.heap).setElement a i (embed w)
    let out : R (SVal E.layout ρ) := match first.1 with
      | .error e => .error e
      | .ok _ => first.2.element a i ρ
    let reached := ((Source.memSet a i w : EM E Γ Unit) >>= fun _ => Source.memElem a i ρ).run s
    out.map project = reached.1.map some ∧ HeapRep first.2 reached.2.2.heap ∧
      reached.2 = (s.1, { s.2 with heap := reached.2.2.heap }) :=
  setElement_then_element_run s _ (heapRep_original _) a i a i _ w (project_embed w) ρ

end Solidity.Examples.Lowering.Total.OperationOverflowReference.RelatedMemoryReads
