import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapRepresentation
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

example (E : Env) (t : Source.Heap E.layout) : HeapRep (HeapView.ofHeap t) t :=
  heapRep_original t

example (E : Env) (s : HeapView E) (t : Source.Heap E.layout) (h : HeapRep s t) (a : Nat) :
    s.ty a = t.ty a := heapRep_ty h a

example (E : Env) (v : Source.Val E.layout τ) :
    HeapLookupRep (some ⟨τ, .val (embed v)⟩) (some ⟨τ, .val v⟩) :=
  .some (.value _ _ (project_embed v))

/-- Missing objects cannot be hidden by ordinary correspondence. -/
example (E : Env) (v : Source.Val E.layout τ) :
    ¬ HeapLookupRep (E := E) none (some ⟨τ, .val v⟩) := by intro h; cases h

/-- Successful replacement need not use the original-data constructor. -/
example (E : Env) (s : HeapView E) (t : Source.Heap E.layout) (h : HeapRep s t)
    (a : Nat) (v : Source.Val E.layout τ) (ht : t.ty a = some τ) :
    HeapRep (s.put a ⟨τ, .val (embed v)⟩).2 (t.write a (.val v) ht) :=
  heapRep_put h a _ _ (.value _ _ (project_embed v)) ht

example (E : Env) (s : HeapView E) (t : Source.Heap E.layout) (h : HeapRep s t)
    (x : SData E.layout τ) (y : Source.Data E.layout τ) (hxy : DataRep E.layout x y) :
    (s.alloc ⟨τ, x⟩).2 = (t.alloc ⟨τ, y⟩).2 ∧
      HeapRep (s.alloc ⟨τ, x⟩).1 (t.alloc ⟨τ, y⟩).1 := heapRep_alloc h x y hxy

/-- The allocated replacement retains embedded children under the same array index. -/
example (E : Env) (t : Source.Heap E.layout) (len : Nat)
    (hl : ∀ m, n = some m → m = len) (xs : Fin len → Source.Data E.layout τ) :
    HeapRep ((HeapView.ofHeap t).alloc
      ⟨.array l τ n, .array len hl (fun j => embedData (xs j))⟩).1
      (t.alloc ⟨.array l τ n, .array len hl xs⟩).1 :=
  (heapRep_alloc (heapRep_original t) _ _ (.array _ _ _ _ (fun j => dataRep_embed (xs j)))).2

/-- Missing and wrongly typed original writes retain the complete state. -/
example (E : Env) (s : EMState E Γ) (a : Nat) (y : Source.Data E.layout τ)
    (ht : s.2.heap.ty a ≠ some τ) :
    (Source.heapPut a ⟨τ, y⟩).run s = (.error (.stuck "memory write type"), s) := by
  rw [source_heapPut_run, dif_neg ht]

example (E : Env) (s : EMState E Γ) (a : Nat) (y : Source.Data E.layout τ)
    (ht : s.2.heap.ty a = some τ) :
    (Source.heapPut a ⟨τ, y⟩).run s =
      (.ok (), (s.1, { s.2 with heap := s.2.heap.write a y ht })) := by
  rw [source_heapPut_run, dif_pos ht]

/-- Exact primitive execution retains all locals and every nonheap Source field. -/
example (E : Env) (s : EMState E Γ) (a : Nat) (v : Source.Val E.layout τ) :
    let reached := (Source.heapPut a ⟨τ, .val v⟩).run s
    ((HeapView.ofHeap s.2.heap).put a ⟨τ, .val (embed v)⟩).1 = reached.1 ∧
      HeapRep ((HeapView.ofHeap s.2.heap).put a ⟨τ, .val (embed v)⟩).2 reached.2.2.heap ∧
      reached.2 = (s.1, { s.2 with heap := reached.2.2.heap }) :=
  heapRep_heapPut_run s _ (heapRep_original _) a _ _ (.value _ _ (project_embed v))

/-- Ordinary correspondence does not silently project an out-of-range pending scalar. -/
example (E : Env) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : SVal E.layout (.int t) := .wideInt false (.int 256 (by decide))
    ¬ HeapLookupRep (some ⟨.int t, .val v⟩) (some ⟨.int t, .val (.int 0 (by decide))⟩) := by
  dsimp only
  intro h
  cases h with
  | some h =>
    have hp := (dataRep_value_iff _ _).mp h
    cases hp

example (E : Env) (s : EMState E Γ) (y : Source.Data E.layout τ) :
    (Source.alloc y).run s =
      (.ok (s.2.heap.alloc ⟨τ, y⟩).2, (s.1, { s.2 with heap := (s.2.heap.alloc ⟨τ, y⟩).1 })) :=
  source_alloc_run s y

/-- Scalar allocation may use an explicit staged value rather than original-data syntax. -/
example (E : Env) (s : EMState E Γ) (v : Source.Val E.layout τ) :
    let reached := (Source.alloc (.val v)).run s
    .ok ((HeapView.ofHeap s.2.heap).alloc ⟨τ, .val (embed v)⟩).2 = reached.1 ∧
      HeapRep ((HeapView.ofHeap s.2.heap).alloc ⟨τ, .val (embed v)⟩).1 reached.2.2.heap ∧
      reached.2 = (s.1, { s.2 with heap := reached.2.2.heap }) :=
  heapRep_alloc_run s _ (heapRep_original _) _ _ (.value _ _ (project_embed v))

end Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapRepresentation
