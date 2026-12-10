import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

example (E : Env) (s : EMState E Γ) (a i : Nat) (v : Source.Val E.layout τ) :
    HeapStepRep s ((HeapView.ofHeap s.2.heap).setElement a i (embed v))
      ((Source.memSet a i v).run s) := setElement_original_run s a i v

/-- Exact error payloads and successful unit results are compared, without an outcome premise. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (v : Source.Val E.layout τ) :
    ((HeapView.ofHeap s.2.heap).setElement a i (embed v)).1 =
      ((Source.memSet a i v).run s).1 := (setElement_original_run s a i v).1

/-- Original execution retains the allocation counter on both success and failure. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (v : Source.Val E.layout τ) :
    ((Source.memSet a i v).run s).2.2.heap.next = s.2.heap.next := by
  have h := (setElement_original_run s a i v).2.1.next
  rw [← h]
  exact setElement_next _ _ _ _

/-- Every context and complete nonheap state are retained, even for an erroneous write. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (v : Source.Val E.layout τ) :
    ((Source.memSet a i v).run s).2 =
      (s.1, { s.2 with heap := ((Source.memSet a i v).run s).2.2.heap }) :=
  (setElement_original_run s a i v).2.2

example (E : Env) (s : EMState E Γ) (a : Nat) (h : s.2.heap.get a = none) :
    (Source.heapObj a : EM E Γ _).run s =
      (.error (.stuck "dangling memory reference"), s) := by
  rw [source_heapObj_run, h]

example (E : Env) (s : EMState E Γ) (a : Nat) (d : Source.Data E.layout τ)
    (h : s.2.heap.get a = some ⟨τ, d⟩) :
    (Source.heapObj a : EM E Γ _).run s = (.ok ⟨τ, d⟩, s) := by
  rw [source_heapObj_run, h]

/-- A successful array write executes the actual Source helper and changes only its heap. -/
example (E : Env) (s : EMState E Γ) (a i len : Nat)
    (hl : ∀ m, n = some m → m = len) (xs : Fin len → Source.Data E.layout τ)
    (v : Source.Val E.layout τ)
    (hg : s.2.heap.get a = some ⟨.array l τ n, .array len hl xs⟩) (hi : i < len) :
    ∃ ht : s.2.heap.ty a = some (.array l τ n),
      (Source.memSet a i v).run s = (.ok (), (s.1, { s.2 with
        heap := s.2.heap.write a (.array len hl (fun j => if j.val = i then .val v else xs j)) ht })) := by
  have ht : s.2.heap.ty a = some (.array l τ n) := by
    change (s.2.heap.get a).map Sigma.fst = _
    rw [hg]
    rfl
  refine ⟨ht, ?_⟩
  simp only [Source.memSet, Source.Hoare.run_bind, source_heapObj_run, hg]
  rw [dif_pos hi, dif_pos True.intro, source_heapPut_run, dif_pos ht]

/-- Bounds precede the supplied scalar's type check in actual Source execution. -/
example (E : Env) (s : EMState E Γ) (a i len : Nat)
    (hl : ∀ m, n = some m → m = len) (xs : Fin len → Source.Data E.layout ρ)
    (v : Source.Val E.layout τ)
    (hg : s.2.heap.get a = some ⟨.array l ρ n, .array len hl xs⟩) (hi : ¬ i < len) :
    (Source.memSet a i v).run s = (.error (.revert (panicData .index)), s) := by
  simp only [Source.memSet, Source.Hoare.run_bind, source_heapObj_run, hg]
  rw [dif_neg hi]
  rfl

/-- Actual struct success preserves all surrounding Source fields. -/
example (E : Env) (s : EMState E Γ) (a i : Nat)
    (fs ys : Source.DataList E.layout (E.layout.fields d)) (v : Source.Val E.layout τ)
    (hg : s.2.heap.get a = some ⟨.struct l d, .struct fs⟩)
    (hf : fs.setNth i (.val v) = .ok ys) :
    ∃ ht : s.2.heap.ty a = some (.struct l d),
      (Source.memSet a i v).run s =
        (.ok (), (s.1, { s.2 with heap := s.2.heap.write a (.struct ys) ht })) := by
  have ht : s.2.heap.ty a = some (.struct l d) := by
    change (s.2.heap.get a).map Sigma.fst = _
    rw [hg]
    rfl
  refine ⟨ht, ?_⟩
  simp only [Source.memSet, Source.Hoare.run_bind, source_heapObj_run, hg]
  rw [hf]
  change (Source.heapPut a ⟨.struct l d, .struct ys⟩).run s = _
  rw [source_heapPut_run, dif_pos ht]

/-- The state relation distinguishes an unchanged error from implicit rollback or cleanup. -/
example (E : Env) (s : EMState E Γ) (e : Halt) :
    HeapStepRep s (.error e, HeapView.ofHeap s.2.heap) (.error e, s) := heapStepRep_halt s e

end Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence
