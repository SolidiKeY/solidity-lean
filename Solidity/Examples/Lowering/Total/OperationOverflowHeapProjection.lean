import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowHeapProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def uint8 : Source.IntTy := ⟨false, 8, by decide⟩

private def pendingByte {E : Source.Env} : SData E.layout (.int uint8) :=
  .val (.wideInt false (.int 256 (by decide)))

/-- The actual native value 256 blocks projection when visible in a uint8 object. -/
theorem visiblePendingObjectBlocksProjection {E : Source.Env} :
    let h : HeapView E := ⟨Source.Heap.empty, [(0, ⟨.int uint8, pendingByte⟩)], 1⟩
    projectHeap h = none := by
  apply projectHeap_missing _ 0 (.int uint8) pendingByte rfl
  rfl

/-- A newer representable object at the same address supplies the effective
cell. The older object is still present in the raw staged overlay. -/
theorem oldPendingObjectIsShadowed {E : Source.Env} :
    let ordinary : Source.Data E.layout (.int uint8) := .val (.int 17 (by decide))
    let h : HeapView E :=
      ⟨Source.Heap.empty, [(0, ⟨.int uint8, .original ordinary⟩), (0, ⟨.int uint8, pendingByte⟩)], 1⟩
    projectHeap h = some (Source.Heap.empty.alloc ⟨.int uint8, ordinary⟩).1 := by
  apply (projectHeap_exact _ _).mpr
  refine ⟨rfl, fun a => ?_⟩
  by_cases head : a = 0
  · subst a
    exact .some (.original _)
  · simp only [HeapView.get, lookupObject, if_neg (Ne.symm head), Source.Heap.empty,
      Source.Heap.alloc, Source.Heap.get, if_neg head, Option.map_none]
    exact .none

end Solidity.Examples.Lowering.Total.OperationOverflowHeapProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectHeap_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectHeap_embed
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectHeap_missing
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowHeapProjection.visiblePendingObjectBlocksProjection
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowHeapProjection.oldPendingObjectIsShadowed
