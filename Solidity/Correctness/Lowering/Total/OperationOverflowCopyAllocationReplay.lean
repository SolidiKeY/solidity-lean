import Solidity.Correctness.Lowering.Total.OperationOverflowSourceStorageAllocationTrace
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces

/-! Replay is an ordinary-Source correspondence witness, never an evaluator
for pending staged values or a premise of the lowering request. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowAllocation
open Solidity.Backend.MemoryCopies
open OperationOverflowReference.Candidate
variable {E : Source.Env} {Γ : Source.RCtx}

/-- Addresses returned by the concrete Source allocations in order. -/
def addresses (heap : Source.Heap D) : Objects D → List Nat
  | [] => []
  | object :: rest => (heap.alloc object).2 :: addresses (heap.alloc object).1 rest

/-- Execute precisely the same typed allocations in the active staged space. -/
def replayActive (spaces : HeapSpaces E) : Objects E.layout → Option (List Nat × HeapSpaces E)
  | [] => some ([], spaces)
  | ⟨τ, data⟩ :: rest => do
      let (address, reached) ← spaces.allocActive ⟨τ, embedData data⟩
      let (tail, final) ← replayActive reached rest
      pure (address :: tail, final)

/-- Complete effective heaps remain related, with exact fresh addresses and
no change to any inactive lookup or space identity. -/
theorem replay_related (xs : Objects E.layout) (spaces : HeapSpaces E)
    (heap : HeapView E) (original : Source.Heap E.layout)
    (active : spaces.get spaces.active = some heap) (related : HeapRep heap original) :
    ∃ final reached, replayActive spaces xs = some (addresses original xs, final) ∧
      final.get final.active = some reached ∧ HeapRep reached (replay original xs) ∧
      final.active = spaces.active ∧ final.next = spaces.next ∧
      ∀ id, id ≠ spaces.active → final.get id = spaces.get id := by
  induction xs generalizing spaces heap original with
  | nil => exact ⟨spaces, heap, rfl, active, related, rfl, rfl, fun _ _ => rfl⟩
  | cons object rest ih =>
    rcases object with ⟨τ, data⟩
    have step := heapRep_alloc related (embedData data) data (dataRep_embed data)
    obtain ⟨final, reached, run, get, rep, identity, next, other⟩ :=
      ih (spaces.replaceActive (heap.alloc ⟨τ, embedData data⟩).1)
        (heap.alloc ⟨τ, embedData data⟩).1 (original.alloc ⟨τ, data⟩).1
        (replace_active spaces _) step.2
    refine ⟨final, reached, ?_, get, rep, identity, next, ?_⟩
    · simp only [replayActive, allocActive_run spaces heap _ active, bind, Option.bind,
        run, addresses, step.1, pure, Pure.pure]
    · intro id different
      exact (other id different).trans (replace_other spaces _ id different)

/-- The actual outcome and every nonheap state field are retained alongside
an exact original replay and its related complete staged heap. -/
def Corresponds {α : Type} (before : Source.EMState E Γ)
    (run : Source.R α × Source.EMState E Γ) (spaces : HeapSpaces E) : Prop :=
  ∃ (xs : Objects E.layout) (final : HeapSpaces E) (heap : HeapView E),
    run = (run.1, (before.1, {before.2 with heap := replay before.2.heap xs})) ∧
    replayActive spaces xs = some (addresses before.2.heap xs, final) ∧
    final.get final.active = some heap ∧ HeapRep heap run.2.2.heap ∧
    final.active = spaces.active ∧ final.next = spaces.next ∧
    (∀ id, id ≠ spaces.active → final.get id = spaces.get id) ∧
    AllocationExtension before run.2

theorem corresponds {α : Type} (operation : Source.EM E Γ α)
    (trace : Traced operation) (frame : AllocatesOnly operation)
    (before : Source.EMState E Γ) (spaces : HeapSpaces E) (heap : HeapView E)
    (active : spaces.get spaces.active = some heap) (related : HeapRep heap before.2.heap) :
    Corresponds before (operation.run before) spaces := by
  obtain ⟨xs, hx⟩ := trace before
  obtain ⟨final, reached, hr, hg, hp, hi, hn, ho⟩ :=
    replay_related xs spaces heap before.2.heap active related
  have preserved := frame before
  refine ⟨xs, final, reached, ?_, hr, hg, ?_, hi, hn, ho, preserved⟩
  · apply Prod.ext
    · rfl
    · rw [hx]
      exact preserved.frame
  · rw [hx] at hp
    exact hp

/-- Every loadMem horizon, including an error after child allocation. -/
theorem loadMem_corresponds (frame : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (path : Source.SPath) (before : Source.EMState E Γ) (spaces : HeapSpaces E)
    (heap : HeapView E) (active : spaces.get spaces.active = some heap)
    (related : HeapRep heap before.2.heap) :
    Corresponds before ((Source.loadMem frame fuel τ path).run before) spaces :=
  corresponds _ (loadMem_traced frame fuel τ path) (loadMem_allocates frame fuel τ path)
    before spaces heap active related

/-- Every loadElem horizon; no successful-load or projectability premise. -/
theorem loadElem_corresponds (frame : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (path : Source.SPath) (before : Source.EMState E Γ) (spaces : HeapSpaces E)
    (heap : HeapView E) (active : spaces.get spaces.active = some heap)
    (related : HeapRep heap before.2.heap) :
    Corresponds before ((Source.loadElem frame fuel τ path).run before) spaces :=
  corresponds _ (loadElem_traced frame fuel τ path) (loadElem_allocates frame fuel τ path)
    before spaces heap active related

/-- Every element traversal, retaining its actual reached heap on failure. -/
theorem loadElems_corresponds (frame : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (path : Source.SPath) (index length : Nat) (before : Source.EMState E Γ)
    (spaces : HeapSpaces E) (heap : HeapView E) (active : spaces.get spaces.active = some heap)
    (related : HeapRep heap before.2.heap) :
    Corresponds before ((Source.loadElems frame fuel τ path index length).run before) spaces :=
  corresponds _ (loadElems_traced frame fuel τ path index length)
    (loadElems_allocates frame fuel τ path index length) before spaces heap active related

/-- Every field traversal, including successful prefixes followed by a halt. -/
theorem loadFields_corresponds (frame : Source.Fr) (fuel : Nat) (types : List Source.STy)
    (path : Source.SPath) (index : Nat) (before : Source.EMState E Γ)
    (spaces : HeapSpaces E) (heap : HeapView E) (active : spaces.get spaces.active = some heap)
    (related : HeapRep heap before.2.heap) :
    Corresponds before ((Source.loadFields frame fuel types path index).run before) spaces :=
  corresponds _ (loadFields_traced frame fuel types path index)
    (loadFields_allocates frame fuel types path index) before spaces heap active related

#print axioms loadMem_corresponds
#print axioms loadElem_corresponds
#print axioms loadElems_corresponds
#print axioms loadFields_corresponds
end Solidity.Correctness.Lowering.Total.OperationOverflowAllocation
