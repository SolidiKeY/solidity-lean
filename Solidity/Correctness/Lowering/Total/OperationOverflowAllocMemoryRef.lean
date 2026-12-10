import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

/-! The staged allocation primitive for storage copies returning an allocated reference. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.MemoryReferenceAllocation

variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}

private def referenceAt (D : Source.Layout) (τ : Source.STy) (address : Nat) :
    Source.R (Source.Val D τ) :=
  if memory : τ.loc? = some .memory then .ok (.memRef memory address)
  else .error (.stuck "memory reference type")

/-- The active heap is updated before the location check, including on a type error.
Outer absence records a missing active heap in the staged registry. -/
def allocMemoryRef (s : StageState E Γ) (data : SData E.layout τ) :
    Option (Except (StageHalt E) (SVal E.layout τ) × StageState E Γ) := do
  let (address, spaces) ← s.core.spaces.allocActive ⟨τ, data⟩
  let result := referenceAt E.layout τ address
  return ((result.map embed).mapError StageHalt.source, { s with core := s.core.setSpaces spaces })

private theorem source_allocRef_run (s : Source.EMState E Γ) (data : Source.Data E.layout τ) :
    (Source.allocRef data).run s =
      (referenceAt E.layout τ (s.2.heap.alloc ⟨τ, data⟩).2,
        (s.1, { s.2 with heap := (s.2.heap.alloc ⟨τ, data⟩).1 })) := by
  unfold Source.allocRef
  rw [Source.Hoare.run_bind, source_alloc_run]
  simp only [referenceAt]
  split <;> rfl

/-- Related data receives the same fresh address, with the same result and
all other state retained. The complete reached heaps also agree on a type error. -/
theorem allocMemoryRef_source (s : StageState E Γ) (original : Source.EMState E Γ)
    (heap : HeapView E) (present : s.core.spaces.get s.core.spaces.active = some heap)
    (related : HeapRep heap original.2.heap) (data : SData E.layout τ)
    (sourceData : Source.Data E.layout τ) (dataRelated : DataRep E.layout data sourceData) :
    let source := (Source.allocRef sourceData).run original
    let extended := (heap.alloc ⟨τ, data⟩).1
    allocMemoryRef s data = some
      ((source.1.map embed).mapError StageHalt.source,
        { s with core := s.core.setSpaces (s.core.spaces.replaceActive extended) }) ∧
      HeapRep extended source.2.2.heap ∧
      source.2 = (original.1, { original.2 with heap := source.2.2.heap }) := by
  dsimp only
  rw [source_allocRef_run]
  obtain ⟨sameAddress, heaps⟩ := heapRep_alloc related data sourceData dataRelated
  refine ⟨?_, heaps, rfl⟩
  simp only [allocMemoryRef, allocActive_run _ heap _ present, bind, Option.bind, pure, Pure.pure]
  rw [sameAddress]

theorem allocMemoryRef_keeps_inactive (s reached : StageState E Γ)
    (data : SData E.layout τ) (result : Except (StageHalt E) (SVal E.layout τ))
    (allocated : allocMemoryRef s data = some (result, reached)) :
    reached.core.spaces.active = s.core.spaces.active ∧
      reached.core.spaces.next = s.core.spaces.next ∧
      ∀ id, id ≠ s.core.spaces.active → reached.core.spaces.get id = s.core.spaces.get id := by
  cases present : s.core.spaces.get s.core.spaces.active with
  | none => simp [allocMemoryRef, HeapSpaces.allocActive, present] at allocated
  | some heap =>
    simp only [allocMemoryRef, allocActive_run _ heap _ present, bind, Option.bind, pure, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at allocated
    obtain ⟨_, rfl⟩ := allocated
    exact ⟨rfl, rfl, fun id other => replace_other _ _ id other⟩

/-- Reachable registries always have an active heap for this primitive. -/
theorem allocMemoryRef_reachable (s : StageState E Γ) (data : SData E.layout τ)
    (stack : List Nat) (reachable : HeapSpaceReachable s.core.spaces stack) :
    (allocMemoryRef s data).isSome = true := by
  obtain ⟨heap, present, _, _⟩ := space_reachable_active reachable
  simp only [allocMemoryRef, allocActive_run _ heap _ present, bind, Option.bind, pure,
    Pure.pure, Option.isSome_some]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.MemoryReferenceAllocation
