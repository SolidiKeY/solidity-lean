import Solidity.Correctness.Lowering.Total.OperationOverflowByteCopy
import Solidity.Correctness.Lowering.Total.OperationOverflowAllocMemoryRef

/-! Storage element entry dispatch, including the reached child state on allocation or halt. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}

private def SM.allocateCopiedReference (data : SData E.layout τ) :
    SM E Γ (Option (SVal E.layout τ)) :=
  ExceptT.mk fun before =>
    match MemoryReferenceAllocation.allocMemoryRef before data with
    | none => (.ok none, before)
    | some (result, reached) => (result.map some, reached)

/-- The child is only evaluated on the reference path and consumes the same residual
fuel as Source. A staged value unavailable at that boundary is reported separately. -/
def SM.loadStorageElement (load : Nat → SM E Γ (Option (SData E.layout τ)))
    (F : Source.Fr) (p : Source.SPath) : Nat → SM E Γ (Option (SVal E.layout τ))
  | 0 => SM.halt (.source .timeout)
  | fuel + 1 =>
    if τ.byRef then do
      match ← load fuel with
      | none => pure none
      | some data => SM.allocateCopiedReference data
    else do
      let value ← SM.readAt F p τ
      pure (some value)

theorem loadStorageElement_zero (load : Nat → SM E Γ (Option (SData E.layout τ)))
    (F : Source.Fr) (p : Source.SPath) (staged : StageState E Γ) (original : Source.EMState E Γ) :
    (SM.loadStorageElement load F p 0).run staged = (.error (.source .timeout), staged) ∧
      (Source.loadElem F 0 τ p).run original = (.error .timeout, original) :=
  ⟨rfl, rfl⟩

theorem loadStorageElement_scalar_run
    (load : Nat → SM E Γ (Option (SData E.layout τ))) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (plain : τ.byRef = false) (before : StageState E Γ) :
    let read := (SM.readAt F p τ).run before
    (SM.loadStorageElement load F p (fuel + 1)).run before = (read.1.map some, read.2) := by
  simp only [SM.loadStorageElement, plain, Bool.false_eq_true, if_false, sm_bind_run]
  cases (SM.readAt F p τ).run before with
  | mk result reached => cases result <;> rfl

theorem loadStorageElement_scalar_original
    (load : Nat → SM E Γ (Option (SData E.layout τ))) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (plain : τ.byRef = false) (l : Source.Locals E.layout Γ)
    (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let original := (Source.loadElem F (fuel + 1) τ p : Source.EM E Γ _).run (l, s)
    (SM.loadStorageElement load F p (fuel + 1)).run before =
      ((original.1.map (some ∘ embed)).mapError StageHalt.source, before) := by
  dsimp only
  rw [loadStorageElement_scalar_run load F p fuel plain]
  simp only [Source.loadElem, plain, Bool.false_eq_true, if_false, readAt_original_run]
  cases ((Source.readAt F p τ : Source.EM E Γ _).run (l, s)).1 <;> rfl

/-- Describe exact staged dispatch from arbitrary child states, including refusal,
assertion, and unavailable child or heap data. -/
theorem loadStorageElement_reference_run
    (load : Nat → SM E Γ (Option (SData E.layout τ))) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (reference : τ.byRef = true) (before : StageState E Γ) :
    (SM.loadStorageElement load F p (fuel + 1)).run before =
      match (load fuel).run before with
      | (.error failure, reached) => (.error failure, reached)
      | (.ok none, reached) => (.ok none, reached)
      | (.ok (some data), reached) =>
        match MemoryReferenceAllocation.allocMemoryRef reached data with
        | none => (.ok none, reached)
        | some (result, allocated) => (result.map some, allocated) := by
  simp only [SM.loadStorageElement, reference, if_true, sm_bind_run]
  cases (load fuel).run before with
  | mk result reached =>
    cases result with
    | error _ => rfl
    | ok data => cases data <;> rfl

theorem loadStorageElement_reference_child_error
    (load : Nat → SM E Γ (Option (SData E.layout τ))) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (reference : τ.byRef = true) (before reached : StageState E Γ)
    (original sourceReached : Source.EMState E Γ) (reason : Source.Halt)
    (loaded : (load fuel).run before = (.error (.source reason), reached))
    (sourceLoaded : (Source.loadMem F fuel τ p).run original = (.error reason, sourceReached)) :
    (SM.loadStorageElement load F p (fuel + 1)).run before = (.error (.source reason), reached) ∧
      (Source.loadElem F (fuel + 1) τ p).run original = (.error reason, sourceReached) := by
  constructor
  · rw [loadStorageElement_reference_run load F p fuel reference before, loaded]
  · simp only [Source.loadElem, reference, if_true, Source.Hoare.run_bind, sourceLoaded]

/-- A related child success is allocated in the state it actually reached. Source's
allocation error still carries the resulting extended heap and reached nonheap state. -/
theorem loadStorageElement_reference_source
    (load : Nat → SM E Γ (Option (SData E.layout τ))) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (reference : τ.byRef = true) (before reached : StageState E Γ)
    (original sourceReached : Source.EMState E Γ)
    (data : SData E.layout τ) (sourceData : Source.Data E.layout τ)
    (loaded : (load fuel).run before = (.ok (some data), reached))
    (sourceLoaded : (Source.loadMem F fuel τ p).run original = (.ok sourceData, sourceReached))
    (heap : HeapView E) (present : reached.core.spaces.get reached.core.spaces.active = some heap)
    (related : HeapRep heap sourceReached.2.heap)
    (dataRelated : DataRep E.layout data sourceData) :
    let result := (Source.loadElem F (fuel + 1) τ p).run original
    let extended := (heap.alloc ⟨τ, data⟩).1
    (SM.loadStorageElement load F p (fuel + 1)).run before =
      ((result.1.map (some ∘ embed)).mapError StageHalt.source,
        { reached with core := reached.core.setSpaces (reached.core.spaces.replaceActive extended) }) ∧
      HeapRep extended result.2.2.heap ∧
      result.2 = (sourceReached.1, { sourceReached.2 with heap := result.2.2.heap }) := by
  have source :
      (Source.loadElem F (fuel + 1) τ p).run original = (Source.allocRef sourceData).run sourceReached := by
    simp only [Source.loadElem, reference, if_true, Source.Hoare.run_bind, sourceLoaded]
  have ⟨allocated, heaps, frame⟩ :=
    MemoryReferenceAllocation.allocMemoryRef_source reached sourceReached heap present related
      data sourceData dataRelated
  dsimp only at allocated heaps frame ⊢
  rw [source, loadStorageElement_reference_run load F p fuel reference before, loaded]
  dsimp only
  rw [allocated]
  refine ⟨?_, heaps, frame⟩
  cases ((Source.allocRef sourceData).run sourceReached).1 <;> rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
