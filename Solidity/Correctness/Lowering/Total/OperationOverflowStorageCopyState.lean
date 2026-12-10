import Solidity.Correctness.Lowering.Total.OperationOverflowAllocMemoryRef
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives

/-! The effective storage and active heap components of recursive copy correspondence. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

inductive CopyStorageCellRep :
    Option (SVal E.layout τ) → Option (Source.Val E.layout τ) → Prop where
  | empty : CopyStorageCellRep none none
  | value {v w} : project v = some w → CopyStorageCellRep (some v) (some w)

theorem CopyStorageCellRep.unprojectable {v : SVal E.layout τ}
    (outside : project v = none) (w : Option (Source.Val E.layout τ)) :
    ¬ CopyStorageCellRep (some v) w := by
  intro related
  cases related with
  | value h => rw [outside] at h; contradiction

private def originalStorageCell (s : Source.St E) (F : Source.Fr) (p : Source.SPath) :
    Option (Source.Val E.layout (E.cellTy p)) :=
  if E.transientRoot p then (s.ex.transient.cells F.this).read p
  else (s.ex.world.accounts F.this).storage.read p

/-- The projections used by storage copy are related even when heap allocation
has changed the active views. Absence and an unprojectable pending value differ. -/
structure StorageCopyStateRep (staged : StageState E Γ) (original : Source.EMState E Γ) : Prop where
  storage : ∀ F p, CopyStorageCellRep ((staged.core.journal.storageAt F p).read p)
    (originalStorageCell original.2 F p)
  active : ∃ heap, staged.core.spaces.get staged.core.spaces.active = some heap ∧
    HeapRep heap original.2.heap

theorem storageCopyStateRep_original (l : Source.Locals E.layout Γ) (s : Source.St E)
    (history : History E n) :
    StorageCopyStateRep ⟨.ofSource l s, n, history⟩ (l, s) := by
  constructor
  · intro F p
    change CopyStorageCellRep (((JournalView.ofExec s.ex).storageAt F p).read p)
      (originalStorageCell s F p)
    rw [storageAt_original]
    change CopyStorageCellRep ((originalStorageCell s F p).map embed) (originalStorageCell s F p)
    cases originalStorageCell s F p with
    | none => exact .empty
    | some value => exact .value (project_embed value)
  · exact ⟨HeapView.ofHeap s.heap, rfl, heapRep_original s.heap⟩

/-- Replacing the active heap preserves the storage read relation on the complete
states, including views backed by transient storage. -/
theorem storageCopyStateRep_replaceHeap {staged : StageState E Γ}
    {original : Source.EMState E Γ} (related : StorageCopyStateRep staged original)
    (heap : HeapView E) (sourceHeap : Source.Heap E.layout) (heaps : HeapRep heap sourceHeap) :
    StorageCopyStateRep
      { staged with core := staged.core.setSpaces (staged.core.spaces.replaceActive heap) }
      (original.1, { original.2 with heap := sourceHeap }) := by
  refine ⟨related.storage, heap, ?_, heaps⟩
  exact replace_active staged.core.spaces heap

private theorem sourceReadCell_run (F : Source.Fr) (p : Source.SPath) (s : Source.EMState E Γ) :
    (Source.readCell F p).run s = match originalStorageCell s.2 F p with
      | none => (.error (.stuck "storage cell without a value"), s)
      | some v => (.ok v, s) := by
  rw [Source.readCell, Source.Hoare.run_bind]
  have state : (Source.EM.st : Source.EM E Γ (Source.St E)).run s = (.ok s.2, s) := rfl
  rw [state]
  dsimp only [originalStorageCell]
  generalize (if E.transientRoot p then (s.2.ex.transient.cells F.this).read p
    else (s.2.ex.world.accounts F.this).storage.read p) = cell
  cases cell <;> rfl

private theorem sourceReadAt_run (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (s : Source.EMState E Γ) :
    (Source.readAt F p τ).run s = match originalStorageCell s.2 F p with
      | none => (.error (.stuck "storage cell without a value"), s)
      | some v => if h : E.cellTy p = τ then (.ok (h ▸ v), s)
        else (.error (.stuck "storage cell type"), s) := by
  rw [Source.readAt, Source.Hoare.run_bind, sourceReadCell_run]
  cases originalStorageCell s.2 F p with
  | none => rfl
  | some value =>
    dsimp only
    split <;> rfl

/-- Match actual Source typed reads at any related states reached during a copy.
The result distinguishes lookup failure, type failure and a projected scalar. -/
theorem storageCopyState_readAt {staged : StageState E Γ} {original : Source.EMState E Γ}
    (related : StorageCopyStateRep staged original) (F : Source.Fr) (p : Source.SPath)
    (τ : Source.STy) :
    let left := (SM.readAt F p τ).run staged
    let right := (Source.readAt F p τ).run original
    left.1.map project = (right.1.map some).mapError StageHalt.source ∧
      (left.2, right.2) = (staged, original) := by
  dsimp only
  have lookup := related.storage F p
  rw [sourceReadAt_run]
  generalize left : (staged.core.journal.storageAt F p).read p = x at lookup
  generalize right : originalStorageCell original.2 F p = y at lookup ⊢
  cases lookup with
  | empty =>
    rw [sm_readAt_empty F p τ staged left]
    exact ⟨rfl, rfl⟩
  | value h =>
    rw [sm_readAt_value F p τ staged _ left]
    by_cases same : E.cellTy p = τ
    · simp only [dif_pos same]
      subst τ
      exact ⟨congrArg Except.ok h, trivial⟩
    · simp only [dif_neg same]
      exact ⟨rfl, trivial⟩

/-- Allocation in the state already reached by a child keeps the invariant,
even if Source has allocated before detecting an invalid reference type. -/
theorem storageCopyState_allocRef {staged : StageState E Γ} {original : Source.EMState E Γ}
    (related : StorageCopyStateRep staged original) (data : SData E.layout τ)
    (sourceData : Source.Data E.layout τ) (dataRelated : DataRep E.layout data sourceData) :
    let source := (Source.allocRef sourceData).run original
    ∃ reached, MemoryReferenceAllocation.allocMemoryRef staged data =
      some ((source.1.map embed).mapError StageHalt.source, reached) ∧
      StorageCopyStateRep reached source.2 := by
  dsimp only
  obtain ⟨heap, present, heaps⟩ := related.active
  obtain ⟨allocated, reachedHeaps, frame⟩ :=
    MemoryReferenceAllocation.allocMemoryRef_source staged original heap present heaps
      data sourceData dataRelated
  refine ⟨_, allocated, ?_⟩
  rw [frame]
  exact storageCopyStateRep_replaceHeap related _ _ reachedHeaps

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
