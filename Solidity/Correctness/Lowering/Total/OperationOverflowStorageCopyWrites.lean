import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyState

/-! Ordinary Source correspondence for the write and clearing operations of storage copies. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}

private def readSourceStorage (s : Source.St E) (F : Source.Fr) (p : Source.SPath) :
    Option (Source.Val E.layout (E.cellTy p)) :=
  if E.transientRoot p then (s.ex.transient.cells F.this).read p
  else (s.ex.world.accounts F.this).storage.read p

private def applySourceStorageCell (s : Source.St E) (F : Source.Fr) (p : Source.SPath)
    (value : Option (Source.Val E.layout (E.cellTy p))) : Source.St E :=
  if E.transientRoot p then
    { s with ex := s.ex.apply (.transient F.this fun store => store.set p value) }
  else
    { s with ex := s.ex.apply (.account F.this fun a => { a with storage := a.storage.set p value }) }

private theorem sourceSetCell_run (F : Source.Fr) (p : Source.SPath)
    (value : Option (Source.Val E.layout (E.cellTy p))) (s : Source.EMState E Γ) :
    (Source.setCell F p value).run s = if F.static then (.error (.revert []), s)
      else (.ok (), (s.1, applySourceStorageCell s.2 F p value)) := by
  unfold Source.setCell applySourceStorageCell
  split <;> (unfold Source.applyOp; split <;> rfl)

private theorem sourceRead_set (s : Source.St E) (F : Source.Fr) (p : Source.SPath)
    (value : Option (Source.Val E.layout (E.cellTy p))) :
    readSourceStorage (applySourceStorageCell s F p value) F p = match value with
      | none => Source.Val.default E.layout (E.cellTy p)
      | some v => some v := by
  cases transient : E.transientRoot p <;> cases value <;>
    simp [readSourceStorage, applySourceStorageCell, transient, Source.ExecState.apply,
      Source.Transient.set, Source.World.set_get, Source.Storage.set, Source.Storage.read]

private theorem sourceRead_otherPath (s : Source.St E) (F : Source.Fr) (p q : Source.SPath)
    (value : Option (Source.Val E.layout (E.cellTy p))) (other : q ≠ p) :
    readSourceStorage (applySourceStorageCell s F p value) F q = readSourceStorage s F q := by
  cases pTransient : E.transientRoot p <;> cases qTransient : E.transientRoot q <;>
    simp [readSourceStorage, applySourceStorageCell, pTransient, qTransient,
      Source.ExecState.apply, Source.Transient.set, Source.World.set_get,
      Source.Storage.set, Source.Storage.read, other]

private theorem sourceRead_otherAddress (s : Source.St E) (F G : Source.Fr) (p q : Source.SPath)
    (value : Option (Source.Val E.layout (E.cellTy p))) (other : G.this ≠ F.this) :
    readSourceStorage (applySourceStorageCell s F p value) G q = readSourceStorage s G q := by
  cases pTransient : E.transientRoot p <;> cases qTransient : E.transientRoot q <;>
    simp [readSourceStorage, applySourceStorageCell, pTransient, qTransient,
      Source.ExecState.apply, Source.Transient.set, Source.World.set, other]

private theorem storageCopyStateRep_setCell {staged : StageState E Γ}
    {original : Source.EMState E Γ} (related : StorageCopyStateRep staged original)
    (F : Source.Fr) (p : Source.SPath)
    {value : Option (SVal E.layout (E.cellTy p))}
    {sourceValue : Option (Source.Val E.layout (E.cellTy p))}
    (contents : CopyStorageCellRep value sourceValue) :
    StorageCopyStateRep
      { staged with core := staged.core.setJournal (staged.core.journal.apply (.cell F p value)) }
      (original.1, applySourceStorageCell original.2 F p sourceValue) := by
  refine ⟨?_, ?_⟩
  · intro G q
    change CopyStorageCellRep
      (((staged.core.journal.apply (.cell F p value)).storageAt G q).read q)
      (readSourceStorage (applySourceStorageCell original.2 F p sourceValue) G q)
    by_cases address : G.this = F.this
    · have stagedAddress (j : JournalView E) : j.storageAt G q = j.storageAt F q := by
        simp only [JournalView.storageAt, address]
      have sourceAddress (s : Source.St E) : readSourceStorage s G q = readSourceStorage s F q := by
        let lookup (addr : Solidity.Roadmap.Address) : Option (Source.Val E.layout (E.cellTy q)) :=
          if E.transientRoot q then (s.ex.transient.cells addr).read q
          else (s.ex.world.accounts addr).storage.read q
        exact congrArg lookup address
      rw [stagedAddress, sourceAddress]
      by_cases path : q = p
      · subst q
        rw [StoreView.read, storageAt_cell_apply, sourceRead_set]
        cases contents with
        | empty =>
          cases Source.Val.default E.layout (E.cellTy p) with
          | none => exact .empty
          | some v => exact .value (project_embed v)
        | value same => exact .value same
      · rw [storageAt_read_other _ _ _ _ _ path, sourceRead_otherPath _ _ _ _ _ path]
        exact related.storage F q
    · rw [storageAt_other_address _ _ _ _ _ _ address, sourceRead_otherAddress _ _ _ _ _ _ address]
      exact related.storage G q
  · have heapKept : (applySourceStorageCell original.2 F p sourceValue).heap = original.2.heap := by
      unfold applySourceStorageCell
      split <;> rfl
    change ∃ heap, staged.core.spaces.get staged.core.spaces.active = some heap ∧
      HeapRep heap (applySourceStorageCell original.2 F p sourceValue).heap
    rw [heapKept]
    exact related.active

/-- Setting or clearing a related storage cell preserves the copy state
correspondence. Static failure leaves both reached states unchanged. -/
theorem storageCopyState_setCell {staged : StageState E Γ}
    {original : Source.EMState E Γ} (related : StorageCopyStateRep staged original)
    (F : Source.Fr) (p : Source.SPath)
    {value : Option (SVal E.layout (E.cellTy p))}
    {sourceValue : Option (Source.Val E.layout (E.cellTy p))}
    (contents : CopyStorageCellRep value sourceValue) :
    let left := (SM.setCell F p value).run staged
    let right := (Source.setCell F p sourceValue).run original
    left.1 = right.1.mapError StageHalt.source ∧ StorageCopyStateRep left.2 right.2 := by
  dsimp only
  rw [sm_setCell_run, sourceSetCell_run]
  split
  · exact ⟨rfl, related⟩
  · exact ⟨rfl, storageCopyStateRep_setCell related F p contents⟩

/-- The actual type test precedes the static check in both executions. -/
theorem storageCopyState_writeAt {staged : StageState E Γ}
    {original : Source.EMState E Γ} (related : StorageCopyStateRep staged original)
    (F : Source.Fr) (p : Source.SPath) (value : SVal E.layout τ)
    (sourceValue : Source.Val E.layout τ) (contents : project value = some sourceValue) :
    let left := (SM.writeAt F p value).run staged
    let right := (Source.writeAt F p sourceValue).run original
    left.1 = right.1.mapError StageHalt.source ∧ StorageCopyStateRep left.2 right.2 := by
  dsimp only
  by_cases typed : τ = E.cellTy p
  · subst τ
    rw [sm_writeAt_typed, Source.writeAt, dif_pos rfl]
    exact storageCopyState_setCell related F p (.value contents)
  · rw [sm_writeAt_type_error F p value staged typed, Source.writeAt, dif_neg typed]
    exact ⟨rfl, related⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
