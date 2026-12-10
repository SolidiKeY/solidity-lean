import Solidity.Correctness.Lowering.Total.OperationOverflowAggregateCopy

/-! Complete type dispatch for the storage-copy data operation. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- The recursive array and field walks are separate from the type dispatch. -/
structure StorageCopyWalkers (E : Source.Env) (Γ : Source.RCtx) where
  elements : (F : Source.Fr) → Nat → (σ : Source.STy) → Source.SPath → Nat →
    (len : Nat) → SM E Γ (Option (Fin len → SData E.layout σ))
  fields : (F : Source.Fr) → Nat → (types : List Source.STy) → Source.SPath → Nat →
    SM E Γ (Option (SDataList E.layout types))

variable {E : Source.Env} {Γ : Source.RCtx}

private def SM.loadStorageScalar (F : Source.Fr) (p : Source.SPath) (τ : Source.STy) :
    SM E Γ (Option (SData E.layout τ)) := do
  let value ← SM.readAt F p τ
  pure (some (.val value))

/-- The dispatch follows Source's constructor and fuel tests, including its
mapping refusal and effective storage-cell fallback. -/
def SM.loadStorageData (walk : StorageCopyWalkers E Γ) (F : Source.Fr) :
    Nat → (τ : Source.STy) → Source.SPath → SM E Γ (Option (SData E.layout τ))
  | 0, _, _ => SM.halt (.source .timeout)
  | fuel + 1, τ, p =>
    match τ with
    | .bytes _ => SM.loadStorageByteData Source.Data.bytes F p (fuel + 1)
    | .string _ => SM.loadStorageByteData Source.Data.string F p (fuel + 1)
    | .array loc σ none =>
      SM.loadStorageDynamicArray loc F p (fun n i len => walk.elements F n σ p i len) (fuel + 1)
    | .array loc σ (some len) =>
      SM.loadStorageFixedArray loc len (fun n i => walk.elements F n σ p i len) (fuel + 1)
    | .struct loc d =>
      SM.loadStorageStruct loc d (fun n i => walk.fields F n (E.layout.fields d) p i) (fuel + 1)
    | .mapping _ _ => SM.halt (.source (.stuck "a mapping is not copied"))
    | σ => SM.loadStorageScalar F p σ

private def storageElementsRelated (walk : StorageCopyWalkers E Γ) (F : Source.Fr)
    (fuel : Nat) (σ : Source.STy) (p : Source.SPath) (len : Nat)
    (before : StageState E Γ) (original : Source.EMState E Γ) : Prop :=
  CopyResult E (fun xs ys => ∀ i, DataRep E.layout (xs i) (ys i))
    ((walk.elements F fuel σ p 0 len).run before).1
    ((Source.loadElems F fuel σ p 0 len).run original).1

/-- Only the traversal that this type can call has a correspondence obligation.
A dynamic array calls it only after Source successfully reads the length. -/
def StorageCopyWalkersRelated (walk : StorageCopyWalkers E Γ) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (before : StageState E Γ) (original : Source.EMState E Γ) : Source.STy → Prop
  | .array _ σ (some len) => storageElementsRelated walk F fuel σ p len before original
  | .array _ σ none => ∀ len, (Source.readLen F p : Source.EM E Γ Nat).run original = (.ok len, original) →
    storageElementsRelated walk F fuel σ p len before original
  | .struct _ d =>
    CopyResult E (DataListRep E.layout) ((walk.fields F fuel (E.layout.fields d) p 0).run before).1
      ((Source.loadFields F fuel (E.layout.fields d) p 0).run original).1
  | _ => True

/-- The exact reached states of the selected walk, or the unchanged input states
when there is no walk. A length read on an original state is read-only. -/
def storageCopyReached (walk : StorageCopyWalkers E Γ) (F : Source.Fr) (p : Source.SPath)
    (before : StageState E Γ) (original : Source.EMState E Γ) :
    Nat → Source.STy → StageState E Γ × Source.EMState E Γ
  | fuel + 1, .array _ σ (some len) =>
    (((walk.elements F fuel σ p 0 len).run before).2,
      ((Source.loadElems F fuel σ p 0 len).run original).2)
  | fuel + 1, .array _ σ none =>
    match ((Source.readLen F p : Source.EM E Γ Nat).run original).1 with
    | .ok len =>
      (((walk.elements F fuel σ p 0 len).run before).2,
        ((Source.loadElems F fuel σ p 0 len).run original).2)
    | .error _ => (before, original)
  | fuel + 1, .struct _ d =>
    (((walk.fields F fuel (E.layout.fields d) p 0).run before).2,
      ((Source.loadFields F fuel (E.layout.fields d) p 0).run original).2)
  | _, _ => (before, original)

private theorem sourceReadAt_state (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (original : Source.EMState E Γ) :
    ((Source.readAt F p τ : Source.EM E Γ _).run original).2 = original := by
  have stable : ((Source.readCell F p : Source.EM E Γ _).run original).2 = original := by
    rw [Source.readCell, Source.Hoare.run_bind]
    have state : (Source.EM.st : Source.EM E Γ (Source.St E)).run original =
        (.ok original.2, original) := rfl
    rw [state]
    dsimp only
    split <;> rfl
  rw [Source.readAt, Source.Hoare.run_bind]
  cases read : (Source.readCell F p : Source.EM E Γ _).run original with
  | mk value reached =>
    rw [read] at stable
    cases value with
    | error _ => exact stable
    | ok _ =>
      dsimp only
      split <;> exact stable

private theorem loadStorageScalar_original (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let staged := (SM.loadStorageScalar F p τ).run before
    let source := ((do pure (.val (← Source.readAt F p τ))) :
      Source.EM E Γ (Source.Data E.layout τ)).run (l, s)
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      (staged.2, source.2) = (before, (l, s)) := by
  dsimp only
  let result := ((Source.readAt F p τ : Source.EM E Γ _).run (l, s)).1
  have sourceRead : (Source.readAt F p τ : Source.EM E Γ _).run (l, s) = (result, (l, s)) :=
    Prod.ext rfl (sourceReadAt_state F p τ (l, s))
  have stagedRead := readAt_original_run F p τ l s history
  rw [sourceRead] at stagedRead
  rw [SM.loadStorageScalar, sm_bind_run, stagedRead, Source.Hoare.run_bind, sourceRead]
  cases result with
  | error h => exact ⟨.error h, rfl⟩
  | ok v => exact ⟨.ok (.value _ _ (project_embed v)), rfl⟩

private theorem embeddedResult_copy (r : Source.R (Source.Data E.layout τ)) :
    CopyResult E (DataRep E.layout) ((r.map (some ∘ embedData)).mapError StageHalt.source) r := by
  cases r with
  | error h => exact .error h
  | ok v => exact .ok (.original v)

theorem loadStorageData_original (walk : StorageCopyWalkers E Γ) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (τ : Source.STy) (l : Source.Locals E.layout Γ) (s : Source.St E)
    (history : History E n)
    (children : ∀ remaining, fuel = remaining + 1 →
      StorageCopyWalkersRelated walk F p remaining ⟨.ofSource l s, n, history⟩ (l, s) τ) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let staged := (SM.loadStorageData walk F fuel τ p).run before
    let source := (Source.loadMem F fuel τ p : Source.EM E Γ _).run (l, s)
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      (staged.2, source.2) = storageCopyReached walk F p before (l, s) fuel τ := by
  cases fuel with
  | zero => exact ⟨.error .timeout, rfl⟩
  | succ fuel =>
    have child := children fuel rfl
    cases τ
    case bytes loc =>
      simp only [SM.loadStorageData, storageCopyReached]
      obtain ⟨staged, source⟩ := loadStorageBytesData_original F p loc (fuel + 1) l s history
      rw [staged]
      exact ⟨embeddedResult_copy _, Prod.ext rfl source⟩
    case string loc =>
      simp only [SM.loadStorageData, storageCopyReached]
      obtain ⟨staged, source⟩ := loadStorageStringData_original F p loc (fuel + 1) l s history
      rw [staged]
      exact ⟨embeddedResult_copy _, Prod.ext rfl source⟩
    case array loc σ size =>
      cases size with
      | none =>
        have related := loadStorageDynamicArray_original loc F p fuel
          (fun f i len => walk.elements F f σ p i len) l s history child
        simp only [SM.loadStorageData, storageCopyReached]
        dsimp only at related ⊢
        cases length : ((Source.readLen F p : Source.EM E Γ Nat).run (l, s)).1 <;>
          simpa only [length] using related
      | some len =>
        have related := loadStorageFixedArray_source loc F p len fuel
          (fun f i => walk.elements F f σ p i len) ⟨.ofSource l s, n, history⟩ (l, s) child
        exact ⟨related.1, Prod.ext related.2.1 related.2.2⟩
    case struct loc d =>
      have related := loadStorageStruct_source loc F p d fuel
        (fun f i => walk.fields F f (E.layout.fields d) p i) ⟨.ofSource l s, n, history⟩ (l, s) child
      exact ⟨related.1, Prod.ext related.2.1 related.2.2⟩
    case mapping => exact ⟨.error (.stuck "a mapping is not copied"), rfl⟩
    all_goals exact loadStorageScalar_original F p _ l s history

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
