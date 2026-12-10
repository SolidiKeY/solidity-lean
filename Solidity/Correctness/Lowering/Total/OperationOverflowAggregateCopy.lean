import Solidity.Correctness.Lowering.Total.OperationOverflowByteStringCopy
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

/-! Storage aggregate construction around the actual array and field traversal calls. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx} {τ σ : Source.STy}

/-- A completed aggregate load agrees with Source without treating a staged
unavailable result or refusal as a Source result. -/
inductive CopyResult (E : Source.Env) (matchValue : α → β → Prop) :
    Except (StageHalt E) (Option α) → Source.R β → Prop where
  | ok {x y} : matchValue x y → CopyResult E matchValue (.ok (some x)) (.ok y)
  | error (h : Source.Halt) : CopyResult E matchValue (.error (.source h)) (.error h)

private def SM.packageStorageCopy (pack : α → SData E.layout τ)
    (load : SM E Γ (Option α)) : SM E Γ (Option (SData E.layout τ)) := do
  let value ← load
  pure (value.map pack)

private theorem packageStorageCopy_source (pack : α → SData E.layout τ)
    (sourcePack : β → Source.Data E.layout τ) (related : α → β → Prop)
    (packRelated : ∀ x y, related x y → DataRep E.layout (pack x) (sourcePack y))
    (load : SM E Γ (Option α)) (sourceLoad : Source.EM E Γ β)
    (before : StageState E Γ) (original : Source.EMState E Γ)
    (child : CopyResult E related (load.run before).1 (sourceLoad.run original).1) :
    let staged := (SM.packageStorageCopy pack load).run before
    let source := ((do pure (sourcePack (← sourceLoad))) : Source.EM E Γ (Source.Data E.layout τ)).run
      original
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      staged.2 = (load.run before).2 ∧ source.2 = (sourceLoad.run original).2 := by
  dsimp only
  cases stagedRun : load.run before with
  | mk stagedResult stagedState =>
    cases sourceRun : sourceLoad.run original with
    | mk sourceResult sourceState =>
      rw [stagedRun, sourceRun] at child
      simp only [SM.packageStorageCopy, sm_bind_run, Source.Hoare.run_bind, stagedRun, sourceRun]
      cases child with
      | ok matched => exact ⟨.ok (packRelated _ _ matched), rfl, rfl⟩
      | error h => exact ⟨.error h, rfl, rfl⟩

def SM.loadStorageFixedArray (loc : Source.DataLoc) (len : Nat)
    (load : Nat → Nat → SM E Γ (Option (Fin len → SData E.layout σ))) :
    Nat → SM E Γ (Option (SData E.layout (.array loc σ (some len))))
  | 0 => SM.halt (.source .timeout)
  | fuel + 1 => SM.packageStorageCopy (.array len (fun _ h => by cases h; rfl)) (load fuel 0)

def SM.loadStorageDynamicArray (loc : Source.DataLoc) (F : Source.Fr) (p : Source.SPath)
    (load : Nat → Nat → (len : Nat) → SM E Γ (Option (Fin len → SData E.layout σ))) :
    Nat → SM E Γ (Option (SData E.layout (.array loc σ none)))
  | 0 => SM.halt (.source .timeout)
  | fuel + 1 => do
    match ← SM.observeStorageLength F p with
    | none => pure none
    | some len => SM.packageStorageCopy (.array len (fun _ h => nomatch h)) (load fuel 0 len)

def SM.loadStorageStruct (loc : Source.DataLoc) (d : Source.DeclName)
    (load : Nat → Nat → SM E Γ (Option (SDataList E.layout (E.layout.fields d)))) :
    Nat → SM E Γ (Option (SData E.layout (.struct loc d)))
  | 0 => SM.halt (.source .timeout)
  | fuel + 1 => SM.packageStorageCopy SData.struct (load fuel 0)

theorem loadStorageFixedArray_source (loc : Source.DataLoc) (F : Source.Fr) (p : Source.SPath)
    (len fuel : Nat)
    (load : Nat → Nat → SM E Γ (Option (Fin len → SData E.layout σ)))
    (before : StageState E Γ) (original : Source.EMState E Γ)
    (child : CopyResult E (fun xs ys => ∀ i, DataRep E.layout (xs i) (ys i))
      ((load fuel 0).run before).1 ((Source.loadElems F fuel σ p 0 len).run original).1) :
    let staged := (SM.loadStorageFixedArray loc len load (fuel + 1)).run before
    let source := (Source.loadMem F (fuel + 1) (.array loc σ (some len)) p).run original
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      staged.2 = ((load fuel 0).run before).2 ∧
      source.2 = ((Source.loadElems F fuel σ p 0 len).run original).2 := by
  simp only [SM.loadStorageFixedArray, Source.loadMem]
  exact packageStorageCopy_source _ _ _ (fun xs ys matched => .array len _ xs ys matched)
    _ _ before original child

theorem loadStorageStruct_source (loc : Source.DataLoc) (F : Source.Fr) (p : Source.SPath)
    (d : Source.DeclName) (fuel : Nat) (load : Nat → Nat → SM E Γ (Option (SDataList E.layout (E.layout.fields d))))
    (before : StageState E Γ) (original : Source.EMState E Γ)
    (child : CopyResult E (DataListRep E.layout)
      ((load fuel 0).run before).1 ((Source.loadFields F fuel (E.layout.fields d) p 0).run original).1) :
    let staged := (SM.loadStorageStruct loc d load (fuel + 1)).run before
    let source := (Source.loadMem F (fuel + 1) (.struct loc d) p).run original
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      staged.2 = ((load fuel 0).run before).2 ∧
      source.2 = ((Source.loadFields F fuel (E.layout.fields d) p 0).run original).2 := by
  simp only [SM.loadStorageStruct, Source.loadMem]
  exact packageStorageCopy_source _ _ _ (fun xs ys matched => .struct xs ys matched)
    _ _ before original child

/-- If the staged length operation agrees with the actual Source read, compare
the element traversal from the two states reached by that read. -/
theorem loadStorageDynamicArray_source (loc : Source.DataLoc) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat)
    (load : Nat → Nat → (len : Nat) → SM E Γ (Option (Fin len → SData E.layout σ)))
    (before : StageState E Γ) (original : Source.EMState E Γ)
    (length :
      CopyResult E Eq ((SM.observeStorageLength F p).run before).1
        ((Source.readLen F p : Source.EM E Γ Nat).run original).1)
    (child : ∀ len, ((Source.readLen F p : Source.EM E Γ Nat).run original).1 = .ok len →
      CopyResult E (fun xs ys => ∀ i, DataRep E.layout (xs i) (ys i))
        ((load fuel 0 len).run ((SM.observeStorageLength F p).run before).2).1
        ((Source.loadElems F fuel σ p 0 len).run
          ((Source.readLen F p : Source.EM E Γ Nat).run original).2).1) :
    let stageRead := (SM.observeStorageLength F p).run before
    let sourceRead := (Source.readLen F p : Source.EM E Γ Nat).run original
    let staged := (SM.loadStorageDynamicArray loc F p load (fuel + 1)).run before
    let source := (Source.loadMem F (fuel + 1) (.array loc σ none) p).run original
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      (staged.2, source.2) = match sourceRead.1 with
        | .error _ => (stageRead.2, sourceRead.2)
        | .ok len => (((load fuel 0 len).run stageRead.2).2,
          ((Source.loadElems F fuel σ p 0 len).run sourceRead.2).2) := by
  dsimp only
  cases stageRead : (SM.observeStorageLength F p).run before with
  | mk stagedLength reached =>
    cases sourceRead : (Source.readLen F p : Source.EM E Γ Nat).run original with
    | mk sourceLength sourceReached =>
      rw [stageRead, sourceRead] at length child
      simp only [SM.loadStorageDynamicArray, sm_bind_run, Source.loadMem, Source.Hoare.run_bind,
        stageRead, sourceRead]
      cases length with
      | error h => exact ⟨.error h, rfl⟩
      | @ok m n eq =>
        subst m
        have packaged := packageStorageCopy_source
          (SData.array (l := loc) (n := none) n (fun _ h => nomatch h))
          (Source.Data.array (l := loc) (n := none) n (fun _ h => nomatch h))
          (fun xs ys => ∀ i, DataRep E.layout (xs i) (ys i))
          (fun xs ys matched => .array n _ xs ys matched)
          (load fuel 0 n) (Source.loadElems F fuel σ p 0 n)
          reached sourceReached (child n rfl)
        dsimp only at packaged ⊢
        simp only [Source.Hoare.run_bind] at packaged
        exact ⟨packaged.1, Prod.ext packaged.2.1 packaged.2.2⟩

/-- An original-state dynamic load reads the real length before traversal,
and accepts the corresponding child only at the length observed by Source. -/
theorem loadStorageDynamicArray_original (loc : Source.DataLoc) (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat)
    (load : Nat → Nat → (len : Nat) → SM E Γ (Option (Fin len → SData E.layout σ)))
    (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n)
    (child : ∀ len, (Source.readLen F p : Source.EM E Γ Nat).run (l, s) = (.ok len, (l, s)) →
      CopyResult E (fun xs ys => ∀ i, DataRep E.layout (xs i) (ys i))
        ((load fuel 0 len).run ⟨.ofSource l s, n, history⟩).1
        ((Source.loadElems F fuel σ p 0 len).run (l, s)).1) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let read := (Source.readLen F p : Source.EM E Γ Nat).run (l, s)
    let staged := (SM.loadStorageDynamicArray loc F p load (fuel + 1)).run before
    let source := (Source.loadMem F (fuel + 1) (.array loc σ none) p : Source.EM E Γ _).run (l, s)
    CopyResult E (DataRep E.layout) staged.1 source.1 ∧
      (staged.2, source.2) = match read.1 with
        | .error _ => (before, (l, s))
        | .ok len => (((load fuel 0 len).run before).2, ((Source.loadElems F fuel σ p 0 len).run (l, s)).2) := by
  dsimp only
  obtain ⟨stageRead, sourceStayed⟩ := observeStorageLength_original F p l s history
  have lengthRelated :
      CopyResult E Eq ((SM.observeStorageLength F p).run ⟨.ofSource l s, n, history⟩).1
        ((Source.readLen F p : Source.EM E Γ Nat).run (l, s)).1 := by
    rw [stageRead]
    cases ((Source.readLen F p : Source.EM E Γ Nat).run (l, s)).1 with
    | error h => exact .error h
    | ok len => exact .ok rfl
  have packaged := loadStorageDynamicArray_source loc F p fuel load
    ⟨.ofSource l s, n, history⟩ (l, s) lengthRelated (by
      intro len success
      simp only [stageRead, sourceStayed]
      exact child len (Prod.ext success sourceStayed))
  simpa only [stageRead, sourceStayed] using packaged

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
