import Solidity.Correctness.Lowering.Total.OperationOverflowByteCopy

/-! Length-prefixed byte and string copying over the effective staged storage view. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private abbrev lengthType : Source.STy := .int Source.IntTy.u256

private def lengthValue : Source.Val E.layout lengthType → Nat
  | .int v _ => v.toNat

/-- Absence in the successful result means a retained integer cannot be
projected. A Source read error is still a halt with its original reason. -/
def SM.observeStorageLength (F : Source.Fr) (p : Source.SPath) : SM E Γ (Option Nat) := do
  let value ← SM.readAt F p lengthType
  pure ((project value).map lengthValue)

/-- The shape constructor is used only after the actual length and byte loads. -/
def SM.loadStorageByteData (make : List UInt8 → Source.Data E.layout τ) (F : Source.Fr)
    (p : Source.SPath) : Nat → SM E Γ (Option (SData E.layout τ))
  | 0 => SM.halt (.source .timeout)
  | fuel + 1 => do
    match ← SM.observeStorageLength F p with
    | none => pure none
    | some length =>
      let bytes ← SM.loadStorageBytes F fuel p 0 length
      pure (some (embedData (make bytes)))

private theorem lengthRead_state (F : Source.Fr) (p : Source.SPath) (s : StageState E Γ) :
    ((SM.readAt F p lengthType).run s).2 = s := by
  cases present : (s.core.journal.storageAt F p).read p with
  | none => rw [sm_readAt_empty _ _ _ _ present]
  | some value =>
    rw [sm_readAt_value _ _ _ _ value present]
    split <;> rfl

theorem observeStorageLength_state (F : Source.Fr) (p : Source.SPath) (s : StageState E Γ) :
    ((SM.observeStorageLength F p).run s).2 = s := by
  simp only [SM.observeStorageLength, sm_bind_run]
  have stayed := lengthRead_state F p s
  cases read : (SM.readAt F p lengthType).run s with
  | mk result reached =>
    rw [read] at stayed
    cases result <;> exact stayed

theorem loadStorageByteData_state (make : List UInt8 → Source.Data E.layout τ) (F : Source.Fr)
    (p : Source.SPath) (fuel : Nat) (s : StageState E Γ) :
    ((SM.loadStorageByteData make F p fuel).run s).2 = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have stayed := observeStorageLength_state F p s
    simp only [SM.loadStorageByteData, sm_bind_run]
    cases observedLength : (SM.observeStorageLength F p).run s with
    | mk result reached =>
      rw [observedLength] at stayed
      change reached = s at stayed
      subst reached
      cases result with
      | error _ => rfl
      | ok observed =>
        cases observed with
        | none => rfl
        | some length =>
          have stayed := loadStorageBytes_state F fuel p 0 length s
          dsimp only
          rw [sm_bind_run]
          cases bytes : (SM.loadStorageBytes F fuel p 0 length).run s with
          | mk result reached =>
            rw [bytes] at stayed
            cases result <;> exact stayed

private theorem sourceLengthRead_state (F : Source.Fr) (p : Source.SPath)
    (l : Source.Locals E.layout Γ) (s : Source.St E) :
    ((Source.readAt F p lengthType : Source.EM E Γ _).run (l, s)).2 = (l, s) := by
  have stable : ((Source.readCell F p : Source.EM E Γ _).run (l, s)).2 = (l, s) := by
    rw [Source.readCell, Source.Hoare.run_bind]
    have state : (Source.EM.st : Source.EM E Γ (Source.St E)).run (l, s) =
        (.ok s, (l, s)) := rfl
    rw [state]
    dsimp only
    split <;> rfl
  rw [Source.readAt, Source.Hoare.run_bind]
  cases read : (Source.readCell F p : Source.EM E Γ _).run (l, s) with
  | mk result reached =>
    rw [read] at stable
    cases result with
    | error _ => exact stable
    | ok _ =>
      dsimp only
      split <;> exact stable

theorem observeStorageLength_original (F : Source.Fr) (p : Source.SPath)
    (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let original := (Source.readLen F p : Source.EM E Γ Nat).run (l, s)
    (SM.observeStorageLength F p).run before = ((original.1.map some).mapError StageHalt.source, before) ∧
      original.2 = (l, s) := by
  dsimp only
  let read := ((Source.readAt F p lengthType : Source.EM E Γ _).run (l, s)).1
  have source : (Source.readAt F p lengthType : Source.EM E Γ _).run (l, s) = (read, (l, s)) :=
    Prod.ext rfl (sourceLengthRead_state F p l s)
  have staged := readAt_original_run F p lengthType l s history
  rw [source] at staged
  rw [SM.observeStorageLength, sm_bind_run, staged, Source.readLen, Source.Hoare.run_bind, source]
  cases read with
  | error _ => exact ⟨rfl, rfl⟩
  | ok value =>
    cases value with
    | int v bounded => exact ⟨by simp only [Except.map, Except.mapError, project_embed]; rfl, rfl⟩
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

private theorem loadStorageByteData_step (make : List UInt8 → Source.Data E.layout τ) (F : Source.Fr)
    (p : Source.SPath) (fuel : Nat) (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let traversal : Source.EM E Γ (Source.Data E.layout τ) := do
      let length ← Source.readLen F p
      let bytes ← Source.loadBytes F fuel p 0 length
      pure (make bytes)
    let original := traversal.run (l, s)
    (SM.loadStorageByteData make F p (fuel + 1)).run before =
      ((original.1.map (some ∘ embedData)).mapError StageHalt.source, before) ∧
      original.2 = (l, s) := by
  dsimp only
  let length := ((Source.readLen F p : Source.EM E Γ Nat).run (l, s)).1
  obtain ⟨stagedLength, sourceLengthState⟩ := observeStorageLength_original F p l s history
  have sourceLength : (Source.readLen F p : Source.EM E Γ Nat).run (l, s) = (length, (l, s)) :=
    Prod.ext rfl sourceLengthState
  rw [sourceLength] at stagedLength
  simp only [SM.loadStorageByteData, sm_bind_run, Source.Hoare.run_bind, sourceLength]
  rw [stagedLength]
  cases length with
  | error _ => exact ⟨rfl, rfl⟩
  | ok length =>
    dsimp only [Except.map, Except.mapError]
    let bytes := ((Source.loadBytes F fuel p 0 length : Source.EM E Γ _).run (l, s)).1
    obtain ⟨stagedBytes, sourceBytesState⟩ := loadStorageBytes_original F fuel p 0 length l s history
    have sourceBytes : (Source.loadBytes F fuel p 0 length : Source.EM E Γ _).run (l, s) =
        (bytes, (l, s)) := Prod.ext rfl sourceBytesState
    rw [sourceBytes] at stagedBytes
    rw [sourceBytes, sm_bind_run, stagedBytes]
    cases bytes <;> exact ⟨rfl, rfl⟩

theorem loadStorageBytesData_original (F : Source.Fr) (p : Source.SPath) (loc : Source.DataLoc)
    (fuel : Nat) (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let original := (Source.loadMem F fuel (.bytes loc) p : Source.EM E Γ _).run (l, s)
    (SM.loadStorageByteData Source.Data.bytes F p fuel).run before =
      ((original.1.map (some ∘ embedData)).mapError StageHalt.source, before) ∧
      original.2 = (l, s) := by
  cases fuel with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel =>
    simp only [Source.loadMem]
    exact loadStorageByteData_step Source.Data.bytes F p fuel l s history

theorem loadStorageStringData_original (F : Source.Fr) (p : Source.SPath) (loc : Source.DataLoc)
    (fuel : Nat) (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    let before : StageState E Γ := ⟨.ofSource l s, n, history⟩
    let original := (Source.loadMem F fuel (.string loc) p : Source.EM E Γ _).run (l, s)
    (SM.loadStorageByteData Source.Data.string F p fuel).run before =
      ((original.1.map (some ∘ embedData)).mapError StageHalt.source, before) ∧
      original.2 = (l, s) := by
  cases fuel with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel =>
    simp only [Source.loadMem]
    exact loadStorageByteData_step Source.Data.string F p fuel l s history

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
