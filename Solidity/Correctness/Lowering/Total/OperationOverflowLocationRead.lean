import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyState
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StatePrimitives

/-! Read resolved Source locations using the effective staged state. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private abbrev byteType : Source.STy := .fixedBytes 1 (by decide)

private def dataBytes : Source.Data D σ → Source.R (List UInt8)
  | .bytes bs | .string bs => .ok bs
  | _ => Source.stuck "not a bytes object"

private def stagedBytes : SData D σ → Source.R (List UInt8)
  | .original value => dataBytes value
  | .bytes bs | .string bs => .ok bs
  | _ => Source.stuck "not a bytes object"

private def heapBytes (heap : HeapView E) (addr : Nat) : Source.R (List UInt8) :=
  match heap.get addr with
  | none => Source.stuck "dangling memory reference"
  | some ⟨_, value⟩ => stagedBytes value

private def readByte (bs : List UInt8) (i : Nat) : Source.R (Source.Val D byteType) :=
  match bs[i]? with
  | none => Source.panic .index
  | some b => .ok (.fixedBytes [b] rfl)

private def readActive (read : HeapView E → Source.R (SVal E.layout τ)) :
    SM E Γ (Option (SVal E.layout τ)) := do
  let s ← getThe (StageState E Γ)
  match s.core.spaces.get s.core.spaces.active with
  | none => pure none
  | some heap => SM.liftSource ((read heap).map some)

private def readResult (r : Source.R (Source.Val E.layout τ)) : SM E Γ (Option (SVal E.layout τ)) :=
  SM.liftSource (r.map (fun v => some (embed v)))

private def readCalldataRef {τ : Source.STy} (loc : τ.loc? = some .calldata)
    (F : Source.Fr) (base index stride : Nat) : Source.R (Source.Val E.layout τ) := do
  let (offset, length) ← Source.cdNested F base index stride
  pure (.cdRef loc offset length)

/-- The selected value stays in its staged carrier. An absent active space is
an unavailable observation, distinct from a dangling address in a present heap. -/
def SM.readResolvedLocation (F : Source.Fr) :
    Source.Loc E.layout Γ τ → SM E Γ (Option (SVal E.layout τ))
  | .local i => do return some (← SM.getLocal i)
  | .stor p =>
    if τ.byRef then
      if h : τ.loc? = some .storage then pure (some (embed (.storRef h p)))
      else SM.halt (.source (.stuck "storage reference type"))
    else do return some (← SM.readAt F p τ)
  | .mem a i => readActive (fun heap => heap.element a i τ)
  | .memByte a i => readActive fun heap =>
    ((heapBytes heap a) >>= fun bytes => readByte bytes i).map embed
  | .cd off => readResult (Source.decodeWord E.layout (Source.cdWordAt F off) τ)
  | .cdBytes base index => readResult (readCalldataRef rfl F base index 1)
  | .cdString base index => readResult (readCalldataRef rfl F base index 1)
  | .cdArray (σ := σ) base index => readResult (readCalldataRef rfl F base index σ.cdHeadBytes)
  | .cdFixedArray length offset => pure (some (embed (.cdRef rfl offset length)))

private theorem sourceLift_run (r : Source.R α) (s : Source.EMState E Γ) :
    (Source.EM.lift r).run s = (r, s) := by cases r <;> rfl

private theorem sourceHeapBytes_run (s : Source.EMState E Γ) (a : Nat) :
    (Source.heapBytes a).run s =
      (match s.2.heap.get a with
       | none => Source.stuck "dangling memory reference"
       | some ⟨_, value⟩ => dataBytes value, s) := by
  rw [Source.heapBytes, Source.Hoare.run_bind, source_heapObj_run]
  cases s.2.heap.get a with
  | none => rfl
  | some obj =>
    obtain ⟨_, value⟩ := obj
    cases value <;> rfl

private theorem heapBytes_source (heap : HeapView E) (t : Source.EMState E Γ)
    (related : HeapRep heap t.2.heap) (addr : Nat) :
    (heapBytes heap addr, t) = (Source.heapBytes addr).run t := by
  rw [sourceHeapBytes_run]
  have found := related.get addr
  unfold heapBytes
  generalize heapGet : heap.get addr = staged at found ⊢
  generalize sourceGet : t.2.heap.get addr = original at found ⊢
  cases found with
  | none => rfl
  | some hs => cases hs <;> rfl

private def ReadRuns (staged : SM E Γ (Option (SVal E.layout τ)))
    (original : Source.EM E Γ (Source.Val E.layout τ)) (s : StageState E Γ)
    (t : Source.EMState E Γ) : Prop :=
  (staged.run s).1.map (fun value => value.bind project) = ((original.run t).1.map some).mapError StageHalt.source ∧
    ((staged.run s).2, (original.run t).2) = (s, t)

private theorem readResult_source (r : Source.R (Source.Val E.layout τ))
    (s : StageState E Γ) (t : Source.EMState E Γ) :
    ReadRuns (readResult r) (Source.EM.lift r) s t := by
  unfold ReadRuns readResult
  rw [sourceLift_run, sm_liftSource_run]
  cases r with
  | error h => exact ⟨rfl, rfl⟩
  | ok v => exact ⟨congrArg Except.ok (project_embed v), rfl⟩

private theorem readActive_source (s : StageState E Γ) (t : Source.EMState E Γ)
    (heap : HeapView E) (present : s.core.spaces.get s.core.spaces.active = some heap)
    (read : HeapView E → Source.R (SVal E.layout τ))
    (original : Source.EM E Γ (Source.Val E.layout τ))
    (related : ((read heap).map project, t) = ((original.run t).1.map some, (original.run t).2)) :
    ReadRuns (readActive read) original s t := by
  unfold ReadRuns
  have run : (readActive read).run s = (((read heap).map some).mapError StageHalt.source, s) := by
    rw [readActive, sm_bind_run]
    have getState : (getThe (StageState E Γ) : SM E Γ _).run s = (.ok s, s) := rfl
    rw [getState]
    dsimp only
    rw [present, sm_liftSource_run]
  rw [run]
  have value := congrArg Prod.fst related
  have state := (congrArg Prod.snd related).symm
  refine ⟨?_, congrArg (Prod.mk s) state⟩
  have shape : (((read heap).map some).mapError (StageHalt.source (E := E))).map
      (fun x => x.bind project) = ((read heap).map project).mapError StageHalt.source := by
    cases read heap <;> rfl
  exact shape.trans (congrArg (fun (r : Source.R (Option (Source.Val E.layout τ))) =>
    r.mapError (StageHalt.source (E := E))) value)

private theorem readByte_source (heap : HeapView E) (t : Source.EMState E Γ)
    (related : HeapRep heap t.2.heap) (F : Source.Fr) (a i : Nat) :
    ((((heapBytes heap a >>= fun bytes => readByte bytes i).map embed).map project), t) =
      (((Source.readLoc (E := E) F (.memByte a i) : Source.EM E Γ _).run t).1.map some,
       ((Source.readLoc (E := E) F (.memByte a i) : Source.EM E Γ _).run t).2) := by
  simp only [Source.readLoc, Source.Hoare.run_bind, ← heapBytes_source heap t related a]
  cases heapBytes heap a with
  | error h => rfl
  | ok bytes =>
    change (((readByte (D := E.layout) bytes i).map embed).map project, t) = _
    unfold readByte
    dsimp only
    cases bytes[i]? with
    | none => rfl
    | some b => exact Prod.ext (congrArg Except.ok (project_embed _)) rfl

private theorem readCalldataRef_source {τ : Source.STy} (loc : τ.loc? = some .calldata)
    (F : Source.Fr) (base index stride : Nat) (t : Source.EMState E Γ) :
    (Source.EM.lift (readCalldataRef loc F base index stride) : Source.EM E Γ _).run t =
      ((do
          let (offset, length) ← Source.EM.lift (Source.cdNested F base index stride)
          pure (.cdRef loc offset length)) : Source.EM E Γ (Source.Val E.layout τ)).run t := by
  rw [Source.Hoare.run_bind, sourceLift_run, sourceLift_run]
  unfold readCalldataRef
  cases Source.cdNested F base index stride with
  | error h => rfl
  | ok pair => cases pair; rfl

/-- Every resolved-location constructor agrees with the actual Source read on
ordinary related fields and preserves each incoming state, even on failure. -/
theorem readResolvedLocation_source (F : Source.Fr) (loc : Source.Loc E.layout Γ τ)
    (s : StageState E Γ) (t : Source.EMState E Γ) (related : StorageCopyStateRep s t)
    (locals : ∀ {σ} (i : Source.Idx Γ σ), project (s.core.active.values.get i) = some (t.1.get i)) :
    (let left := (SM.readResolvedLocation F loc).run s
     let right := (Source.readLoc F loc).run t
     left.1.map (fun value => value.bind project) = (right.1.map some).mapError StageHalt.source ∧
       (left.2, right.2) = (s, t)) := by
  change ReadRuns (SM.readResolvedLocation F loc) (Source.readLoc F loc) s t
  cases loc with
  | «local» i =>
    unfold ReadRuns SM.readResolvedLocation Source.readLoc
    rw [sm_bind_run, sm_getLocal_run]
    exact ⟨congrArg Except.ok (locals i), rfl⟩
  | stor p =>
    unfold SM.readResolvedLocation Source.readLoc
    by_cases reference : τ.byRef
    · simp only [if_pos reference, Source.storRef]
      by_cases location : τ.loc? = some .storage
      · simp only [dif_pos location]
        exact ⟨congrArg Except.ok (project_embed _), rfl⟩
      · simp only [dif_neg location]
        exact ⟨rfl, rfl⟩
    · simp only [if_neg reference]
      obtain ⟨value, states⟩ := storageCopyState_readAt related F p τ
      have stageState := congrArg Prod.fst states
      have sourceState := congrArg Prod.snd states
      unfold ReadRuns
      rw [sm_bind_run]
      generalize stageRead : (SM.readAt F p τ).run s = x at value stageState ⊢
      rcases x with ⟨result, reached⟩
      cases result with
      | error h => exact ⟨value, Prod.ext stageState sourceState⟩
      | ok v => exact ⟨value, Prod.ext stageState sourceState⟩
  | mem a i =>
    obtain ⟨heap, present, h⟩ := related.active
    exact readActive_source s t heap present _ _ (element_related_run t heap h a i _)
  | memByte a i =>
    obtain ⟨heap, present, h⟩ := related.active
    exact readActive_source s t heap present _ _ (readByte_source heap t h F a i)
  | cd off => exact readResult_source _ s t
  | cdBytes base index =>
    simpa only [ReadRuns, SM.readResolvedLocation, Source.readLoc, readCalldataRef_source] using
      (readResult_source (readCalldataRef (E := E) (τ := .bytes .calldata) rfl F base index 1) s t)
  | cdString base index =>
    simpa only [ReadRuns, SM.readResolvedLocation, Source.readLoc, readCalldataRef_source] using
      (readResult_source (readCalldataRef (E := E) (τ := .string .calldata) rfl F base index 1) s t)
  | cdArray base index =>
    rename_i σ
    simpa only [ReadRuns, SM.readResolvedLocation, Source.readLoc, readCalldataRef_source] using
      (readResult_source (readCalldataRef (E := E) (τ := .array .calldata σ none) rfl F base index σ.cdHeadBytes) s t)
  | cdFixedArray length offset => exact ⟨congrArg Except.ok (project_embed _), rfl⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
