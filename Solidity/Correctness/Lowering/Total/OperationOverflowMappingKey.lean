import Solidity.Correctness.Lowering.Total.OperationOverflowEvalLocation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

/-! Native-word and effective byte keys for the staged location evaluator. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private def keyHalt (h : Source.Halt) : StoreCopyM E Γ α := OptionT.lift (SM.halt (.source h))

private def sourceDataBytes (wrongShape : String) : Source.Data D σ → Source.R (List UInt8)
  | .bytes bs | .string bs => .ok bs
  | _ => Source.stuck wrongShape

private def stagedDataBytes (wrongShape : String) : SData D σ → Source.R (List UInt8)
  | .original value => sourceDataBytes wrongShape value
  | .bytes bs | .string bs => .ok bs
  | _ => Source.stuck wrongShape

private def memoryBytes (addr : Nat) (heap : HeapView E) : Source.R (List UInt8) :=
  match heap.get addr with
  | none => Source.stuck "dangling memory reference"
  | some ⟨_, value⟩ => stagedDataBytes "not a bytes object" value

private def stagedMemoryBytes (addr : Nat) : StoreCopyM E Γ (List UInt8) := OptionT.mk (ExceptT.mk fun s =>
  match s.core.spaces.get s.core.spaces.active with
  | none => (.ok none, s)
  | some heap => (((memoryBytes addr heap).map some).mapError StageHalt.source, s))

private def stagedBytesOfRaw (F : Source.Fr) (fuel : Nat) :
    SRVal E.layout τ → StoreCopyM E Γ (List UInt8)
  | .strLit bs => pure bs
  | .val (.original (.memRef _ addr)) => stagedMemoryBytes addr
  | .val (.original (.storRef _ p)) => do
    let data ← OptionT.mk ((storageCopyAt F fuel).data (.bytes .memory) p)
    OptionT.lift (SM.liftSource (stagedDataBytes "bytes in storage" data))
  | .val (.original (.cdRef _ off len)) => pure ((F.cd.drop off).take len)
  | _ => keyHalt (.stuck "not a byte array")

/-- Use the native staged word for retained integers, including integers
whose declared narrower type cannot presently be projected. -/
private def stagedWord : SVal D τ → Option Solidity.Roadmap.Word
  | .original v => v.word
  | .wideInt _ v => v.word
  | .udvt v => stagedWord v

private def stagedWordKey : SRVal E.layout τ → StoreCopyM E Γ Source.Step
  | .val v =>
    match stagedWord v with
    | some word => pure (Source.Step.key (Source.wordBytes word))
    | none => keyHalt (.stuck "mapping key")
  | _ => keyHalt (.stuck "mapping key")

private def keyUsesBytes : Source.STy → Bool
  | .bytes _ | .string _ | .stringLit _ => true
  | _ => false

/-- Build the exact storage path component, reading byte operands from their
current staged locations without projecting a retained integer key. -/
def mappingKey (F : Source.Fr) : LocationKey E Γ := fun fuel {τ} value =>
  if keyUsesBytes τ then do
    let bytes ← stagedBytesOfRaw F fuel value
    pure (.key bytes)
  else stagedWordKey value

private theorem stagedDataBytes_source {x : SData D σ} {y : Source.Data D σ}
    (h : DataRep D x y) (wrongShape : String) : stagedDataBytes wrongShape x = sourceDataBytes wrongShape y := by
  cases h <;> rfl

private theorem sourceMemoryBytes_run (addr : Nat) (t : Source.EMState E Γ) :
    (Source.heapBytes addr).run t =
      (match t.2.heap.get addr with
        | none => Source.stuck "dangling memory reference"
        | some ⟨_, x⟩ => sourceDataBytes "not a bytes object" x, t) := by
  rw [Source.heapBytes, Source.Hoare.run_bind, source_heapObj_run]
  cases t.2.heap.get addr with
  | none => rfl
  | some data => obtain ⟨_, x⟩ := data; cases x <;> rfl

private theorem memoryBytes_source (addr : Nat) (t : Source.EMState E Γ) (heap : HeapView E)
    (related : HeapRep heap t.2.heap) : (memoryBytes addr heap, t) = (Source.heapBytes addr).run t := by
  rw [sourceMemoryBytes_run]
  have access := related.get addr
  unfold memoryBytes
  generalize hl : heap.get addr = l at access ⊢
  generalize hr : t.2.heap.get addr = r at access ⊢
  cases access with
  | none => rfl
  | some rep => exact congrArg (fun bytes => (bytes, t)) (stagedDataBytes_source rep _)

private theorem stagedMemoryBytes_source (addr : Nat) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (stagedMemoryBytes addr) (Source.heapBytes addr) := by
  intro s t state
  obtain ⟨heap, present, reps⟩ := state.active
  have stageRun : (stagedMemoryBytes addr).run.run s =
      (((memoryBytes addr heap).map some).mapError StageHalt.source, s) := by
    change ((match s.core.spaces.get s.core.spaces.active with
      | none => (.ok none, s)
      | some x => (((memoryBytes addr x).map some).mapError StageHalt.source, s)) :
      Except (StageHalt E) (Option (List UInt8)) × StageState E Γ) = _
    rw [present]
  rw [stageRun, ← memoryBytes_source addr t heap reps]
  cases memoryBytes addr heap with
  | ok bytes => exact ⟨.ok rfl, state⟩
  | error h => exact ⟨.error h, state⟩

private def sourceStorageBytes : Source.Data E.layout (.bytes .memory) → Source.EM E Γ (List UInt8)
  | .bytes bs => pure bs
  | _ => Source.EM.halt (.stuck "bytes in storage")

private theorem storageByteData_source {x : SData E.layout (.bytes .memory)}
    {y : Source.Data E.layout (.bytes .memory)} (h : DataRep E.layout x y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq
      (OptionT.lift (SM.liftSource (stagedDataBytes "bytes in storage" x))) (sourceStorageBytes y) := by
  rw [stagedDataBytes_source h]
  cases y with
  | bytes bs => exact fun _ _ state => ⟨.ok rfl, state⟩
  | val value => exact fun _ _ state => ⟨.error (.stuck "bytes in storage"), state⟩

private theorem bytesOfRaw_source (F : Source.Fr) (fuel : Nat) {x : SRVal E.layout τ}
    {y : Source.RVal E.layout τ} (h : projectR x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (stagedBytesOfRaw F fuel x) (Source.bytesOfRV F fuel y) := by
  cases x with
  | strLit bs =>
    have same := Option.some.inj h
    subst y
    exact fun _ _ state => ⟨.ok rfl, state⟩
  | const _ | hex _ _ =>
    have same := Option.some.inj h
    subst y
    exact fun _ _ state => ⟨.error (.stuck "not a byte array"), state⟩
  | tuple xs =>
    simp only [projectR] at h
    cases p : projectRs xs with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some ys =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      exact fun _ _ state => ⟨.error (.stuck "not a byte array"), state⟩
  | val v =>
    simp only [projectR] at h
    cases projected : project v with
    | none => simp only [projected, Option.map_none, reduceCtorEq] at h
    | some original =>
      simp only [projected, Option.map_some, Option.some.injEq] at h
      subst y
      cases v with
      | original v =>
        rw [show SVal.original v = embed v from rfl, project_embed, Option.some.injEq] at projected
        subst original
        cases v with
        | memRef proof addr => exact stagedMemoryBytes_source addr
        | storRef proof p =>
          apply storeCopyBind_source ((storageCopyAt_source (E := E) (Γ := Γ) F fuel).data (.bytes .memory) p)
          intro x y data
          exact storageByteData_source data
        | cdRef proof off len => exact fun _ _ state => ⟨.ok rfl, state⟩
        | _ => exact fun _ _ state => ⟨.error (.stuck "not a byte array"), state⟩
      | wideInt sg native =>
        cases original with
        | int n bound => exact fun _ _ state => ⟨.error (.stuck "not a byte array"), state⟩
        | memRef no _ | storRef no _ | cdRef no _ _ => cases no
      | udvt wrapped =>
        cases original with
        | udvt value => exact fun _ _ state => ⟨.error (.stuck "not a byte array"), state⟩
        | memRef no _ | storRef no _ | cdRef no _ _ => cases no

private theorem stagedWord_source {x : SVal E.layout τ} {y : Source.Val E.layout τ}
    (h : project x = some y) : stagedWord x = y.word := by
  induction x with
  | original v =>
    rw [show SVal.original v = embed v from rfl, project_embed, Option.some.injEq] at h
    subst y
    rfl
  | wideInt sg native =>
    cases native with
    | int n bounded =>
      simp only [project] at h
      split at h
      · have same := Option.some.inj h
        subst y
        rfl
      · contradiction
    | memRef no _ | storRef no _ | cdRef no _ _ => cases no
  | udvt v ih =>
    simp only [project] at h
    cases p : project v with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some w =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      exact ih p

private def sourceWordKey : Source.RVal E.layout τ → Source.EM E Γ Source.Step
  | .val x => match x.word with
    | some word => pure (Source.Step.key (Source.wordBytes word))
    | none => Source.EM.halt (.stuck "mapping key")
  | _ => Source.EM.halt (.stuck "mapping key")

private theorem wordKey_source {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (h : projectR x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (stagedWordKey x) (sourceWordKey y) := by
  cases x with
  | val v =>
    simp only [projectR] at h
    cases p : project v with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some w =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      change StoreCopyRuns (Γ := Γ) Eq (match stagedWord v with
        | some word => pure (Source.Step.key (Source.wordBytes word))
        | none => keyHalt (.stuck "mapping key")) _
      rw [stagedWord_source p]
      unfold sourceWordKey
      dsimp only
      cases w.word with
      | none => exact fun _ _ state => ⟨.error (.stuck "mapping key"), state⟩
      | some word => exact fun _ _ state => ⟨.ok rfl, state⟩
  | const _ | strLit _ | hex _ _ =>
    have same := Option.some.inj h
    subst y
    exact fun _ _ state => ⟨.error (.stuck "mapping key"), state⟩
  | tuple xs =>
    simp only [projectR] at h
    cases p : projectRs xs with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some ys =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      exact fun _ _ state => ⟨.error (.stuck "mapping key"), state⟩

private theorem sourceKeyStep_eq (F : Source.Fr) (fuel : Nat) (y : Source.RVal E.layout τ) :
    (Source.keyStep F fuel y : Source.EM E Γ Source.Step) =
      if keyUsesBytes τ then do let bs ← Source.bytesOfRV F fuel y; pure (Source.Step.key bs)
      else sourceWordKey y := by
  cases τ <;> cases y <;> rfl

/-- Staged and original executions select the same path step, or the same
first error, and relate the states actually reached by byte lookup or copy. -/
theorem mappingKey_source (F : Source.Fr) (fuel : Nat) {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (h : projectR x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (mappingKey F fuel x) (Source.keyStep F fuel y) := by
  unfold mappingKey
  rw [sourceKeyStep_eq]
  split
  · apply storeCopyBind_source (bytesOfRaw_source F fuel h)
    intro x y same
    subst y
    exact fun _ _ state => ⟨.ok rfl, state⟩
  · exact wordKey_source h

/-- Fix the concrete key evaluator in the location layer, leaving only the
predecessor expression correspondence to the enclosing induction. -/
theorem evalLocation_withKeys_source (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (loc : Source.RLVal E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (calldataKnown : Bool)
    (childRelated : ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child n.pred e) (Source.evalE G F n.pred e plan calldataKnown)) :
    StoreCopyRuns Eq (evalLocation child (mappingKey F) F n loc) (Source.evalLoc G F n loc plan calldataKnown) :=
  evalLocation_source child (mappingKey F) G F n loc plan calldataKnown childRelated (mappingKey_source F n.pred)

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
