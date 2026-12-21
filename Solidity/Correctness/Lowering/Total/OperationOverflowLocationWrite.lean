import Solidity.Correctness.Lowering.Total.OperationOverflowStorageStoreCorrespondence
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StatePrimitives

/-! Writes to typed locations already selected by the staged evaluator. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private abbrev byteType : Source.STy := .fixedBytes 1 (by decide)

private def sourceByte (v : Source.Val D byteType) : UInt8 :=
  match v with | .fixedBytes bs _ => bs.headD 0

private def stagedByte : SVal D byteType → UInt8
  | .original v => sourceByte v

private def changeSourceByte (i : Nat) (b : UInt8) :
    Source.Data D σ → Source.R (Source.Data D σ)
  | .bytes bs => if i < bs.length then .ok (.bytes (bs.set i b)) else Source.panic .index
  | .string bs => if i < bs.length then .ok (.string (bs.set i b)) else Source.panic .index
  | _ => Source.stuck "not bytes"

private def changeStagedByte (i : Nat) (b : UInt8) : SData D σ → Source.R (SData D σ)
  | .original data => (changeSourceByte i b data).map embedData
  | .bytes bs => if i < bs.length then .ok (.bytes (bs.set i b)) else Source.panic .index
  | .string bs => if i < bs.length then .ok (.string (bs.set i b)) else Source.panic .index
  | _ => Source.stuck "not bytes"

private def editInHeap (heap : HeapView E) (addr : Nat)
    (edit : ∀ {σ}, SData E.layout σ → Source.R (SData E.layout σ)) : Source.R Unit × HeapView E :=
  match heap.get addr with
  | none => (.error (.stuck "dangling memory reference"), heap)
  | some ⟨σ, x⟩ =>
    match edit x with
    | .error e => (.error e, heap)
    | .ok y => heap.put addr ⟨σ, y⟩

private def writeActive (write : HeapView E → Source.R Unit × HeapView E) : StoreCopyM E Γ Unit :=
  OptionT.mk (ExceptT.mk fun s =>
    match s.core.spaces.get s.core.spaces.active with
    | none => (.ok none, s)
    | some heap =>
      match write heap with
      | (.error h, _) => (.error (.source h), s)
      | (.ok (), reached) =>
        (.ok (some ()), { s with core := s.core.setSpaces (s.core.spaces.replaceActive reached) }))

/-- Use the resolved location exactly once. A missing active heap is an
unavailable observation, distinct from errors on a present heap. -/
def SM.writeResolvedLocation (F : Source.Fr) (fuel : Nat) (loc : Source.Loc E.layout Γ τ)
    (value : SVal E.layout τ) : StoreCopyM E Γ Unit :=
  match loc with
  | .local i => OptionT.lift (SM.setLocal i value)
  | .stor p =>
    if τ.byRef then (storageStoreAt F fuel).val τ p value else OptionT.lift (SM.writeAt F p value)
  | .mem a i => writeActive (fun heap => heap.setElement a i value)
  | .memByte a i => writeActive (fun heap => editInHeap heap a (changeStagedByte i (stagedByte value)))
  | .cd _ | .cdBytes _ _ | .cdString _ _ | .cdArray _ _ | .cdFixedArray _ _ =>
    OptionT.lift (SM.halt (.source (.stuck "calldata is read only")))

private theorem changeStagedByte_source {x : SData D σ} {y : Source.Data D σ}
    (related : DataRep D x y) (i : Nat) (b : UInt8) :
    Unchecked.ResultRel (DataRep D) (changeStagedByte i b x) (changeSourceByte i b y) := by
  cases related with
  | original y =>
    change Unchecked.ResultRel (DataRep D) ((changeSourceByte i b y).map embedData) (changeSourceByte i b y)
    cases changeSourceByte i b y with
    | error h => rfl
    | ok value => exact dataRep_embed value
  | bytes bs =>
    by_cases h : i < bs.length
    · simp only [changeStagedByte, changeSourceByte, if_pos h, Unchecked.ResultRel]
      exact .bytes _
    · simp only [changeStagedByte, changeSourceByte, if_neg h, Unchecked.ResultRel, Source.panic]
  | string bs =>
    by_cases h : i < bs.length
    · simp only [changeStagedByte, changeSourceByte, if_pos h, Unchecked.ResultRel]
      exact .string _
    · simp only [changeStagedByte, changeSourceByte, if_neg h, Unchecked.ResultRel, Source.panic]
  | array => rfl
  | struct => rfl
  | value => rfl

private def editSourceMemory (addr : Nat)
    (edit : ∀ {σ}, Source.Data E.layout σ → Source.R (Source.Data E.layout σ)) : Source.EM E Γ Unit := do
  let ⟨σ, x⟩ ← Source.heapObj addr
  let y ← Source.EM.lift (edit x)
  Source.heapPut addr ⟨σ, y⟩

private theorem sourceMemByte_write (F : Source.Fr) (fuel a i : Nat) (v : Source.Val E.layout byteType)
    (t : Source.EMState E Γ) :
    (Source.writeLoc F fuel (.memByte a i) v).run t =
      (editSourceMemory a (changeSourceByte i (sourceByte v))).run t := by
  cases v with
  | fixedBytes bs length =>
    simp only [Source.writeLoc, editSourceMemory, Source.Hoare.run_bind, source_heapObj_run]
    cases t.2.heap.get a with
    | none => rfl
    | some obj =>
      obtain ⟨_, value⟩ := obj
      cases value with
      | bytes data => by_cases h : i < data.length <;> simp [changeSourceByte, sourceByte, h] <;> rfl
      | string data => by_cases h : i < data.length <;> simp [changeSourceByte, sourceByte, h] <;> rfl
      | val => rfl
      | array => rfl
      | struct => rfl
      | mapping => rfl
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

private theorem editInHeap_source (t : Source.EMState E Γ) (heap : HeapView E)
    (heaps : HeapRep heap t.2.heap) (addr : Nat)
    (left : ∀ {σ}, SData E.layout σ → Source.R (SData E.layout σ))
    (right : ∀ {σ}, Source.Data E.layout σ → Source.R (Source.Data E.layout σ))
    (edits : ∀ {σ} {x : SData E.layout σ} {y : Source.Data E.layout σ}, DataRep E.layout x y →
      Unchecked.ResultRel (DataRep E.layout) (left x) (right y)) :
    HeapStepRep t (editInHeap heap addr left) ((editSourceMemory addr right).run t) := by
  have found := heaps.get addr
  simp only [editInHeap, editSourceMemory, Source.Hoare.run_bind, source_heapObj_run]
  generalize hl : heap.get addr = staged at found ⊢
  generalize hr : t.2.heap.get addr = original at found ⊢
  cases found with
  | none => exact ⟨rfl, heaps, rfl⟩
  | some data =>
    dsimp only
    have edit := edits data
    rename_i σ x y
    cases hs : left x with
    | error h =>
      cases ht : right y with
      | error k =>
        have same : h = k := by simpa only [hs, ht, Unchecked.ResultRel] using edit
        subst k
        exact ⟨rfl, heaps, rfl⟩
      | ok z => simp only [hs, ht, Unchecked.ResultRel] at edit
    | ok z =>
      cases ht : right y with
      | error h => simp only [hs, ht, Unchecked.ResultRel] at edit
      | ok w =>
        have updated : DataRep E.layout z w := by simpa only [hs, ht, Unchecked.ResultRel] using edit
        exact heapRep_heapPut_run t heap heaps addr z w updated

private theorem editInHeap_error (heap : HeapView E) (addr : Nat)
    (edit : ∀ {σ}, SData E.layout σ → Source.R (SData E.layout σ)) (h : Source.Halt)
    (failed : (editInHeap heap addr edit).1 = .error h) : (editInHeap heap addr edit).2 = heap := by
  cases found : heap.get addr with
  | none => simp only [editInHeap, found]
  | some obj =>
    obtain ⟨σ, x⟩ := obj
    simp only [editInHeap, found] at failed ⊢
    cases changed : edit x with
    | error e => rfl
    | ok y =>
      simp only [changed, HeapView.put] at failed ⊢
      by_cases typed : heap.ty addr = some σ
      · simp only [if_pos typed, reduceCtorEq] at failed
      · simp only [if_neg typed]

private theorem writeActive_source (write : HeapView E → Source.R Unit × HeapView E)
    (original : Source.EM E Γ Unit)
    (heapRun : ∀ t heap, HeapRep heap t.2.heap → HeapStepRep t (write heap) (original.run t))
    (heapFailure : ∀ heap h, (write heap).1 = .error h → (write heap).2 = heap) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (writeActive write) original := by
  intro s t state
  obtain ⟨heap, present, related⟩ := state.active
  have runs := heapRun t heap related
  have stagedRun : (writeActive write).run.run s =
      match write heap with
      | (.error h, _) => (.error (.source h), s)
      | (.ok (), reached) =>
        (.ok (some ()), { s with core := s.core.setSpaces (s.core.spaces.replaceActive reached) }) := by
    change ((match s.core.spaces.get s.core.spaces.active with
      | none => (.ok none, s)
      | some h => match write h with
        | (.error e, _) => (.error (.source e), s)
        | (.ok (), reached) =>
          (.ok (some ()), { s with core := s.core.setSpaces (s.core.spaces.replaceActive reached) })) : Except (StageHalt E) (Option Unit) × StageState E Γ) = _
    rw [present]
    rfl
  rw [stagedRun]
  obtain ⟨result, reached, frame⟩ := runs
  generalize stage : write heap = left at result reached ⊢
  obtain ⟨left, reachedHeap⟩ := left
  generalize source : original.run t = right at result reached frame ⊢
  obtain ⟨right, reachedState⟩ := right
  cases result
  cases left with
  | error h =>
    have unchanged := heapFailure heap h (congrArg Prod.fst stage)
    have kept : reachedHeap = heap := (congrArg Prod.snd stage).symm.trans unchanged
    refine ⟨.error h, ?_⟩
    rw [frame]
    rw [kept] at reached
    exact ⟨state.storage, heap, present, reached⟩
  | ok outcome =>
    cases outcome
    exact ⟨.ok rfl, frame ▸ storageCopyStateRep_replaceHeap state _ _ reached⟩

/-- Related stored operands give exact Source unit or failure outcomes and a
related effective storage and heap on each actual reached state. -/
theorem writeResolvedLocation_source (F : Source.Fr) (fuel : Nat) (loc : Source.Loc E.layout Γ τ)
    {x : SVal E.layout τ} {y : Source.Val E.layout τ} (related : project x = some y) :
    StoreCopyRuns (Γ := Γ) Eq (SM.writeResolvedLocation F fuel loc x) (Source.writeLoc F fuel loc y) := by
  cases loc with
  | «local» i =>
    intro s t state
    exact ⟨.ok rfl, ⟨state.storage, state.active⟩⟩
  | stor p =>
    unfold SM.writeResolvedLocation Source.writeLoc
    by_cases ref : τ.byRef
    · simp only [if_pos ref]
      exact (storageStoreAt_source F fuel).val τ p related
    · simp only [if_neg ref]
      exact storeUpdate_source fun _ _ state => storageCopyState_writeAt state F p x y related
  | mem a i =>
    apply writeActive_source
    · intro t heap heaps
      exact setElement_related_run t heap heaps a i x y related
    · intro heap h failed
      exact editInHeap_error heap a (fun z => z.setElement i x) h failed
  | memByte a i =>
    have bytes : stagedByte x = sourceByte y := by
      cases x with
      | original v =>
        rw [show SVal.original v = embed v from rfl, project_embed] at related
        cases Option.some.inj related
        rfl
    change StoreCopyRuns (Γ := Γ) Eq
      (writeActive (fun heap => editInHeap heap a (changeStagedByte i (stagedByte x))))
      (Source.writeLoc F fuel (.memByte a i) y)
    rw [bytes]
    apply writeActive_source
    · intro t heap heaps
      rw [sourceMemByte_write]
      exact editInHeap_source t heap heaps a _ _ (fun data => changeStagedByte_source data i (sourceByte y))
    · intro heap h failed
      exact editInHeap_error heap a _ h failed
  | cd _ | cdBytes _ _ | cdString _ _ | cdArray _ _ | cdFixedArray _ _ =>
    exact fun _ _ state => ⟨.error (.stuck "calldata is read only"), state⟩

private theorem localsSet_project (l : SLocals E.layout Γ) (r : Source.Locals E.layout Γ)
    (i : Source.Idx Γ τ) {x : SVal E.layout τ} {y : Source.Val E.layout τ} (value : project x = some y)
    (related : ∀ {σ} (j : Source.Idx Γ σ), project (l.get j) = some (r.get j)) :
    ∀ {σ} (j : Source.Idx Γ σ), project ((l.set i x).get j) = some ((r.set i y).get j) := by
  induction i with
  | here =>
    cases l
    cases r
    intro σ j
    cases j with
    | here => exact value
    | there j => exact related (.there j)
  | there i ih =>
    cases l
    cases r
    intro σ j
    cases j with
    | here => exact related .here
    | there j => exact ih _ _ value (fun k => related (.there k)) j

/-- The actual local-write branch preserves pointwise related active locals,
including the selected updated index and every other local. -/
theorem writeResolvedLocal_source (F : Source.Fr) (fuel : Nat) (s : StageState E Γ)
    (t : Source.EMState E Γ) (i : Source.Idx Γ τ) {x : SVal E.layout τ} {y : Source.Val E.layout τ}
    (value : project x = some y)
    (locals : ∀ {σ} (j : Source.Idx Γ σ), project (s.core.active.values.get j) = some (t.1.get j)) :
    let left := ((SM.writeResolvedLocation F fuel (.local i) x).run.run s).2
    let right := ((Source.writeLoc F fuel (.local i) y).run t).2
    ∀ {σ} (j : Source.Idx Γ σ), project (left.core.active.values.get j) = some (right.1.get j) :=
  localsSet_project _ _ i value locals

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
