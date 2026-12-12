import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyState
import Solidity.Correctness.Lowering.Total.OperationOverflowByteStringCopy
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

/-! Read lengths and select array locations using the effective staged state. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private inductive LengthInput where
  | fixed (len : Nat)
  | storage (p : Source.SPath)
  | memory (addr : Nat)
  | invalid

private def lengthInput : {τ : Source.STy} → Source.Val D τ → LengthInput
  | .array _ _ (some len), _ => .fixed len
  | _, .storRef _ p => .storage p
  | _, .cdRef _ _ len => .fixed len
  | _, .memRef _ addr => .memory addr
  | .fixedBytes len _, _ => .fixed len
  | _, _ => .invalid

private def originalDataLength : Source.Data D τ → Source.R Nat
  | .array len _ _ => .ok len
  | .bytes bs | .string bs => .ok bs.length
  | _ => Source.stuck "length"

private def stagedDataLength : SData D τ → Source.R Nat
  | .original d => originalDataLength d
  | .array len _ _ => .ok len
  | .bytes bs | .string bs => .ok bs.length
  | _ => Source.stuck "length"

private def originalMemoryLength (addr : Nat) : Source.EM E Γ Nat := do
  match ← Source.heapObj addr with
  | ⟨_, .array len _ _⟩ => pure len
  | ⟨_, .bytes bs⟩ | ⟨_, .string bs⟩ => pure bs.length
  | _ => Source.EM.halt (.stuck "length")

private def sourceLength (F : Source.Fr) : LengthInput → Source.EM E Γ Nat
  | .fixed len => pure len
  | .storage p => Source.readLen F p
  | .memory addr => originalMemoryLength addr
  | .invalid => Source.EM.halt (.stuck "length")

private def heapLength (heap : HeapView E) (addr : Nat) : Source.R Nat :=
  match heap.get addr with
  | none => Source.stuck "dangling memory reference"
  | some ⟨_, value⟩ => stagedDataLength value

private def stagedMemoryLength (addr : Nat) : SM E Γ (Option Nat) := do
  let s ← getThe (StageState E Γ)
  match s.core.spaces.get s.core.spaces.active with
  | none => pure none
  | some heap => SM.liftSource ((heapLength heap addr).map some)

private def stagedLength (F : Source.Fr) : LengthInput → SM E Γ (Option Nat)
  | .fixed len => pure (some len)
  | .storage p => SM.observeStorageLength F p
  | .memory addr => stagedMemoryLength addr
  | .invalid => SM.halt (.source (.stuck "length"))

/-- A fixed array length does not inspect its reference. Dynamic length reads
use the active staged storage or heap view and retain unavailable observations. -/
def SM.lengthOfResolved (F : Source.Fr) : SVal E.layout τ → SM E Γ (Option Nat)
  | .original v => stagedLength F (lengthInput v)
  | .wideInt _ _ | .udvt _ => stagedLength F .invalid

private def ReadRuns (staged : SM E Γ (Option α)) (original : Source.EM E Γ α)
    (s : StageState E Γ) (t : Source.EMState E Γ) : Prop :=
  (staged.run s).1 = ((original.run t).1.map some).mapError StageHalt.source ∧
    ((staged.run s).2, (original.run t).2) = (s, t)

private theorem originalMemoryLength_run (addr : Nat) (t : Source.EMState E Γ) :
    (originalMemoryLength addr).run t =
      (match t.2.heap.get addr with
       | none => Source.stuck "dangling memory reference"
       | some ⟨_, value⟩ => originalDataLength value, t) := by
  rw [originalMemoryLength, Source.Hoare.run_bind, source_heapObj_run]
  cases t.2.heap.get addr with
  | none => rfl
  | some obj =>
    obtain ⟨_, value⟩ := obj
    cases value <;> rfl

private theorem heapLength_source (heap : HeapView E) (t : Source.EMState E Γ)
    (relation : HeapRep heap t.2.heap) (addr : Nat) :
    (heapLength heap addr, t) = (originalMemoryLength addr).run t := by
  rw [originalMemoryLength_run]
  have found := relation.get addr
  unfold heapLength
  generalize heapGet : heap.get addr = staged at found ⊢
  generalize sourceGet : t.2.heap.get addr = original at found ⊢
  cases found with
  | none => rfl
  | some data => cases data <;> rfl

private theorem stagedMemoryLength_source (s : StageState E Γ) (t : Source.EMState E Γ)
    (related : StorageCopyStateRep s t) (addr : Nat) :
    ReadRuns (stagedMemoryLength addr) (originalMemoryLength addr) s t := by
  obtain ⟨heap, present, reps⟩ := related.active
  have run : (stagedMemoryLength addr).run s =
      (((heapLength heap addr).map some).mapError StageHalt.source, s) := by
    rw [stagedMemoryLength, sm_bind_run]
    have getState : (getThe (StageState E Γ) : SM E Γ _).run s = (.ok s, s) := rfl
    rw [getState]
    dsimp only
    rw [present, sm_liftSource_run]
  unfold ReadRuns
  rw [run, ← heapLength_source heap t reps addr]
  exact ⟨rfl, rfl⟩

private theorem stagedStorageLength_source (s : StageState E Γ) (t : Source.EMState E Γ)
    (related : StorageCopyStateRep s t) (F : Source.Fr) (p : Source.SPath) :
    ReadRuns (SM.observeStorageLength F p) (Source.readLen F p) s t := by
  obtain ⟨value, states⟩ := storageCopyState_readAt related F p (.int .u256)
  unfold ReadRuns SM.observeStorageLength Source.readLen
  rw [sm_bind_run, Source.Hoare.run_bind]
  generalize hl : (SM.readAt F p (.int .u256)).run s = left at value states ⊢
  generalize hr : (Source.readAt F p (.int .u256)).run t = right at value states ⊢
  obtain ⟨left, reached⟩ := left
  obtain ⟨right, reachedSource⟩ := right
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj states
  cases left with
  | error h =>
    cases right with
    | error k =>
      change Except.error h = Except.error (.source k) at value
      cases Except.error.inj value
      exact ⟨rfl, rfl⟩
    | ok y => cases value
  | ok x =>
    cases right with
    | error k => cases value
    | ok y =>
      change Except.ok (project x) = Except.ok (some y) at value
      have projected := Except.ok.inj value
      cases y with
      | int n h =>
        change Except.ok ((project x).map _) = Except.ok (some n.toNat) ∧ _
        rw [projected]
        exact ⟨rfl, rfl⟩
      | memRef impossible _ => cases impossible
      | storRef impossible _ => cases impossible
      | cdRef impossible _ _ => cases impossible

private theorem sourceLength_eq (F : Source.Fr) (v : Source.Val E.layout τ)
    (t : Source.EMState E Γ) : (sourceLength F (lengthInput v)).run t = (Source.lengthOf F v).run t := by
  cases τ <;> try (cases v <;> rfl)
  case array loc element size => cases size <;> cases v <;> rfl

private theorem stagedLength_source (F : Source.Fr) (input : LengthInput)
    (s : StageState E Γ) (t : Source.EMState E Γ) (related : StorageCopyStateRep s t) :
    ReadRuns (stagedLength F input) (sourceLength F input) s t := by
  cases input with
  | fixed len => exact ⟨rfl, rfl⟩
  | storage p => exact stagedStorageLength_source s t related F p
  | memory addr => exact stagedMemoryLength_source s t related addr
  | invalid => exact ⟨rfl, rfl⟩

private theorem stagedLength_project (F : Source.Fr) {x : SVal E.layout τ} {y : Source.Val E.layout τ}
    (related : project x = some y) :
    (SM.lengthOfResolved F x : SM E Γ _) = stagedLength F (lengthInput y) := by
  cases x with
  | original v =>
    rw [show SVal.original v = embed v from rfl, project_embed] at related
    cases Option.some.inj related
    rfl
  | wideInt signed n =>
    cases y with
    | int => rfl
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible
  | udvt v =>
    cases y with
    | udvt => rfl
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

/-- All typed reference lengths agree with the actual Source operation and
retain both reached states. Pending values remain in the runtime domain. -/
theorem lengthOfResolved_source (F : Source.Fr) (s : StageState E Γ) (t : Source.EMState E Γ)
    (state : StorageCopyStateRep s t) {x : SVal E.layout τ} {y : Source.Val E.layout τ}
    (related : project x = some y) :
    (let left := (SM.lengthOfResolved F x).run s
     let right := (Source.lengthOf F y).run t
     left.1 = (right.1.map some).mapError StageHalt.source ∧ (left.2, right.2) = (s, t)) := by
  change ReadRuns (SM.lengthOfResolved F x) (Source.lengthOf F y) s t
  rw [stagedLength_project F related]
  unfold ReadRuns
  rw [← sourceLength_eq F y t]
  exact stagedLength_source F (lengthInput y) s t state

private def arrayElementLocation (v : Source.Val D (.array loc σ size)) (i : Nat) :
    Source.Loc D Γ σ :=
  match v with
  | .storRef _ p => .stor (p.go (.index i))
  | .memRef _ addr => .mem addr i
  | .cdRef _ offset _ =>
    if σ.isValueTy then .cd (offset + 32 * i) else Source.cdIndexLoc offset i σ

/-- Select the actual location after the length read and bounds check. -/
def SM.indexArrayResolved (F : Source.Fr) :
    SVal E.layout (.array loc σ size) → Nat → SM E Γ (Option (Source.Loc E.layout Γ σ))
  | .original value, i => do
    match ← SM.lengthOfResolved F (embed value) with
    | none => pure none
    | some len =>
      if i < len then pure (some (arrayElementLocation value i))
      else SM.liftSource (Source.panic .index)

/-- The selected storage path, memory index or calldata location is exact.
A bounds failure retains the original index-panic data and both states. -/
theorem indexArrayResolved_source (F : Source.Fr) (s : StageState E Γ) (t : Source.EMState E Γ)
    (state : StorageCopyStateRep s t) {x : SVal E.layout (.array loc σ size)}
    {y : Source.Val E.layout (.array loc σ size)} (related : project x = some y) (i : Nat) :
    (let left := (SM.indexArrayResolved F x i).run s
     let right := (Source.indexLoc F y i).run t
     left.1 = (right.1.map some).mapError StageHalt.source ∧ (left.2, right.2) = (s, t)) := by
  cases x with
  | original value =>
    rw [show SVal.original value = embed value from rfl, project_embed] at related
    obtain rfl := Option.some.inj related
    obtain ⟨result, reached⟩ := lengthOfResolved_source F s t state (project_embed value)
    dsimp only at result reached ⊢
    simp only [SM.indexArrayResolved, Source.indexLoc, sm_bind_run, Source.Hoare.run_bind]
    generalize hl : (SM.lengthOfResolved F (embed value)).run s = left at result reached ⊢
    generalize hr : (Source.lengthOf F value : Source.EM E Γ Nat).run t = right at result reached ⊢
    obtain ⟨left, reachedStage⟩ := left
    obtain ⟨right, reachedSource⟩ := right
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj reached
    cases right with
    | error h =>
      change left = .error (.source h) at result
      subst left
      exact ⟨rfl, rfl⟩
    | ok len =>
      change left = .ok (some len) at result
      subst left
      by_cases bound : i < len
      · simp only [if_pos bound]
        cases value with
        | storRef h p => exact ⟨rfl, rfl⟩
        | memRef h addr => exact ⟨rfl, rfl⟩
        | cdRef h offset len =>
          by_cases scalar : σ.isValueTy
          · simp only [arrayElementLocation, if_pos scalar]
            exact ⟨rfl, rfl⟩
          · simp only [arrayElementLocation, if_neg scalar]
            exact ⟨rfl, rfl⟩
      · simp only [if_neg bound]
        exact ⟨rfl, rfl⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
