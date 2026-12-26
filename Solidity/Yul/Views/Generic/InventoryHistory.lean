import Solidity.Yul.Views.Generic.InventoryCodec

/-!
# Chronological snapshots of a typed heap inventory

Each supplied raw map is written by the actual typed Source writes and carries its
refreshed placement, images and original allocation history. An unsupported map stops
the run before any of its writes and keeps the exact remaining suffix.
-/
namespace Solidity.Yul.Views

/-- Physical evidence only: the logical state remains the actual Source state
index. Completeness and uniqueness are proved separately when initially true. -/
structure SnapshotCursor {E : Source.Env} {Γ : Source.RCtx}
    {origin : Source.Heap E.layout} (allocated : Placement origin) (s : Source.EMState E Γ) where
  placement : Placement s.2.heap
  history : RetainedAllocation allocated placement
  entries : List (MixedHeapEntry placement)

/-- The reached state with its cursor, and the maps not executed. -/
structure SnapshotProgress {E : Source.Env} {Γ : Source.RCtx}
    {origin : Source.Heap E.layout} (allocated : Placement origin) where
  current : Σ s : Source.EMState E Γ, SnapshotCursor allocated s
  pending : List ByteView

variable {E : Source.Env} {Γ : Source.RCtx} {origin h : Source.Heap E.layout}

private theorem transport_cursor
    (allocated : Placement origin) {s t : Source.EMState E Γ} (same : s=t)
    (c : SnapshotCursor allocated t) :
    (⟨s,same.symm ▸ c⟩ : Σ next, SnapshotCursor allocated next)=⟨t,c⟩ := by
  cases same; rfl

namespace InventoryCodec
variable (D : InventoryCodec E)

/-- Execute existing prepared Source writes, retaining their actual result state.
The dependent cursor is transported by a proved equality, never an assumed law. -/
def snapshotStep
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) : Option (Σ next : Source.EMState E Γ, SnapshotCursor allocated next) :=
  (D.updates allocated c.placement c.entries c.entries m).map fun us =>
    let r := realizeInventory allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries
    let actual := (runInventoryUpdates us).run s
    have stateEq : actual.2=withSourceHeap s r.heap :=
      congrArg Prod.snd (realizeInventory_run allocated c.placement c.history us s c.placement c.history rfl c.entries)
    ⟨actual.2,stateEq.symm ▸ (⟨r.placement,r.history,r.entries⟩ : SnapshotCursor allocated (withSourceHeap s r.heap))⟩

/-- The dependent carrier is derived from the same concrete typed realization. -/
theorem snapshotStep_eq
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) :
    D.snapshotStep allocated s c m =
      (D.updates allocated c.placement c.entries c.entries m).map (fun us =>
        let r := realizeInventory allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries
        ⟨withSourceHeap s r.heap,⟨r.placement,r.history,r.entries⟩⟩) := by
  unfold snapshotStep
  apply congrArg (fun f => (D.updates allocated c.placement c.entries c.entries m).map f)
  funext us
  have actual := realizeInventory_run allocated c.placement c.history us s c.placement c.history rfl c.entries
  exact transport_cursor allocated (congrArg Prod.snd actual) _

/-- Erasing only physical evidence gives the existing actual Source entry point. -/
theorem snapshotStep_source
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) :
    (D.snapshotStep allocated s c m).map (fun next => ((.ok () : Except Source.Halt Unit),next.1)) =
      D.writeback s allocated c.placement c.history c.entries m := by
  rw [snapshotStep_eq,Option.map_map]
  unfold writeback
  apply congrArg (fun f => (D.updates allocated c.placement c.entries c.entries m).map f)
  funext us
  exact (realizeInventory_run allocated c.placement c.history us s c.placement c.history rfl c.entries).symm

/-- Successful physical steps preserve every original owner heap typing. -/
theorem snapshotStep_MemOK
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) (next : Σ t,SnapshotCursor allocated t)
    (step : D.snapshotStep allocated s c m=some next)
    (H : Source.HeapTy) (ok : Source.MemOK E H s) : Source.MemOK E H next.1 := by
  have actual : D.writeback s allocated c.placement c.history c.entries m=some (.ok (),next.1) :=
    (D.snapshotStep_source allocated s c m).symm.trans (congrArg (Option.map (fun n => ((.ok () : Except Source.Halt Unit),n.1))) step)
  exact D.writeback_MemOK H s allocated c.placement c.history c.entries m _ actual ok

/-- Whole administrative state, original placement choices and exact heap
inventory metadata follow the actual writes; completeness is not assumed. -/
theorem snapshotStep_preserves
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) (next : Σ t,SnapshotCursor allocated t)
    (step : D.snapshotStep allocated s c m=some next) :
    next.1=withSourceHeap s next.1.2.heap ∧ next.1.2.heap.ty=s.2.heap.ty ∧
    next.1.2.heap.next=s.2.heap.next ∧ next.2.placement.address=c.placement.address ∧
    next.2.placement.free=c.placement.free ∧
    next.2.entries.map MixedHeapEntry.id=c.entries.map MixedHeapEntry.id ∧
    (CoversMixedHeap c.entries → CoversMixedHeap next.2.entries) := by
  rw [snapshotStep_eq] at step
  obtain ⟨us,decoded,same⟩ := Option.map_eq_some_iff.mp step
  subst next
  dsimp only
  have choices := realizeInventory_choices allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries
  exact ⟨rfl,realizeInventory_types allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries,
    choices.2.2,choices.1,choices.2.1,realizeInventory_ids allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries,
    realizeInventory_coverage allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries⟩

/-- Every successful supplied snapshot is reconstructed as a COMPLETE byte map,
including residual words, without a caller-supplied final-view equation. -/
theorem snapshotStep_reencode
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) (next : Σ t,SnapshotCursor allocated t)
    (step : D.snapshotStep allocated s c m=some next) :
    encodeMixedHeap next.2.placement next.2.entries m=m := by
  rw [snapshotStep_eq] at step
  obtain ⟨us,decoded,same⟩ := Option.map_eq_some_iff.mp step
  subst next
  let r := realizeInventory allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries
  obtain ⟨ids,raw⟩ := D.updates_spec allocated c.placement c.entries c.entries m us decoded
  have images := realizeInventory_images allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries m raw (by
    intro e member outside
    have present : e.id ∈ us.map (fun u => u.entry.id) := by
      rw [ids]
      exact List.mem_map.mpr ⟨e,member,rfl⟩
    obtain ⟨u,member,eq⟩ := List.mem_map.mp present
    exact False.elim (outside u member eq.symm))
  apply encodeMixedHeap_unchanged
  intro e member
  have reads := e.image.encode_reads m (r.placement.address e.id)
  rw [images e member] at reads
  exact reads

/-- Stop BEFORE executing an unsupported snapshot; keep all prior Source writes. -/
def runSnapshots
    (allocated : Placement origin) : (s : Source.EMState E Γ) → SnapshotCursor allocated s →
      List ByteView → SnapshotProgress (Γ:=Γ) allocated
  | s,c,[] => ⟨⟨s,c⟩,[]⟩
  | s,c,m::ms =>
    match D.snapshotStep allocated s c m with
    | none => ⟨⟨s,c⟩,m::ms⟩
    | some next => runSnapshots allocated next.1 next.2 ms

/-- A successful singleton returns the exact dependent step result. -/
theorem runSnapshots_single
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) (next : Σ t,SnapshotCursor allocated t)
    (step : D.snapshotStep allocated s c m=some next) :
    D.runSnapshots allocated s c [m]=⟨next,[]⟩ := by
  simp only [runSnapshots,step]

/-- Every original owner typing survives the successful prefix, even when
later canonical preparation is unsupported. -/
theorem runSnapshots_MemOK
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (ms : List ByteView) (H : Source.HeapTy) (ok : Source.MemOK E H s) :
    Source.MemOK E H (D.runSnapshots allocated s c ms).current.1 := by
  induction ms generalizing s with
  | nil => exact ok
  | cons m ms ih =>
    unfold runSnapshots
    cases step : D.snapshotStep allocated s c m with
    | none => exact ok
    | some next => exact ih next.1 next.2 (D.snapshotStep_MemOK allocated s c m next step H ok)

/-- Coverage, inventory identity, placement/free choice, heap typing/next and
WHOLE administrative state are retained through arbitrary snapshot changes. -/
theorem runSnapshots_preserves
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (ms : List ByteView) :
    let out := (D.runSnapshots allocated s c ms).current
    out.1=withSourceHeap s out.1.2.heap ∧ out.1.2.heap.ty=s.2.heap.ty ∧
    out.1.2.heap.next=s.2.heap.next ∧ out.2.placement.address=c.placement.address ∧
    out.2.placement.free=c.placement.free ∧
    out.2.entries.map MixedHeapEntry.id=c.entries.map MixedHeapEntry.id ∧
    (CoversMixedHeap c.entries → CoversMixedHeap out.2.entries) := by
  induction ms generalizing s with
  | nil => exact ⟨(withSourceHeap_unchanged s).symm,rfl,rfl,rfl,rfl,rfl,id⟩
  | cons m ms ih =>
    unfold runSnapshots
    cases step : D.snapshotStep allocated s c m with
    | none => exact ⟨(withSourceHeap_unchanged s).symm,rfl,rfl,rfl,rfl,rfl,id⟩
    | some next =>
      have one := D.snapshotStep_preserves allocated s c m next step
      have tail := ih next.1 next.2
      refine ⟨tail.1.trans ?_,tail.2.1.trans one.2.1,tail.2.2.1.trans one.2.2.1,
        tail.2.2.2.1.trans one.2.2.2.1,tail.2.2.2.2.1.trans one.2.2.2.2.1,
        tail.2.2.2.2.2.1.trans one.2.2.2.2.2.1,fun full => tail.2.2.2.2.2.2 (one.2.2.2.2.2.2 full)⟩
      exact (congrArg (fun st => withSourceHeap st
        (D.runSnapshots allocated next.1 next.2 ms).current.1.2.heap) one.1).trans rfl

/-- Pending is the exact unexecuted suffix: its first snapshot cannot prepare
against the retained prefix state/cursor. It is not an execution error code. -/
theorem runSnapshots_stopped
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (ms : List ByteView) (m : ByteView) (rest : List ByteView)
    (pending : (D.runSnapshots allocated s c ms).pending=m::rest) :
    let out := (D.runSnapshots allocated s c ms).current
    D.snapshotStep allocated out.1 out.2 m=none := by
  induction ms generalizing s with
  | nil => cases pending
  | cons a ms ih =>
    unfold runSnapshots at pending ⊢
    cases step : D.snapshotStep allocated s c a with
    | none =>
      simp only [step] at pending ⊢
      cases pending
      exact step
    | some next =>
      simp only [step] at pending ⊢
      exact ih next.1 next.2 pending

/-- Concatenation preserves exact prefixes. An unsupported earlier snapshot
retains its original state and appends the untouched later inputs to pending. -/
theorem runSnapshots_append
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (xs ys : List ByteView) :
    D.runSnapshots allocated s c (xs++ys)=
      let done := D.runSnapshots allocated s c xs
      if done.pending.isEmpty then D.runSnapshots allocated done.current.1 done.current.2 ys
      else ⟨done.current,done.pending++ys⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons m xs ih =>
    simp only [List.cons_append,runSnapshots]
    cases step : D.snapshotStep allocated s c m with
    | none => rfl
    | some next => exact ih next.1 next.2

/-- No input snapshots disappear: pending is an actual suffix of the supplied
chronological list, including the first unsupported preparation if any. -/
theorem runSnapshots_suffix
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (ms : List ByteView) :
    ∃ done,ms=done++(D.runSnapshots allocated s c ms).pending := by
  induction ms generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons m ms ih =>
    unfold runSnapshots
    cases step : D.snapshotStep allocated s c m with
    | none => exact ⟨[],rfl⟩
    | some next =>
      obtain ⟨done,same⟩ := ih next.1 next.2
      exact ⟨m::done,congrArg (List.cons m) same⟩

/-- Complete-prefix execution resumes from the actual returned state/cursor. -/
theorem runSnapshots_resume
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (xs ys : List ByteView) (complete : (D.runSnapshots allocated s c xs).pending=[]) :
    D.runSnapshots allocated s c (xs++ys)=
      D.runSnapshots allocated (D.runSnapshots allocated s c xs).current.1
        (D.runSnapshots allocated s c xs).current.2 ys := by
  simp only [runSnapshots_append,complete,List.isEmpty_nil,↓reduceIte]

/-- Completing a nonempty snapshot sequence reconstructs the entire LAST
supplied raw map, including its residual bytes, from the final physical cursor. -/
theorem runSnapshots_reencode_last
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (xs : List ByteView) (m : ByteView)
    (complete : (D.runSnapshots allocated s c (xs++[m])).pending=[]) :
    let out := (D.runSnapshots allocated s c (xs++[m])).current
    encodeMixedHeap out.2.placement out.2.entries m=m := by
  rw [runSnapshots_append] at complete ⊢
  dsimp only
  cases pending : (D.runSnapshots allocated s c xs).pending with
  | nil =>
    simp only [pending,List.isEmpty_nil,↓reduceIte] at complete ⊢
    simp only [runSnapshots] at complete ⊢
    cases step : D.snapshotStep allocated (D.runSnapshots allocated s c xs).current.1
        (D.runSnapshots allocated s c xs).current.2 m with
    | none => simp only [step] at complete; cases complete
    | some next =>
      exact D.snapshotStep_reencode allocated _ _ m next step
  | cons a rest =>
    simp only [pending,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.cons_append] at complete
    cases complete

/-- Rejection is derived from an actual entry whose decoder fails. -/
theorem updates_reject_member
    (allocated : Placement origin) (p : Placement h) (es entries : List (MixedHeapEntry p))
    (e : MixedHeapEntry p) (member : e∈entries) (m : ByteView)
    (rejected : D.update allocated p es e m=none) : D.updates allocated p es entries m=none := by
  induction entries with
  | nil => cases member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst a
      simp only [updates,rejected,Bind.bind,Option.bind_none]
    · unfold updates
      cases first : D.update allocated p es a m with
      | none => rfl
      | some u => simp only [Bind.bind,Option.bind_some,ih tail,Option.bind_none]

theorem snapshotStep_reject_entry
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (e : MixedHeapEntry c.placement) (member : e∈c.entries) (m : ByteView)
    (rejected : D.decode c.placement c.entries e.ty m (c.placement.address e.id)=none) :
    D.snapshotStep allocated s c m=none := by
  have one : D.update allocated c.placement c.entries e m=none := by
    simp only [update,rejected,Bind.bind,Option.bind_none]
  rw [snapshotStep_eq,D.updates_reject_member allocated c.placement c.entries c.entries e member m one]
  rfl

/-- Coverage identifies a real typed entry; decoder failure then rejects the
whole snapshot independently of inventory order and preceding prepared entries. -/
theorem snapshotStep_reject_typed
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (coverage : CoversMixedHeap c.entries) (root : Nat) (τ : Source.STy)
    (typed : s.2.heap.ty root=some τ) (m : ByteView)
    (rejected : D.decode c.placement c.entries τ m (c.placement.address root)=none) :
    D.snapshotStep allocated s c m=none := by
  have present : (s.2.heap.get root).isSome := by
    change (s.2.heap.get root).map Sigma.fst=some τ at typed
    cases found : s.2.heap.get root with
    | none => rw [found] at typed; cases typed
    | some d => rfl
  obtain ⟨e,member,id⟩ := coverage root present
  have entryType := heap_ty_of_get s.2.heap e.id e.ty e.data e.found
  rw [id,typed] at entryType
  have ty : e.ty=τ := (Option.some.inj entryType).symm
  apply D.snapshotStep_reject_entry allocated s c e member m
  rw [ty,id]
  exact rejected

/-- Rejected preparation leaves the full reached cursor and suffix untouched. -/
theorem runSnapshots_rejected
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) (ms : List ByteView) (rejected : D.snapshotStep allocated s c m=none) :
    D.runSnapshots allocated s c (m::ms)=⟨⟨s,c⟩,m::ms⟩ := by
  simp only [runSnapshots,rejected]

/-- Arbitrary residual bytes are retained by encoding the reached view, whose
actual writeback is identity on the entire reached Source state. -/
theorem runSnapshots_replay
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (coverage : CoversMixedHeap c.entries) (distinct : (c.entries.map MixedHeapEntry.id).Nodup)
    (supported : ∀ a τ d,s.2.heap.get a=some ⟨τ,d⟩ → D.Supported τ)
    (ms : List ByteView) (residual : ByteView) :
    let out := (D.runSnapshots allocated s c ms).current
    CoversMixedHeap out.2.entries ∧ (out.2.entries.map MixedHeapEntry.id).Nodup ∧
    D.writeback out.1 allocated out.2.placement out.2.history out.2.entries
      (encodeMixedHeap out.2.placement out.2.entries residual)=some (.ok (),out.1) := by
  have preserved := D.runSnapshots_preserves allocated s c ms
  have covers := preserved.2.2.2.2.2.2 coverage
  have unique : ((D.runSnapshots allocated s c ms).current.2.entries.map MixedHeapEntry.id).Nodup := by
    rw [preserved.2.2.2.2.2.1]
    exact distinct
  have profile := profile_of_types D.Supported s.2.heap (D.runSnapshots allocated s c ms).current.1.2.heap
    preserved.2.1 supported
  exact ⟨covers,unique,D.writeback_encoded _ allocated _ _ _ covers unique
    (fun e _=>profile e.id e.ty e.data e.found) residual⟩

end InventoryCodec
end Solidity.Yul.Views
