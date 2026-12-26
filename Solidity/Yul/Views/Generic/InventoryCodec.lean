import Solidity.Yul.Views.InventoryTraversal
import Solidity.Yul.Views.InventoryUnchanged
import Solidity.Yul.Views.InventoryView
import Solidity.Yul.Views.HeapEnumerationLaws

/-!
# Typed heap inventories over one object decoder

An `InventoryCodec` is a decoder of single heap objects with the four facts that differ
between the nominal, fixed and mixed profiles. Preparation, writeback, the unchanged and
changed views, replay and owner preparation are stated here once. `none` is unsupported
preparation, never a source verdict.
-/
namespace Solidity.Yul.Views

/-- One object decoder and the laws of that decoder alone; no law mentions a writeback. -/
structure InventoryCodec (E : Source.Env) where
  decode : InventoryDecoder E
  /-- The exact types this decoder reads back, not a language admission. -/
  Supported : Source.STy → Prop
  /-- A decoded object encodes to the bytes it was read from. -/
  decode_raw : ∀ {h : Source.Heap E.layout} (p : Placement h) (es : List (MixedHeapEntry p)) (τ : Source.STy)
    (m : ByteView) (base : Nat) (o : InventoryObject p τ), decode p es τ m base=some o → o.image.encode m base=m
  /-- A placed object of a supported type decodes to itself. -/
  object_unchanged : ∀ {h : Source.Heap E.layout} (p : Placement h) (es : List (MixedHeapEntry p)),
    CoversMixedHeap es → ∀ e : MixedHeapEntry p, Supported e.ty → ∀ m : ByteView,
    e.image.Reads m (p.address e.id) → ∃ o,decode p es e.ty m (p.address e.id)=some o ∧ o.data=e.data
  /-- Decoding depends only on heap types, addresses and the pointer candidates. -/
  decode_transport : ∀ {h h' : Source.Heap E.layout} (p : Placement h) (q : Placement h')
    (types : h'.ty=h.ty) (addresses : q.address=p.address) (es : List (MixedHeapEntry p)) (qs : List (MixedHeapEntry q)),
    (∀ τ w,decodeExtendedMemoryMember q qs τ w=decodeExtendedMemoryMember p es τ w) →
    ∀ (τ : Source.STy) (m : ByteView) (base : Nat),
      decode q qs τ m base=(decode p es τ m base).map (InventoryObject.transport q types addresses)
  /-- Every supported live object has a memory image. -/
  image_prepared : ∀ {h : Source.Heap E.layout} (p : Placement h) (a : Nat) (τ : Source.STy)
    (d : Source.Data E.layout τ) (found : h.get a=some ⟨τ,d⟩), Supported τ → Source.Data.Inner d →
    Source.DataOK E h.ty d → (prepareHeapImage p a τ d found).isSome

namespace InventoryCodec
variable {E : Source.Env} {Γ : Source.RCtx} {origin h : Source.Heap E.layout} (D : InventoryCodec E)

def update (allocated : Placement origin) (p : Placement h) (es : List (MixedHeapEntry p))
    (entry : MixedHeapEntry p) (m : ByteView) : Option (OwnedInventoryUpdate allocated p) := do
  let object ← D.decode p es entry.ty m (p.address entry.id)
  if fits : object.shape.size ≤ (allocated.shape entry.id).size then
    pure ⟨entry,object,fits⟩
  else none

def updates (allocated : Placement origin) (p : Placement h) (es : List (MixedHeapEntry p)) :
    List (MixedHeapEntry p) → ByteView → Option (List (OwnedInventoryUpdate allocated p))
  | [], _ => some []
  | entry::rest, m => do
    let first ← D.update allocated p es entry m
    let tail ← updates allocated p es rest m
    pure (first::tail)

def writeback (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (_history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p)) (m : ByteView) :
    Option (Except Source.Halt Unit × Source.EMState E Γ) :=
  (D.updates allocated p es es m).map (fun us => (runInventoryUpdates us).run s)

/-- One prepared object is written back by the single source heap write of its data. -/
theorem writeback_single (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (e : MixedHeapEntry p) (m : ByteView) (o : InventoryObject p e.ty)
    (decoded : D.decode p [e] e.ty m (p.address e.id)=some o)
    (capacity : o.shape.size≤(allocated.shape e.id).size) :
    D.writeback s allocated p history [e] m=some ((Source.heapPut e.id ⟨e.ty,o.data⟩).run s) := by
  have one : D.update allocated p [e] e m=some ⟨e,o,capacity⟩ := by
    unfold update; rw [decoded]; exact dif_pos capacity
  have run : (runInventoryUpdates [(⟨e,o,capacity⟩ : OwnedInventoryUpdate allocated p)]).run s=
      (Source.heapPut e.id ⟨e.ty,o.data⟩).run s := by
    rw [runInventoryUpdates,Source.Hoare.run_bind]
    cases (Source.heapPut e.id ⟨e.ty,o.data⟩ : Source.EM E Γ Unit).run s with
    | mk result out => cases result <;> rfl
  unfold writeback updates
  rw [one]
  exact congrArg some run

/-! ## A supplied raw map -/

theorem update_spec (allocated : Placement origin) (p : Placement h) (es : List (MixedHeapEntry p))
    (e : MixedHeapEntry p) (m : ByteView) (u : OwnedInventoryUpdate allocated p)
    (prepared : D.update allocated p es e m=some u) :
    u.entry=e ∧ u.object.image.encode m (p.address u.entry.id)=m := by
  unfold update at prepared
  cases dec : D.decode p es e.ty m (p.address e.id) with
  | none => rw [dec] at prepared; cases prepared
  | some o =>
    rw [dec] at prepared
    change (if fits : o.shape.size ≤ (allocated.shape e.id).size then some (OwnedInventoryUpdate.mk e o fits) else none)=some u at prepared
    split at prepared
    · cases prepared; exact ⟨rfl,D.decode_raw p es e.ty m _ o dec⟩
    · cases prepared

theorem updates_spec (allocated : Placement origin) (p : Placement h) (es entries : List (MixedHeapEntry p))
    (m : ByteView) (us : List (OwnedInventoryUpdate allocated p))
    (prepared : D.updates allocated p es entries m=some us) :
    us.map (fun u => u.entry.id)=entries.map MixedHeapEntry.id ∧
      ∀ u ∈ us,u.object.image.encode m (p.address u.entry.id)=m := by
  induction entries generalizing us with
  | nil => cases prepared; exact ⟨rfl,fun u member => nomatch member⟩
  | cons e entries ih =>
    unfold updates at prepared
    cases one : D.update allocated p es e m with
    | none => rw [one] at prepared; cases prepared
    | some u =>
      cases tail : D.updates allocated p es entries m with
      | none => rw [one,tail] at prepared; cases prepared
      | some rest =>
        rw [one,tail] at prepared
        cases prepared
        obtain ⟨entry,raw⟩ := D.update_spec allocated p es e m u one
        obtain ⟨ids,raws⟩ := ih rest tail
        exact ⟨by simp only [List.map_cons,entry,ids],List.forall_mem_cons.mpr ⟨raw,raws⟩⟩

/-- Reencoding all prepared objects reproduces the supplied map, padding included. -/
theorem reencode_raw (allocated : Placement origin) (p : Placement h) (es entries : List (MixedHeapEntry p))
    (m : ByteView) (us : List (OwnedInventoryUpdate allocated p))
    (prepared : D.updates allocated p es entries m=some us) : reencodeInventory us m=m := by
  have all := (D.updates_spec allocated p es entries m us prepared).2
  clear prepared
  induction us with
  | nil => rfl
  | cons u rest ih =>
    rw [reencodeInventory,ih (fun v member => all v (List.mem_cons_of_mem _ member))]
    exact all u List.mem_cons_self

theorem writeback_MemOK (H : Source.HeapTy) (s : Source.EMState E Γ) (allocated : Placement origin)
    (p : Placement s.2.heap) (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p))
    (m : ByteView) (result : Except Source.Halt Unit × Source.EMState E Γ)
    (prepared : D.writeback s allocated p history es m = some result)
    (ok : Source.MemOK E H s) : Source.MemOK E H result.2 := by
  obtain ⟨us,_,same⟩ := Option.map_eq_some_iff.mp prepared
  subst result
  exact runInventoryUpdates_MemOK us H s (fun u _ => u.object.image.dataOK) ok

/-! ## The unchanged view -/

theorem update_unchanged (allocated : Placement origin) (p : Placement h) (history : RetainedAllocation allocated p)
    (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es) (e : MixedHeapEntry p)
    (supported : D.Supported e.ty) (m : ByteView) (reads : e.image.Reads m (p.address e.id)) :
    ∃ u,D.update allocated p es e m=some u ∧ h.get u.entry.id=some ⟨u.entry.ty,u.object.data⟩ := by
  obtain ⟨o,decoded,same⟩ := D.object_unchanged p es coverage e supported m reads
  have shape : o.shape=p.shape e.id := memoryShape_unique (same ▸ o.shaped) (p.typed e.id _ _ e.found)
  have present : (h.cells e.id).isSome := by change (h.get e.id).isSome=true; rw [e.found]; rfl
  have capacity : o.shape.size≤(allocated.shape e.id).size := by rw [shape]; exact history.fits e.id present
  refine ⟨⟨e,o,capacity⟩,?_,?_⟩
  · unfold update
    rw [decoded]
    exact dif_pos capacity
  · change h.get e.id=some ⟨e.ty,o.data⟩
    rw [same]
    exact e.found

theorem updates_unchanged (allocated : Placement origin) (p : Placement h) (history : RetainedAllocation allocated p)
    (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es) (entries : List (MixedHeapEntry p))
    (supported : ∀ e ∈ entries,D.Supported e.ty) (m : ByteView)
    (reads : ∀ e ∈ entries,e.image.Reads m (p.address e.id)) :
    ∃ us,D.updates allocated p es entries m=some us ∧
      ∀ u ∈ us,h.get u.entry.id=some ⟨u.entry.ty,u.object.data⟩ := by
  induction entries with
  | nil => exact ⟨[],rfl,fun u member => nomatch member⟩
  | cons e entries ih =>
    obtain ⟨u,one,same⟩ := D.update_unchanged allocated p history es coverage e
      (supported e List.mem_cons_self) m (reads e List.mem_cons_self)
    obtain ⟨rest,tail,old⟩ := ih (fun v member => supported v (List.mem_cons_of_mem _ member))
      (fun v member => reads v (List.mem_cons_of_mem _ member))
    refine ⟨u::rest,?_,List.forall_mem_cons.mpr ⟨same,old⟩⟩
    unfold updates
    rw [one,tail]
    rfl

theorem writeback_unchanged (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p))
    (coverage : CoversMixedHeap es) (supported : ∀ e ∈ es,D.Supported e.ty)
    (m : ByteView) (reads : ∀ e ∈ es,e.image.Reads m (p.address e.id)) :
    D.writeback s allocated p history es m=some (.ok (),s) := by
  obtain ⟨us,decoded,same⟩ := D.updates_unchanged allocated p history es coverage es supported m reads
  unfold writeback
  rw [decoded,Option.map_some,runInventoryUpdates_unchanged us s same]

/-- Physical encoding followed by preparation and real source writes is the
identity on the entire source state, with arbitrary residual bytes. -/
theorem writeback_encoded (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p))
    (coverage : CoversMixedHeap es) (distinct : (es.map MixedHeapEntry.id).Nodup)
    (supported : ∀ e ∈ es,D.Supported e.ty) (residual : ByteView) :
    D.writeback s allocated p history es (encodeMixedHeap p es residual)=some (.ok (),s) :=
  D.writeback_unchanged s allocated p history es coverage supported _ (encodeMixedHeap_reads p es distinct residual)

/-! ## The changed view and its replay -/

/-- The output view and retained provenance are constructed by the actual
source write sequence, not supplied as correctness fields. -/
theorem writeback_view (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p))
    (coverage : CoversMixedHeap es) (distinct : (es.map MixedHeapEntry.id).Nodup)
    (m : ByteView) (result : Except Source.Halt Unit × Source.EMState E Γ)
    (step : D.writeback s allocated p history es m=some result) :
    ∃ realized : InventoryRealization allocated,
      result=(.ok (),withSourceHeap s realized.heap) ∧ CoversMixedHeap realized.entries ∧
      (realized.entries.map MixedHeapEntry.id).Nodup ∧
      realized.heap.ty=s.2.heap.ty ∧ realized.heap.next=s.2.heap.next ∧
      realized.placement.address=p.address ∧ realized.placement.free=p.free ∧
      encodeMixedHeap realized.placement realized.entries m=m := by
  obtain ⟨us,decoded,same⟩ := Option.map_eq_some_iff.mp step
  subst result
  obtain ⟨ids,raw⟩ := D.updates_spec allocated p es es m us decoded
  exact realizedInventory_writeback_view s allocated p history es coverage distinct m us raw ids

omit D in
/-- A predicate on the live types follows preserved heap types. -/
theorem profile_of_types (Supported : Source.STy → Prop) (h h' : Source.Heap E.layout) (types : h'.ty=h.ty)
    (supported : ∀ a τ d,h.get a=some ⟨τ,d⟩ → Supported τ) :
    ∀ a τ d,h'.get a=some ⟨τ,d⟩ → Supported τ := by
  intro a τ d found
  have typed : h.ty a=some τ := types ▸ heap_ty_of_get h' a τ d found
  obtain ⟨⟨σ,old⟩,present,same⟩ := Option.map_eq_some_iff.mp (show (h.get a).map Sigma.fst=some τ from typed)
  cases same
  exact supported a _ old present

/-- Replaying the same supplied snapshot, in any order, preserves the WHOLE resulting
source state. This is not commutation of different raw writes. -/
theorem writeback_replay (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p))
    (coverage : CoversMixedHeap es) (distinct : (es.map MixedHeapEntry.id).Nodup)
    (supported : ∀ a τ d,s.2.heap.get a=some ⟨τ,d⟩ → D.Supported τ)
    (m : ByteView) (result : Except Source.Halt Unit × Source.EMState E Γ)
    (step : D.writeback s allocated p history es m=some result) :
    ∃ realized : InventoryRealization allocated,
      result=(.ok (),withSourceHeap s realized.heap) ∧ realized.heap.ty=s.2.heap.ty ∧
      CoversMixedHeap realized.entries ∧ (realized.entries.map MixedHeapEntry.id).Nodup ∧
      encodeMixedHeap realized.placement realized.entries m=m ∧
      (∀ H : Source.HeapTy,Source.MemOK E H s → Source.MemOK E H (withSourceHeap s realized.heap)) ∧
      (∀ fs : List (MixedHeapEntry realized.placement),realized.entries.Perm fs →
        D.writeback (withSourceHeap s realized.heap) allocated realized.placement realized.history fs m=
          some (.ok (),withSourceHeap s realized.heap)) := by
  obtain ⟨realized,run,covers,nodup,types,_,_,_,raw⟩ :=
    D.writeback_view s allocated p history es coverage distinct m result step
  have profile := profile_of_types D.Supported s.2.heap realized.heap types supported
  refine ⟨realized,run,types,covers,nodup,raw,?_,?_⟩
  · intro H ok
    have safe := D.writeback_MemOK H s allocated p history es m result step ok
    rw [run] at safe
    exact safe
  · intro fs perm
    refine D.writeback_unchanged (withSourceHeap s realized.heap) allocated realized.placement realized.history fs
      (fun a present => ?_) (fun e _ => profile e.id e.ty e.data e.found) m (fun e member => ?_)
    · obtain ⟨e,member,same⟩ := covers a present
      exact ⟨e,perm.mem_iff.mp member,same⟩
    · have actual := encodeMixedHeap_reads realized.placement realized.entries nodup m e (perm.mem_iff.mpr member)
      rw [raw] at actual
      exact actual

/-- Concrete closure over any complete actual supported inventory, not a
fixed root count or a list of assumed writeback laws. -/
theorem writeback_realization
    (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es)
    (m : ByteView) (result : Except Source.Halt Unit × Source.EMState E Γ)
    (step : D.writeback s allocated p history es m = some result) :
    ∃ realized : InventoryRealization allocated,
      result = (.ok (),withSourceHeap s realized.heap) ∧ CoversMixedHeap realized.entries ∧
      realized.heap.ty = s.2.heap.ty ∧ realized.heap.next = s.2.heap.next ∧
      realized.placement.address = p.address ∧ realized.placement.free = p.free ∧
      ∀ τ w, decodeExtendedMemoryMember realized.placement realized.entries τ w = decodeExtendedMemoryMember p es τ w := by
  obtain ⟨us,decoded,same⟩ := Option.map_eq_some_iff.mp step
  subst result
  let realized := realizeInventory allocated p history us s.2.heap p history rfl es
  have choices := realizeInventory_choices allocated p history us s.2.heap p history rfl es
  exact ⟨realized,realizeInventory_run allocated p history us s p history rfl es,
    realizeInventory_coverage allocated p history us s.2.heap p history rfl es coverage,
    realizeInventory_types allocated p history us s.2.heap p history rfl es,choices.2.2,choices.1,choices.2.1,
    realizeInventory_decoder allocated p history us s.2.heap p history rfl es⟩

theorem writeback_reads
    (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es)
    (distinct : (es.map MixedHeapEntry.id).Nodup) (m : ByteView)
    (result : Except Source.Halt Unit × Source.EMState E Γ)
    (step : D.writeback s allocated p history es m = some result) :
    ∃ realized : InventoryRealization allocated,
      result = (.ok (),withSourceHeap s realized.heap) ∧
      (∀ a τ (data : Source.Data E.layout τ) off w, realized.heap.get a = some ⟨τ,data⟩ →
        ObjectWord realized.placement.address data off w → mload m (realized.placement.address a+off) = w) ∧
      (∀ a τ (data : Source.Data E.layout τ) off b, realized.heap.get a = some ⟨τ,data⟩ →
        ObjectByte data off b → m (realized.placement.address a+off) = b) := by
  obtain ⟨realized,run,covers,nodup,_,_,_,_,same⟩ := D.writeback_view s allocated p history es coverage distinct m result step
  refine ⟨realized,run,?_,?_⟩
  · intro a τ data off w found read
    rw [←same]
    exact encodeMixedHeap_source_word realized.placement realized.entries nodup covers m a τ data found off w read
  · intro a τ data off b found read
    rw [←same]
    exact encodeMixedHeap_source_byte realized.placement realized.entries nodup covers m a τ data found off b read

theorem writeback_reserved
    (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es)
    (distinct : (es.map MixedHeapEntry.id).Nodup) (m : ByteView) (reserved : ReservedOK m p.free)
    (result : Except Source.Halt Unit × Source.EMState E Γ)
    (step : D.writeback s allocated p history es m = some result) :
    ∃ realized : InventoryRealization allocated, result = (.ok (),withSourceHeap s realized.heap) ∧
      ReservedOK (encodeMixedHeap realized.placement realized.entries m) realized.placement.free := by
  obtain ⟨realized,run,covers,nodup,_,_,_,_,same⟩ := D.writeback_view s allocated p history es coverage distinct m result step
  refine ⟨realized,run,?_⟩
  rw [same,realized.history.free,← history.free]
  exact reserved

/-! ## Sequential preparation

Every write refreshes the placement and candidates before the next object is decoded;
the result is exactly that of preparing all objects from one snapshot. -/

def sequential (allocated : Placement origin)
    (p : Placement h) (snapshotHistory : RetainedAllocation allocated p) :
    List (MixedHeapEntry p) → (current : Source.Heap E.layout) → (q : Placement current) →
      RetainedAllocation allocated q → current.ty = h.ty → List (MixedHeapEntry q) → ByteView → Option (InventoryRealization allocated) :=
  sequentialInventoryWith D.decode
    allocated p snapshotHistory

/-- Internal induction generalization; member agreement is derived from the
actual prior refresh and type/address transport at every recursive step. -/
theorem sequential_snapshot_aux
    (allocated : Placement origin) (p : Placement h) (snapshotHistory : RetainedAllocation allocated p)
    (original : List (MixedHeapEntry p)) (entries : List (MixedHeapEntry p))
    (current : Source.Heap E.layout) (q : Placement current) (history : RetainedAllocation allocated q)
    (types : current.ty = h.ty) (es : List (MixedHeapEntry q))
    (addresses : q.address = p.address)
    (members : ∀ τ w, decodeExtendedMemoryMember q es τ w = decodeExtendedMemoryMember p original τ w)
    (m : ByteView) :
    D.sequential allocated p snapshotHistory entries current q history types es m =
      (D.updates allocated p original entries m).map
        (fun us => realizeInventory allocated p snapshotHistory us current q history types es) := by
  induction entries generalizing current with
  | nil => rfl
  | cons e rest ih =>
    unfold sequential sequentialInventoryWith inventoryStep updates update
    dsimp only
    rw [addresses,D.decode_transport p q types addresses original es members]
    cases dec : D.decode p original e.ty m (p.address e.id) with
    | none => rfl
    | some o =>
      simp only [Option.map_some]
      dsimp only [InventoryObject.transport,Bind.bind,Pure.pure,Functor.map,Option.bind]
      by_cases capacity : o.shape.size ≤ (allocated.shape e.id).size
      · simp only [dif_pos capacity]
        let ht : current.ty e.id = some e.ty := types ▸ heap_ty_of_get h e.id _ _ e.found
        let next := current.write e.id o.data ht
        let nt : next.ty = h.ty := (funext (fun a => Source.Heap.write_ty current e.id a o.data ht)).trans types
        let nq := retainedWritePlacement allocated q history e.id o.data ht o.shape o.shaped capacity
        let nr := retainWritten allocated q history e.id o.data ht o.shape o.shaped capacity
        let ni := o.image.transport nq nt (history.addresses.trans snapshotHistory.addresses.symm)
        let nes := refreshMixedEntries q e.id o.data ht nq rfl ni es
        have stable : ∀ τ w, decodeExtendedMemoryMember nq nes τ w = decodeExtendedMemoryMember p original τ w :=
          fun τ w => (decodeExtended_refresh q e.id o.data ht nq rfl ni es τ w).trans (members τ w)
        have tail := ih next nq nr nt nes (history.addresses.trans snapshotHistory.addresses.symm) stable
        cases tailDec : D.updates allocated p original rest m with
        | none => simpa only [tailDec,InventoryObject.transport,MemoryImage.transport_trans,Option.bind_some,Option.bind_none,Option.map_none,Option.map_map,realizeInventory,nes,ni,nq,nr,nt,next,ht] using tail
        | some us => simpa only [tailDec,InventoryObject.transport,MemoryImage.transport_trans,Option.bind_some,Option.map_some,Option.map_map,realizeInventory,nes,ni,nq,nr,nt,next,ht] using tail
      · simp only [dif_neg capacity,Option.map_none]

/-- Concrete finite closure: no decoder agreement or inverse is assumed at the
entry point. Exact equality includes all None cases and same-root repetitions. -/
theorem sequential_snapshot
    (allocated : Placement origin) (p : Placement h) (history : RetainedAllocation allocated p)
    (es : List (MixedHeapEntry p)) (m : ByteView) :
    D.sequential allocated p history es h p history rfl es m =
      (D.updates allocated p es es m).map (fun us => realizeInventory allocated p history us h p history rfl es) :=
  D.sequential_snapshot_aux allocated p history es es h p history rfl es rfl (fun _ _ => rfl) m

/-- Complete source result agreement. None remains absence of a supported
preparation result, never a source/Yul failure or no-op. -/
theorem writeback_sequential
    (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (es : List (MixedHeapEntry p)) (m : ByteView) :
    D.writeback s allocated p history es m =
      (D.sequential allocated p history es s.2.heap p history rfl es m).map
        (fun realized => ((.ok () : Except Source.Halt Unit),withSourceHeap s realized.heap)) := by
  unfold writeback
  rw [D.sequential_snapshot,Option.map_map]
  apply congrArg (fun f => (D.updates allocated p es es m).map f)
  funext us
  exact realizeInventory_run allocated p history us s p history rfl es

/-! ## Owner preparation -/

theorem owner_prepares (H : Source.HeapTy) (s : Source.EMState E Γ) (p : Placement s.2.heap) (ok : Source.MemOK E H s)
    (supported : ∀ a τ d,s.2.heap.get a=some ⟨τ,d⟩ → D.Supported τ) :
    prepareHeapInventory p=.ok (generatedHeapEntries p) := by
  have represented : HeapImageRepresentable p := by
    intro a τ d found
    obtain ⟨image,_⟩ := Option.isSome_iff_exists.mp (D.image_prepared p a τ d found (supported a τ d found)
      (ok.2.2 a ⟨τ,d⟩ found) (ok.1.1.heap a ⟨τ,d⟩ found))
    exact ⟨image⟩
  unfold prepareHeapInventory
  rw [representable_no_unsupported p represented]

/-- No supplied complete inventory: successful owner preparation computes it. -/
theorem generated_roundtrip (H : Source.HeapTy) (s : Source.EMState E Γ) (allocated : Placement origin)
    (p : Placement s.2.heap) (history : RetainedAllocation allocated p) (ok : Source.MemOK E H s)
    (supported : ∀ a τ d,s.2.heap.get a=some ⟨τ,d⟩ → D.Supported τ) (residual : ByteView) :
    prepareHeapInventory p=.ok (generatedHeapEntries p) ∧
    D.writeback s allocated p history (generatedHeapEntries p)
      (encodeMixedHeap p (generatedHeapEntries p) residual)=some (.ok (),s) := by
  have prepared := D.owner_prepares H s p ok supported
  obtain ⟨_,coverage,distinct⟩ := prepareHeapInventory_ok p _ prepared
  exact ⟨prepared,D.writeback_encoded s allocated p history _ coverage distinct
    (fun e _ => supported e.id e.ty e.data e.found) residual⟩

/-- Owner preparation supplies the complete inventory for a changed snapshot;
only actual successful canonical preparation is a writeback premise. -/
theorem generated_writeback_view (H : Source.HeapTy) (s : Source.EMState E Γ) (allocated : Placement origin)
    (p : Placement s.2.heap) (history : RetainedAllocation allocated p) (ok : Source.MemOK E H s)
    (supported : ∀ a τ d,s.2.heap.get a=some ⟨τ,d⟩ → D.Supported τ)
    (m : ByteView) (result : Except Source.Halt Unit × Source.EMState E Γ)
    (step : D.writeback s allocated p history (generatedHeapEntries p) m=some result) :
    ∃ realized : InventoryRealization allocated,
      result=(.ok (),withSourceHeap s realized.heap) ∧ CoversMixedHeap realized.entries ∧
      (realized.entries.map MixedHeapEntry.id).Nodup ∧
      realized.heap.ty=s.2.heap.ty ∧ realized.heap.next=s.2.heap.next ∧
      realized.placement.address=p.address ∧ realized.placement.free=p.free ∧
      encodeMixedHeap realized.placement realized.entries m=m := by
  obtain ⟨_,coverage,distinct⟩ := prepareHeapInventory_ok p _ (D.owner_prepares H s p ok supported)
  exact D.writeback_view s allocated p history _ coverage distinct m result step

/-! ## Decoding after a refresh -/

/-- Complete refresh agreement after the actual finite write sequence. No
caller-supplied member-decoder agreement is needed here. -/
theorem realized_decode (allocated : Placement origin) (p : Placement h) (history : RetainedAllocation allocated p)
    (us : List (OwnedInventoryUpdate allocated p)) (es : List (MixedHeapEntry p))
    (τ : Source.STy) (m : ByteView) (base : Nat) :
    let r := realizeInventory allocated p history us h p history rfl es
    D.decode r.placement r.entries τ m base=(D.decode p es τ m base).map
      (InventoryObject.transport r.placement
        (realizeInventory_types allocated p history us h p history rfl es)
        (realizeInventory_choices allocated p history us h p history rfl es).1) :=
  D.decode_transport p _ _ _ es _ (realizeInventory_decoder allocated p history us h p history rfl es) τ m base

/-- Any actual finite prefix has both its exact complete source result and
fresh decoder transport. `take` selects a prefix; it imposes no execution cap. -/
theorem prefix_transport (s : Source.EMState E Γ) (allocated : Placement origin) (p : Placement s.2.heap)
    (history : RetainedAllocation allocated p) (us : List (OwnedInventoryUpdate allocated p))
    (es : List (MixedHeapEntry p)) (count : Nat) :
    let selected := us.take count
    let r := realizeInventory allocated p history selected s.2.heap p history rfl es
    (runInventoryUpdates selected).run s=(.ok (),withSourceHeap s r.heap) ∧
    (∀ τ m base,D.decode r.placement r.entries τ m base=(D.decode p es τ m base).map
      (InventoryObject.transport r.placement
        (realizeInventory_types allocated p history selected s.2.heap p history rfl es)
        (realizeInventory_choices allocated p history selected s.2.heap p history rfl es).1)) :=
  ⟨realizeInventory_run allocated p history (us.take count) s p history rfl es,
    fun τ m base => D.realized_decode allocated p history (us.take count) es τ m base⟩

end InventoryCodec
end Solidity.Yul.Views
