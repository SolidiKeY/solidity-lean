import Solidity.Backend.Passes.Bytes.FullMachine.NumericMemory
import Solidity.Backend.Passes.Bytes.FullMachine.Observation
import Solidity.Backend.Passes.Bytes.FullMachine.SourceIntrinsic

/-!
# Byte memory realizes the source-intrinsic heap

Part of `Solidity.Goals.compilerTotal` (bxa-fm-heap-representation, H1606/H1611).
`Realizes` and `HeapImage` are UNFROZEN DRAFTS (H117), awaiting review by the
consumer bxa-bytes-endpoint-goal-rest. They compose the existing intrinsic
relations (`Evm.Memory.Objects.HeapRepr`, `PointerRepr`, `FreeMemory`) with the
existing relocated full-word byte images; no evaluator, statement or accepted
domain changes.

Coverage boundary, exactly:
* Objects: dynamic and fixed arrays (length cell, every element) and structs
  (every primitive and reference member) of `Objects.HeapRepr`, pointer locals
  and the free-memory cursor cell. The source `RefTy` has no `bytes`/`string`
  object and a memory mapping reserves one cell with no content, so neither has
  words to lay out. The legacy relations (`Memory.StateRepr`, `RefArrayStateRepr`,
  `FixedStateRepr`) transfer cell by cell through `Realizes`, unbundled.
* Coordinates are Nat-indexed (`160 + 32 * cell`); that they fit a 256-bit
  operand is the sibling physical-fit obligation and is not claimed here.
* Symbolic `Word.slot` cells have no byte encoding and are unconstrained.
* Accepted programs: `Bytes.Accepted` is the scalar stage. Its bytes never write
  memory, so every image is preserved unchanged; no accepted byte run allocates.
  Byte execution of compiled heap code is covered only for the static-address
  `WordWrite`/`WordRead` components, not for a whole memory-using producer.
* Logs: the source `State` has no event list (`emit` evaluates its arguments and
  drops the log) and the byte `State` has no log component; `LOG0..LOG4` are
  coverage refusals. Order and rollback of logs are therefore NOT modelled; only
  the refusal and the empty accepted result are proved.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.HeapRepresentation

open Evm (Machine Word W wmod cellOf ReprV)
open Evm.Memory (writeMachine PointerRepr FreeMemory fieldOffset)
open Evm.Memory.Objects (HeapRepr Ownership ValueRepr header cells)
open Semantics (structDef lookupBy)

/-- The complete relocated byte image of the full word of one intrinsic cell. -/
def CellImage (memory : Environment.Memory) (cell : Nat) (w : Fin W) : Prop :=
  Environment.readMemory memory (160 + 32 * cell) 32 = Semantics.wordBytes w.val

/-- UNFROZEN DRAFT. Every live numeric cell of the intrinsic word memory has its
exact byte image. Symbolic cells and cells outside `live` are unconstrained. -/
def Realizes (live : Nat → Prop) (m : Machine) (memory : Environment.Memory) : Prop :=
  ∀ cell, live cell → ∀ w : Fin W, m.mem cell = .val w → CellImage memory cell w

/-- Total numeric reading of an intrinsic memory; symbolic cells read as zero. -/
def numeric (m : Machine) (cell : Nat) : Fin W :=
  match m.mem cell with
  | .val w => w
  | .slot _ => ⟨0, Evm.W_pos⟩

/-- The relation is inhabited for every machine and source state by the existing
metadata entry over the constructed image: it is not a vacuous premise. -/
theorem entry_realizes {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (m : Machine) (live : Nat → Prop) :
    Realizes live m (EntryRelocation.memory source (NumericMemory.bytes (numeric m))) := by
  intro cell _ w actual
  have read : numeric m cell = w := by simp only [numeric, actual]
  rw [CellImage, NumericMemory.entry_read, read]

theorem Realizes.mem_eq {live : Nat → Prop} {m other : Machine}
    {memory : Environment.Memory} (h : Realizes live m memory)
    (same : other.mem = m.mem) : Realizes live other memory := by
  intro cell member w actual
  exact h cell member w (same ▸ actual)

/-- A full-word write at another cell preserves the image, with no layout premise. -/
theorem CellImage.write_other {memory : Environment.Memory} {cell target : Nat}
    {w : Fin W} (image : CellImage memory cell w) (value : Nat)
    (different : cell ≠ target) :
    CellImage (Environment.writeBytes memory (160 + 32 * target)
      (Semantics.wordBytes value)) cell w := by
  rw [CellImage, MemoryOps.Physical.readMemory_write_frame _ _ _ _ _
    (by rw [Environment.wordBytes_length]; omega)]
  exact image

theorem CellImage.written (memory : Environment.Memory) (target : Nat) (w : Fin W) :
    CellImage (Environment.writeBytes memory (160 + 32 * target)
      (Semantics.wordBytes w.val)) target w := by
  simpa only [CellImage, Environment.wordBytes_length] using
    Environment.read_written (Semantics.wordBytes w.val) (160 + 32 * target) memory

/-- The intrinsic numeric write and the physical byte write stay related: the
written cell gets its exact word and every other live cell keeps its image. -/
theorem Realizes.write {live : Nat → Prop} {m : Machine} {memory : Environment.Memory}
    (h : Realizes live m memory) (target : Nat) (w : Fin W) :
    Realizes live (writeMachine m target (.val w))
      (Environment.writeBytes memory (160 + 32 * target) (Semantics.wordBytes w.val)) := by
  intro cell member v actual
  by_cases same : cell = target
  · subst same
    have equal : w = v := by
      simpa only [writeMachine, Evm.upd_same, Word.val.injEq] using actual
    subst equal
    exact CellImage.written memory cell w
  · refine (h cell member v ?_).write_other w.val same
    simpa only [writeMachine, Evm.upd_other _ _ same] using actual

/-- Actual fetched byte execution of a store through a realized coordinate reaches
a memory realizing the updated intrinsic machine; storage and frame are kept. -/
theorem store_realizes {live : Nat → Prop} {m : Machine} (s : State)
    (h : Realizes live m s.data.memory) (before after : List UInt8)
    (address : Scalar.Word) (target : Nat) (w : Fin W) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * target) (capacity : tail.length + 2 ≤ 1024) :
    ∃ t : State, checkedAdvance 2 (before ++ (encode (WordWrite.code address) ++ after))
        (s.withControl ⟨before.length, BitVec.ofFin w :: tail⟩) = some (t, none) ∧
      t.data.stack = tail ∧ t.storage = s.storage ∧ t.frame = s.frame ∧
      Realizes live (writeMachine m target (.val w)) t.data.memory := by
  refine ⟨_, WordWrite.placed before after s address (BitVec.ofFin w) tail capacity,
    rfl, rfl, rfl, ?_⟩
  change Realizes live _ (Environment.writeBytes s.data.memory address.toNat
    (Semantics.wordBytes (BitVec.ofFin w).toNat))
  rw [coordinate]
  exact h.write target w

/-- Actual fetched byte execution reads back the exact word of a realized cell. -/
theorem load_realized {live : Nat → Prop} {m : Machine} (s : State)
    (h : Realizes live m s.data.memory) (before after : List UInt8)
    (address : Scalar.Word) (target : Nat) (w : Fin W) (tail : Scalar.Stack)
    (member : live target) (actual : m.mem target = .val w)
    (coordinate : address.toNat = 160 + 32 * target) (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 2 (before ++ (encode (WordRead.code address) ++ after))
        (s.withControl ⟨before.length, tail⟩) =
      some (s.withControl ⟨before.length + 34, BitVec.ofFin w :: tail⟩, none) :=
  WordRead.placed before after s address (BitVec.ofFin w) tail
    (by rw [coordinate]; exact h target member w actual) capacity

/-! ## Source pointers and the free-memory pointer -/

/-- Each memory local's cell holds the bytes of its source reference's base. -/
theorem pointer_image {C : Contract} {Γ : Ctx} {σ : Solidity.State C Γ}
    {base : Nat → Fin W} {b : Nat} {m : Machine} {live : Nat → Prop}
    {memory : Environment.Memory} (pointers : PointerRepr σ base b m)
    (h : Realizes live m memory) {R : RefTy} (i : Idx Γ (.mem R))
    (member : live (cellOf b i)) :
    ∃ r, TEnv.get i σ.env = some r ∧ CellImage memory (cellOf b i) (base r.id) := by
  obtain ⟨r, bound, cell⟩ := pointers i
  exact ⟨r, bound, h _ member _ cell⟩

/-- Cell zero holds the bytes of the allocation cursor, and every live cell at
or above the cursor is physically zero. -/
theorem free_pointer_image {frame : Nat} {cursor : Fin W} {m : Machine}
    {live : Nat → Prop} {memory : Environment.Memory} (free : FreeMemory frame cursor m)
    (h : Realizes live m memory) :
    (live 0 → CellImage memory 0 cursor) ∧
      ∀ cell, live cell → cursor.val ≤ cell → CellImage memory cell ⟨0, Evm.W_pos⟩ :=
  ⟨fun member => h 0 member cursor free.cell,
    fun cell member above => h cell member _ (free.zero cell above)⟩

/-! ## Objects at their pointers -/

theorem value_numeric {H : HTy} {base : Nat → Fin W} {E : Ty} {v : MVal H E}
    {word : Word} (h : ValueRepr base E v word) : ∃ w, word = .val w := by
  cases E with
  | prim p =>
    cases p with
    | uint => obtain ⟨a, equal, _⟩ := h; exact ⟨a, equal⟩
    | bool => exact ⟨_, h⟩
    | int => obtain ⟨a, equal, _⟩ := h; exact ⟨a, equal⟩
  | ref R => exact ⟨_, h⟩

/-- UNFROZEN DRAFT. The source heap laid out in physical bytes, with no intrinsic
machine: each object's words are at its base, in the existing value encoding. -/
structure HeapImage {H : HTy} (hp : Heap H) (base : Nat → Fin W)
    (memory : Environment.Memory) : Prop where
  length : ∀ {A : RefTy} {E : Ty} (a : ArrTy A E) (r : HRef H A), header a = 1 →
    CellImage memory (base r.id).val (wmod (hp.len r a))
  elements : ∀ {A : RefTy} {E : Ty} (a : ArrTy A E) (r : HRef H A) (i : Nat) (v : MVal H E),
    (MObj.elems a (hp.get r))[i]? = some v →
    ∃ w, ValueRepr base E v (.val w) ∧ CellImage memory ((base r.id).val + header a + i) w
  fields : ∀ {s f : Name} {p : PrimTy} (r : HRef H (.struct s))
    (hf : lookupBy f (structDef s) = some (.prim p)),
    ∃ w, ReprV p (hp.field r hf) (.val w) ∧
      CellImage memory ((base r.id).val + fieldOffset (structDef s) f) w
  references : ∀ {s f : Name} {R : RefTy} (r : HRef H (.struct s))
    (hf : lookupBy f (structDef s) = some (.ref R)),
    CellImage memory ((base r.id).val + fieldOffset (structDef s) f) (base (hp.field r hf).id)

/-- The existing intrinsic object relation composed with realized bytes. -/
theorem HeapImage.of_repr {H : HTy} {hp : Heap H} {base : Nat → Fin W} {frame : Nat}
    {m : Machine} {live : Nat → Prop} {memory : Environment.Memory}
    (heap : HeapRepr hp base frame m) (h : Realizes live m memory)
    (covers : ∀ {R : RefTy} (r : HRef H R) (j : Nat), j < cells hp r →
      live ((base r.id).val + j)) : HeapImage hp base memory := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A E a r dynamic
    exact h _ (covers r 0 (Evm.Memory.Objects.cells_pos hp r)) _
      ((heap.arrays a r).length dynamic)
  · intro A E a r i v found
    have represented := (heap.arrays a r).elements i v found
    obtain ⟨w, equal⟩ := value_numeric represented
    have inside : i < hp.len r a := Evm.lt_of_getElem? found
    have bound := Evm.Memory.Objects.header_len_le_cells hp a r
    have member := covers r (header a + i) (by omega)
    rw [← Nat.add_assoc] at member
    exact ⟨w, equal ▸ represented, h _ member w equal⟩
  · intro s f p r hf
    have represented := (heap.structs r).fields hf
    obtain ⟨w, equal⟩ := value_numeric (E := .prim p) (base := base) represented
    have offset := Evm.Memory.fieldOffset_bound hf
    have member := covers r (fieldOffset (structDef s) f) (by simp only [cells]; omega)
    exact ⟨w, equal ▸ represented, h _ member w equal⟩
  · intro s f R r hf
    have offset := Evm.Memory.fieldOffset_bound hf
    exact h _ (covers r (fieldOffset (structDef s) f) (by simp only [cells]; omega)) _
      (heap.refs r hf)

/-- A word written anywhere inside object `r` leaves every word of every other
live object `q` physically intact: ownership separation at the byte level. -/
theorem object_frame {H : HTy} {hp : Heap H} {base : Nat → Fin W} {frame : Nat}
    (owner : Ownership hp base frame) {R Q : RefTy} (r : HRef H R) (q : HRef H Q)
    (distinct : r.id ≠ q.id) (i j : Nat) (inside : i < cells hp r)
    (other : j < cells hp q) (value : Nat) {memory : Environment.Memory} {w : Fin W}
    (image : CellImage memory ((base q.id).val + j) w) :
    CellImage (Environment.writeBytes memory (160 + 32 * ((base r.id).val + i))
      (Semantics.wordBytes value)) ((base q.id).val + j) w :=
  image.write_other value (by have := owner.separated r q distinct; omega)

/-- A heap write is above the frame limit, so it preserves every local cell,
including all pointer locals and the cursor cell. -/
theorem local_frame {H : HTy} {hp : Heap H} {base : Nat → Fin W} {frame : Nat}
    (owner : Ownership hp base frame) {R : RefTy} (r : HRef H R) (i cell value : Nat)
    (below : cell < frame) {memory : Environment.Memory} {w : Fin W}
    (image : CellImage memory cell w) :
    CellImage (Environment.writeBytes memory (160 + 32 * ((base r.id).val + i))
      (Semantics.wordBytes value)) cell w :=
  image.write_other value (by have := owner.above r; omega)

/-- Headline: the entered byte memory realizes a complete object-layout state:
every object at its pointer and every memory local at its source reference. -/
theorem state_realized {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ} {L b frame : Nat}
    {σ : Solidity.State C Γ} {base : Nat → Fin W} {m : Machine}
    (repr : Evm.Memory.Objects.StateRepr L b frame F σ base m) :
    let memory := EntryRelocation.memory σ (NumericMemory.bytes (numeric m))
    HeapImage σ.heap base memory ∧
      ∀ {R : RefTy} (i : Idx Γ (.mem R)),
        ∃ r, TEnv.get i σ.env = some r ∧ CellImage memory (cellOf b i) (base r.id) := by
  intro memory
  have realized : Realizes (fun _ => True) m memory := entry_realizes σ m _
  exact ⟨.of_repr repr.heap realized fun _ _ _ => trivial,
    fun i => pointer_image repr.pointers realized i trivial⟩

/-! ## Accepted programs and logs -/

/-- Every byte observation of an accepted program, from any full state, is the
empty successful return in a state whose memory, storage and frame are the
initial ones: never a revert, fault, divergence or refusal. -/
theorem accepted_observation {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s : State) (input : Scalar.Stack)
    (height : input.length = n) (observation : ByteObservation)
    (observed : ObservesBytes accepted.bytes (s.withControl ⟨0, input⟩) observation) :
    ∃ output, observation =
      .finite (s.withControl ⟨accepted.finish, output⟩) (.completed (.success [])) := by
  let m : Machine := { Machine.init with stack := Selection.irStack input }
  obtain ⟨output, run⟩ := accepted.never_faults input height m rfl
  exact ⟨output, observesBytes_unique _ _ _ _ observed
    ((accepted_observes_iff accepted s input output height m rfl).mp run)⟩

/-- The heap image, pointers and cursor are untouched by any accepted run. -/
theorem accepted_preserves {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s final : State) (input : Scalar.Stack)
    (height : input.length = n) (exit : Exit)
    (observed : ObservesBytes accepted.bytes (s.withControl ⟨0, input⟩)
      (.finite final exit)) :
    final.data.memory = s.data.memory ∧ final.storage = s.storage ∧
      final.frame = s.frame ∧ exit = .completed (.success []) := by
  obtain ⟨output, equal⟩ := accepted_observation accepted s input height _ observed
  cases equal
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The same boundary against the paired source/intrinsic observation: the
intrinsic machine of an accepted program also keeps its entire word memory. -/
theorem accepted_intrinsic {C : Contract} {Γ Δ : Ctx} (P : Solidity.Prog C Γ Δ)
    (σ : Solidity.State C Γ) {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (input : Scalar.Stack) (height : input.length = n)
    (m : Machine) (stack : m.stack = Selection.irStack input) :
    ∃ output, (observe P σ ir m).intrinsic =
      .ok { m with stack := Selection.irStack output } 0 :=
  accepted.never_faults input height m stack

/-- No log is ever emitted: every `LOGn` is a coverage refusal in any state. -/
theorem log_refused (code : List UInt8) (k : Fin 5) (s : State) :
    checkedEffect code (.op (.LOG k)) s = none :=
  (checkedEffect_refuses_iff code _ s).mpr rfl

#print axioms entry_realizes
#print axioms Realizes.write
#print axioms store_realizes
#print axioms load_realized
#print axioms pointer_image
#print axioms free_pointer_image
#print axioms HeapImage.of_repr
#print axioms object_frame
#print axioms local_frame
#print axioms state_realized
#print axioms accepted_observation
#print axioms accepted_preserves
#print axioms accepted_intrinsic
#print axioms log_refused

end Solidity.Backend.Passes.Bytes.FullMachine.V2.HeapRepresentation
