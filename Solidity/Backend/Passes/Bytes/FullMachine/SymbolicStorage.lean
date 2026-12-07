import Solidity.Backend.Passes.Bytes.FullMachine.Checked
import Solidity.Backend.Passes.Bytes.FullMachine.SourceIntrinsic
import Solidity.Backend.CompilerTotal
import Solidity.Hash.CompilerCorrect.Prefix

/-!
# Symbolic storage realized by the byte machine's word store (unfrozen draft)

Part of the full-machine prerequisite of `Solidity.Goals.compilerTotal`. The
byte machine's `WordStore`/`storageStep` against the intrinsic `Evm.WordStore`:
`Tracks` is exact agreement with the word-addressed `HashContract.Numeric`
store, with no premise; `Realizes` reads symbolic slots at their keccak-layout
address `HashContract.address`, separated only by `CollisionFree`.

`atom_tracks` keeps `Tracks` along every numeric atom, the only store change
being the byte machine's own SSTORE. `compiled_covered` transports the proved
`CompilerBridge` to every byte store tracking the numeric store, for every
successful compilation; `accepted_covered` is the `compilerTotal` domain.

Coverage boundary. Covered: the storage component and the numeric prefix
machine. Not covered: a fetched byte trace (`checkedAdvance` of produced bytes
reaching these steps with these keys is the composing step's obligation);
sub-word packed members (the intrinsic model has whole-word members only, at
offsets, `member_key`); machine-level rollback (the checked machine retains
reached state; `idealCommitted`/`numericCommitted` only state a draft policy,
whose failure cases hold by definition). Typed reads assume a `ValueRep` view;
`keccak_key` assumes the fixed hash is the actual Keccak-256. `Realizes`,
`Tracks`, `CollisionFree` and `Covered` are unfrozen pending consumer review.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicStorage

open Solidity.Evm (W Slot Machine wmod)
open Solidity.Goals.HashContract
open Solidity.Hash.CompilerCorrect

/-- A numeric word as a byte-store cell. -/
def cell (v : Fin W) : Semantics.Word := lenU v.val v.isLt

/-- A numeric word as a byte-machine stack word. -/
def key (v : Fin W) : Scalar.Word := BitVec.ofNat 256 v.val

theorem key_toNat (v : Fin W) : (key v).toNat = v.val := by
  simp only [key, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt v.isLt

theorem encode_cell (v : Fin W) : Scalar.encodeValue .uint (cell v) = key v := by
  apply BitVec.eq_of_toNat_eq
  simp only [Scalar.encode_uint_toNat, cell, lenU, Int.toNat_natCast, key_toNat]

theorem environmentWord_key (v : Fin W) : environmentWord (key v) = cell v := by
  apply Scalar.encode_uint_injective
  rw [encode_environmentWord, encode_cell]

/-! ## Byte store against the numeric store: exact, no premise -/

/-- Every word-addressed numeric cell is the byte store's cell at that key. -/
def Tracks (store : Fin W → Fin W) (bytes : WordStore) : Prop :=
  ∀ a : Fin W, bytes a.val = cell (store a)

/-- A numeric SLOAD is the byte machine's SLOAD on the same stack and store. -/
theorem sload_tracks (F : Roadmap.Fixed) (v : Numeric) (a : Fin W) (tail : List (Fin W))
    (shape : v.stack = a :: tail) (bytes : WordStore) (tracks : Tracks v.store bytes) :
    numericAtom F .sload v = .ok { v with stack := v.store a :: tail } 0 ∧
      storageStep (.op .SLOAD) (v.stack.map key) bytes =
        some ((v.store a :: tail).map key, bytes) := by
  simp only [numericAtom, shape, storageStep, List.map_cons, key_toNat, tracks a,
    encode_cell, and_self]

/-- A numeric SSTORE is the byte machine's SSTORE, and tracking is preserved. -/
theorem sstore_tracks (F : Roadmap.Fixed) (v : Numeric) (a x : Fin W) (tail : List (Fin W))
    (shape : v.stack = a :: x :: tail) (bytes : WordStore) (tracks : Tracks v.store bytes) :
    numericAtom F .sstore v = .ok { v with
      stack := tail, store := fun b => if b = a then x else v.store b } 0 ∧
    storageStep (.op .SSTORE) (v.stack.map key) bytes =
      some (tail.map key, Storage.Representation.writeWord bytes a.val (cell x)) ∧
    Tracks (fun b => if b = a then x else v.store b)
      (Storage.Representation.writeWord bytes a.val (cell x)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [numericAtom, shape]
  · simp only [shape, storageStep, List.map_cons, key_toNat, environmentWord_key]
  · intro b
    by_cases same : b = a
    · simp only [Storage.Representation.writeWord, same, ↓reduceIte]
    · have apart : ¬ b.val = a.val := fun h => same (Fin.ext h)
      simp only [Storage.Representation.writeWord, if_neg apart, if_neg same, tracks b]

/-- Operand underflow is the same refusal on both sides, for both instructions. -/
theorem underflow_iff (F : Roadmap.Fixed) (v : Numeric) (bytes : WordStore) :
    (storageStep (.op .SLOAD) (v.stack.map key) bytes = none ↔
      numericAtom F .sload v = .fault) ∧
    (storageStep (.op .SSTORE) (v.stack.map key) bytes = none ↔
      numericAtom F .sstore v = .fault) := by
  rcases shape : v.stack with _ | ⟨a, _ | ⟨x, tail⟩⟩ <;>
    simp only [numericAtom, shape, storageStep, List.map_cons, List.map_nil, reduceCtorEq, and_self]

/-- Every numeric atom keeps the byte store tracking: all but SSTORE leave the
store alone, and SSTORE is the byte machine's own step on the same stack. -/
theorem atom_tracks (F : Roadmap.Fixed) (i : Evm.Instr) (v final : Numeric) (skip : Nat)
    (run : numericAtom F i v = .ok final skip) (bytes : WordStore)
    (tracks : Tracks v.store bytes) :
    Tracks final.store bytes ∨ ∃ next, storageStep (.op .SSTORE) (v.stack.map key) bytes =
      some (final.stack.map key, next) ∧ Tracks final.store next := by
  cases i with
  | sstore =>
    rcases shape : v.stack with _ | ⟨a, _ | ⟨x, tail⟩⟩
    · simp only [numericAtom, shape, reduceCtorEq] at run
    · simp only [numericAtom, shape, reduceCtorEq] at run
    · obtain ⟨atom, step, kept⟩ := sstore_tracks F v a x tail shape bytes tracks
      rw [run] at atom
      rw [shape] at step
      cases atom
      exact Or.inr ⟨_, step, kept⟩
  | _ =>
    refine Or.inl ?_
    unfold numericAtom at run
    dsimp only at run
    first
    | (cases run; done)
    | (cases run; exact tracks)
    | (split at run <;> first | (cases run; exact tracks) | cases run)
    | (generalize idealResult _ = r at run
       cases r <;> first | (cases run; exact tracks) | cases run)

/-- Operand underflow of a storage instruction is a checked fault with the
pre-instruction state unchanged. This is not transaction rollback. -/
theorem checked_refusal (code : List UInt8) (i : Instr) (s : State)
    (kind : component i = .storage) (cap : s.data.stack.length ≤ 1024)
    (refused : storageStep i s.data.stack s.storage = none) :
    checkedEffect code i s = some (s, some .fault) := by
  apply checkedEffect_fault code i s
  · simp only [supported, kind]
    cases i with
    | push width value => cases kind
    | op opcode => cases opcode <;> first | rfl | cases kind
  · intro stop
    rw [stop] at kind
    cases kind
  · exact cap
  · simp only [effect, kind, storageEffect, refused, Option.map_none]

/-! ## Byte store against symbolic slots: the keccak layout -/

/-- Every listed symbolic slot is the byte store's cell at its layout address. -/
def Realizes (F : Roadmap.Fixed) (slots : List Slot) (ideal : Evm.WordStore)
    (bytes : WordStore) : Prop :=
  ∀ s ∈ slots, bytes (address F s).val = cell (ideal.cells s)

theorem tracks_realizes {F : Roadmap.Fixed} {slots : List Slot} {m : Machine} {v : Numeric}
    (represented : Represents F slots m v) {bytes : WordStore}
    (tracks : Tracks v.store bytes) : Realizes F slots m.store bytes :=
  fun s member => (tracks _).trans (congrArg cell (represented.2.2.1 s member))

/-- The existing premise generalised to an arbitrary footprint: `Ready`'s
layout bounds and `HashPremise` on the footprint's recursive preimages. It
asks nothing beyond `Ready` and `Premise`; the run instance is `of_run`. -/
structure CollisionFree (F : Roadmap.Fixed) (queries : List Roadmap.Bytes)
    (slots : List Slot) : Prop where
  region : F.regionLen ≤ W
  roots : F.rootSlots ≤ W
  bounded : ∀ s ∈ slots, (Storage.ofSlot s).Bounded F.regionLen F.rootSlots
  premise : Roadmap.HashPremise F (queries ++ preimages F slots) (preimages F slots)

theorem CollisionFree.of_run {E : Producer} {F : Roadmap.Fixed} {n : Nat}
    {c : List Evm.Instr} {m : Machine} {v : Numeric} {observed : List Slot}
    (ready : Ready E F n c m v observed) (premise : Solidity.Goals.HashContract.Premise E F n c m v observed) :
    CollisionFree F (queries E F n c v) (locations E n c m observed) :=
  ⟨ready.1, ready.2.1, ready.2.2.1, premise⟩

/-- Distinct listed slots have distinct byte keys. -/
theorem CollisionFree.key_inj {F : Roadmap.Fixed} {queries : List Roadmap.Bytes}
    {slots : List Slot} (collisionFree : CollisionFree F queries slots) {s t : Slot}
    (hs : s ∈ slots) (ht : t ∈ slots) (same : key (address F s) = key (address F t)) :
    s = t := by
  apply address_injective_on F slots collisionFree.region collisionFree.roots
    collisionFree.bounded collisionFree.premise.2 hs ht
  apply Fin.ext
  rw [← key_toNat, ← key_toNat, same]

/-- Reading a listed slot returns its symbolic value and keeps the store. -/
theorem read_realized {F : Roadmap.Fixed} {slots : List Slot} {ideal : Evm.WordStore}
    {bytes : WordStore} (realized : Realizes F slots ideal bytes) {s : Slot}
    (member : s ∈ slots) (tail : Scalar.Stack) :
    storageStep (.op .SLOAD) (key (address F s) :: tail) bytes =
      some (key (ideal.cells s) :: tail, bytes) := by
  simp only [storageStep, key_toNat, realized s member, encode_cell]

/-- Writing a listed slot realizes the symbolic write on the whole footprint. -/
theorem write_realized {F : Roadmap.Fixed} {queries : List Roadmap.Bytes}
    {slots : List Slot} (collisionFree : CollisionFree F queries slots)
    {ideal : Evm.WordStore} {bytes : WordStore} (realized : Realizes F slots ideal bytes)
    {s : Slot} (member : s ∈ slots) (x : Fin W) (tail : Scalar.Stack) :
    ∃ next, storageStep (.op .SSTORE) (key (address F s) :: key x :: tail) bytes =
        some (tail, next) ∧ Realizes F slots (ideal.write s x.val) next := by
  refine ⟨Storage.Representation.writeWord bytes (address F s).val (cell x),
    by simp only [storageStep, key_toNat, environmentWord_key], ?_⟩
  intro t ht
  by_cases same : t = s
  · subst t
    simp only [Storage.Representation.writeWord, ↓reduceIte, Evm.WordStore.write_cells_same]
  · have apart : (address F t).val ≠ (address F s).val := fun eq =>
      same (collisionFree.key_inj ht member (congrArg (BitVec.ofNat 256) eq))
    simp only [Storage.Representation.writeWord, apart, ↓reduceIte, realized t ht]
    exact congrArg cell (Fin.ext (Evm.WordStore.write_other ideal x.val same).symm)

/-- Reads after a write: the written slot returns the new word and every other
listed slot its old word, at the byte level. -/
theorem read_after_write {F : Roadmap.Fixed} {queries : List Roadmap.Bytes}
    {slots : List Slot} (collisionFree : CollisionFree F queries slots)
    {ideal : Evm.WordStore} {bytes : WordStore} (realized : Realizes F slots ideal bytes)
    {s t : Slot} (hs : s ∈ slots) (ht : t ∈ slots) (x : Fin W) (tail : Scalar.Stack) :
    ∃ next, storageStep (.op .SSTORE) (key (address F s) :: key x :: tail) bytes =
        some (tail, next) ∧
      storageStep (.op .SLOAD) (key (address F t) :: tail) next =
        some (key (if t = s then x else ideal.cells t) :: tail, next) := by
  obtain ⟨next, run, after⟩ := write_realized collisionFree realized hs x tail
  refine ⟨next, run, ?_⟩
  rw [read_realized after ht]
  by_cases same : t = s
  · rw [same, if_pos rfl, Evm.WordStore.write_cells_same]
  · rw [if_neg same]
    exact congrArg (fun w => some (key w :: tail, next))
      (Fin.ext (Evm.WordStore.write_other ideal x.val same))

/-- Frame: a write changes no other listed slot's byte cell. -/
theorem frame_realized {F : Roadmap.Fixed} {queries : List Roadmap.Bytes}
    {slots : List Slot} (collisionFree : CollisionFree F queries slots)
    {bytes next : WordStore} {s t : Slot} (hs : s ∈ slots) (ht : t ∈ slots)
    (other : t ≠ s) (value : Scalar.Word) (tail result : Scalar.Stack)
    (run : storageStep (.op .SSTORE) (key (address F s) :: value :: tail) bytes =
      some (result, next)) :
    next (address F t).val = bytes (address F t).val := by
  apply storage_write_frame bytes next _ value tail result _ run
  rw [key_toNat]
  exact fun eq => other (collisionFree.key_inj ht hs (congrArg (BitVec.ofNat 256) eq))

/-- A mapping entry's key is the hash of its ABI preimage plus the offset. -/
theorem mapping_key (F : Roadmap.Fixed) (k : Fin W) (s : Slot) (o : Nat) :
    address F (.hash k s o) =
      wmod ((F.hash (encoded (.entry k.val (address F s).val))).val + o) := by
  simpa only [Slot.add, Nat.zero_add, address_hash] using address_add F (.hash k s 0) o

/-- A dynamic array element's key is the hash of its slot plus the index. -/
theorem array_key (F : Roadmap.Fixed) (s : Slot) (o : Nat) :
    address F (.data s o) = wmod ((F.hash (encoded (.data (address F s).val))).val + o) := by
  simpa only [Slot.add, Nat.zero_add, address_data] using address_add F (.data s 0) o

/-- A member at a word offset is reached by the machine's wrapping addition. -/
theorem member_key (F : Roadmap.Fixed) (s : Slot) (i : Nat) :
    key (address F (s.add i)) = key (address F s) + BitVec.ofNat 256 i := by
  apply BitVec.eq_of_toNat_eq
  rw [key_toNat, address_add, BitVec.toNat_add, key_toNat, BitVec.toNat_ofNat]
  simp only [wmod, W, Nat.add_mod_mod]

/-- If the fixed hash is the actual Keccak-256 and memory already holds the ABI
preimage, the byte machine's own KECCAK256 computes the layout hash. -/
theorem keccak_key (F : Roadmap.Fixed) (actual : F.evm.keccak = Roadmap.Evm.keccakWord)
    (p : Storage.Pre) (s : State) (offset length : Scalar.Word) (tail : Scalar.Stack)
    (shape : s.data.stack = offset :: length :: tail)
    (preimage : Environment.readMemory s.data.memory offset.toNat length.toNat = encoded p) :
    memoryStep (.op .KECCAK256) s =
      some (s.withData 1 ⟨key (F.hash (encoded p)) :: tail, s.data.memory⟩) := by
  have digest : Environment.digest (encoded p) = cell (F.hash (encoded p)) := by
    apply Subtype.ext
    simp only [Environment.digest, cell, lenU, Roadmap.Fixed.hash, actual,
      Roadmap.Evm.keccakWord, Nat.mod_eq_of_lt (Environment.keccak_bound _)]
  apply (memoryStep_iff (.op .KECCAK256) s _).mpr
  simp only [NumericSlice.toEnvironment, shape, List.map_cons, Environment.LoadV2.step,
    Environment.sliceStep, Environment.cryptoStep, environmentWord, lenU, Int.toNat_natCast,
    preimage, digest, ← environmentWord_key]

/-- `Realizes` is the existing `Transport` of any slot-indexed view of the store. -/
theorem realizes_transport (F : Roadmap.Fixed) (slots : List Slot) (ideal : Evm.WordStore)
    (bytes : WordStore) (view : Storage.Representation.Store)
    (agree : ∀ s ∈ slots, view (Storage.ofSlot s) = cell (ideal.cells s)) :
    Realizes F slots ideal bytes ↔ Storage.Representation.Transport W (hashPre F)
      (slots.map Storage.ofSlot) view bytes := by
  constructor
  · intro realized l member
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp member
    rw [← address_val, realized s hs, agree s hs]
  · intro transported s hs
    rw [address_val, transported _ (List.mem_map_of_mem hs), agree s hs]

/-- Given a represented view, a source scalar is what SLOAD returns at its slot. -/
theorem typed_read {F : Roadmap.Fixed} {slots : List Slot} {bytes : WordStore}
    {view : Storage.Representation.Store} {p : PrimTy} {x : p.Denote} {s : Slot}
    (transported : Storage.Representation.Transport W (hashPre F)
      (slots.map Storage.ofSlot) view bytes)
    (represented : Storage.Representation.ValueRep (.prim x) .word (Storage.ofSlot s) view)
    (member : s ∈ slots) (tail : Scalar.Stack) :
    storageStep (.op .SLOAD) (key (address F s) :: tail) bytes =
      some (Scalar.encodeValue .uint (PrimTy.toWord x) :: tail, bytes) := by
  simp only [storageStep, key_toNat, address_val,
    transported _ (List.mem_map_of_mem member), Storage.Representation.scalar_read represented]

/-- Draft policy: the symbolic store a transaction commits; entry on failure. -/
def idealCommitted (m : Machine) : Evm.Out → Evm.WordStore
  | .ok final _ => final.store
  | _ => m.store

/-- Draft policy: the numeric store a transaction commits; entry on failure. -/
def numericCommitted (v : Numeric) : Result Numeric → Fin W → Fin W
  | .ok final _ => final.store
  | _ => v.store

/-- Policy restatement: only success uses the bridge; the failure cases hold
by definition of the committed stores. Machine rollback is not proved. -/
theorem committed_realizes {F : Roadmap.Fixed} {slots : List Slot} {m : Machine}
    {v : Numeric} (entry : Represents F slots m v) {out : Evm.Out} {result : Result Numeric}
    (related : ResultRelated F slots (idealResult out) result) {bytes : WordStore}
    (tracks : Tracks (numericCommitted v result) bytes) :
    Realizes F slots (idealCommitted m out) bytes := by
  cases out <;> cases result <;>
    first
    | exact tracks_realizes related.2 tracks
    | exact tracks_realizes entry tracks
    | cases related

/-- Prefix states: running and successful cursors realize the reached symbolic
store in every tracking byte store; failures agree and carry no store. -/
def CursorRealizes (F : Roadmap.Fixed) (slots : List Slot) :
    Cursor Machine → Cursor Numeric → Prop
  | .running _ _ _ m, .running _ _ _ v | .halted (.ok m _), .halted (.ok v _) =>
      ∀ bytes, Tracks v.store bytes → Realizes F slots m.store bytes
  | .halted .revert, .halted .revert | .halted .fault, .halted .fault => True
  | _, _ => False

theorem related_realizes {F : Roadmap.Fixed} {slots : List Slot} {a : Cursor Machine}
    {b : Cursor Numeric} (related : Related F slots a b) : CursorRealizes F slots a b := by
  rcases a with _ | ⟨_ | _ | _⟩ <;> rcases b with _ | ⟨_ | _ | _⟩ <;>
    first
    | exact fun _ tracks => tracks_realizes related.2.2.2 tracks
    | exact fun _ tracks => tracks_realizes related.2 tracks
    | exact related

/-- One compilation, at every original `Input`, fixed hash, numeric world and
observed footprint (empty `observed` says nothing), under only the existing
`Ready` and `Premise`: every byte store tracking the numeric store realizes
the symbolic store, at each prefix and at the committed-policy final store. -/
def Covered {C : Contract} {Γ Δ : Ctx} {b : Nat} {frag : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ}
    (r : Evm.Compiler.Compilation b frag P) : Prop :=
  ∀ (L frame : Nat) (base : Nat → Fin W) (σ : Solidity.State C Γ) (m : Machine),
    r.Input L frame base σ m →
  ∀ (F : Roadmap.Fixed) (v : Numeric) (observed : List Slot),
    (∀ n, Ready producer F n r.code m v observed →
      Solidity.Goals.HashContract.Premise producer F n r.code m v observed →
      ∀ k, k ≤ n → CursorRealizes F observed
        (producer.ideal k r.code m) (producer.numeric F k r.code v)) ∧
    ((∀ n, Ready producer F n r.code m v observed ∧
        Solidity.Goals.HashContract.Premise producer F n r.code m v observed) →
      ∃ result, Limit (fun n => producer.numeric F n r.code v) result ∧
        ∀ bytes, Tracks (numericCommitted v result) bytes →
          Realizes F observed (idealCommitted m (observe P σ r.code m).intrinsic) bytes)

/-- Every successful compilation is covered, on the compiler's whole domain. -/
theorem compiled_covered {C : Contract} {Γ Δ : Ctx} (b : Nat) (frag : Evm.Frag Γ)
    (P : Solidity.Prog C Γ Δ) (r : Evm.Compiler.Compilation b frag P)
    (compiled : Evm.Compiler.compile b frag P = some r) : Covered r := by
  intro L frame base σ m input F v observed
  obtain ⟨finite, limit⟩ := (compiler_bridge b frag P r compiled L frame base σ m input).2
    F v observed
  refine ⟨fun n ready premise k le =>
    related_realizes ((finite n ready premise).1 k le), fun all => ?_⟩
  obtain ⟨⟨result, reached, related⟩, _⟩ := limit all
  refine ⟨result, reached, fun bytes tracks => committed_realizes ?_ related tracks⟩
  exact represents_subset F _ observed
    (fun s member => List.mem_append.mpr (Or.inl member)) m v (all 0).1.2.2.2

/-- The `compilerTotal` domain: every accepted program has a public compilation
that is not statically refused and whose storage is covered. -/
theorem accepted_covered (C : Contract) (Γ Δ : Ctx) (P : Solidity.Prog C Γ Δ)
    (accepted : Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P)
    (b L frame : Nat) (bound : L ≤ Evm.Lmax) :
    ∃ r : Evm.Compiler.Compilation b (Evm.Frag.init Γ) P,
      Evm.Compiler.compile b (Evm.Frag.init Γ) P = some r ∧
      Backend.Passes.WholeProgram.staticRefused r L frame = false ∧ Covered r := by
  obtain ⟨r, compiled, admitted⟩ := Backend.compiler_total C Γ Δ P accepted b L frame bound
  exact ⟨r, compiled, admitted, compiled_covered b _ P r compiled⟩

#print axioms sload_tracks
#print axioms underflow_iff
#print axioms atom_tracks
#print axioms checked_refusal
#print axioms read_after_write
#print axioms frame_realized
#print axioms mapping_key
#print axioms member_key
#print axioms keccak_key
#print axioms realizes_transport
#print axioms typed_read
#print axioms compiled_covered
#print axioms accepted_covered

end Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicStorage
