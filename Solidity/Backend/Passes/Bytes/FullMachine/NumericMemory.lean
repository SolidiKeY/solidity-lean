import Solidity.Evm.MachineV3
import Solidity.Backend.MemoryOps.PhysicalByteJournal
import Solidity.Backend.Passes.Bytes.FullMachine.EntryWrite
import Solidity.Backend.Passes.Bytes.FullMachine.LocalCoordinates

/-!
# Constructed numeric word-memory images

Specialize the existing V3 byte reader to numeric word memory, using the
existing P6 layout and word serialization. No symbolic Slot is silently encoded.
Nat-indexed readback and losslessness need no physical-fit assumption; obtaining
WordFrame retains its existing span bounds. This is not a global source-memory
encoder, accepted-domain restriction, or choice of a new byte evaluator.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.NumericMemory

/-- The existing partial byte reader is total on this numeric specialization. -/
def bytes (words : Nat → Fin Evm.W) : Environment.Memory :=
  fun address => (Evm.memoryByteV3 (fun cell => .val (words cell)) address).getD 0

theorem byte_defined (words : Nat → Fin Evm.W) (address : Nat) :
    Evm.memoryByteV3 (fun cell => .val (words cell)) address = some (bytes words address) := rfl

/-- Each cell uses the same big-endian byte extraction as wordBytes. -/
theorem at_offset (words : Nat → Fin Evm.W) (cell j : Nat) (inside : j < 32) :
    bytes words (32 * cell + j) = UInt8.ofNat ((words cell).val / 256 ^ (31 - j)) := by
  have quotient : (32 * cell + j) / 32 = cell := by omega
  have remainder : (32 * cell + j) % 32 = j := by omega
  simp only [bytes, Evm.memoryByteV3, quotient, remainder, Option.getD_some]

private theorem byte_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n :=
  UInt8.ofNat_mod_size

/-- All numeric cells have simultaneous complete images, not caller-supplied images. -/
theorem read (words : Nat → Fin Evm.W) (cell : Nat) :
    Environment.readMemory (bytes words) (32 * cell) 32 = Semantics.wordBytes (words cell).val := by
  apply List.map_congr_left
  intro j member
  simpa only [Nat.toUInt8_eq, byte_mod] using
    at_offset words cell j (List.mem_range.mp member)

/-- The actual recursive V3 reader agrees on every window, including zero length. -/
theorem read_v3 (words : Nat → Fin Evm.W) (address length : Nat) :
    Evm.memoryReadV3 (fun cell => .val (words cell)) address length =
      some (Environment.readMemory (bytes words) address length) := by
  rw [MemoryOps.Physical.readMemory_eq_getBytes]
  induction length generalizing address with
  | zero => rfl
  | succ n ih =>
    simp only [Evm.memoryReadV3, byte_defined, ih, bind, Option.bind,
      pure, Failure.Slice.getBytes]

/-- Encoding a logical full-word update is exactly the existing byte write. -/
theorem write (words : Nat → Fin Evm.W) (cell : Nat) (word : Fin Evm.W) :
    bytes (Evm.upd words cell word) =
      Environment.writeBytes (bytes words) (32 * cell) (Semantics.wordBytes word.val) := by
  funext address
  by_cases same : address / 32 = cell
  · have coordinate : address = 32 * cell + address % 32 := by omega
    have inside : address % 32 < 32 := Nat.mod_lt _ (by decide)
    have length : address % 32 < (Semantics.wordBytes word.val).length := by
      rw [Environment.wordBytes_length]
      exact inside
    rw [coordinate, at_offset _ _ _ inside, Evm.upd_same,
      Environment.writeBytes_at _ _ _ _ length]
    simp only [Semantics.wordBytes, List.getElem_map, List.getElem_range,
      Nat.toUInt8_eq, byte_mod]
  · rw [Environment.writeBytes_frame]
    · simp only [bytes, Evm.memoryByteV3, Evm.upd, same, if_false]
    · rw [Environment.wordBytes_length]
      omega

/-- Equal byte memories recover every numeric cell, even at unbounded Nat indices. -/
theorem bytes_eq_iff (words other : Nat → Fin Evm.W) : bytes words = bytes other ↔ words = other := by
  constructor
  · intro equal
    funext cell
    have image := congrArg (fun memory => Environment.readMemory memory (32 * cell) 32) equal
    dsimp only at image
    rw [read, read] at image
    have word := WordSequence.word_bytes_injective
      (BitVec.ofFin (words cell)) (BitVec.ofFin (other cell)) image
    exact congrArg BitVec.toFin word
  · rintro rfl
    rfl

/-- Construct the existing local frame once its original span and numeric
conditions hold. No new bound is added to compiler acceptance. -/
theorem frame (machine : Evm.Machine) (words : Nat → Fin Evm.W) (live : Nat → Prop)
    (fits : ∀ cell, live cell → 32 * cell + 32 ≤ 2 ^ 256)
    (numeric : ∀ cell, live cell → machine.mem cell = .val (words cell)) :
    MemoryOps.Physical.WordFrame machine (bytes words) live :=
  ⟨fits, fun cell member => ⟨words cell, numeric cell member, read words cell⟩⟩

/-- Approved metadata relocation preserves every constructed word image. -/
theorem entry_read {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (cell : Nat) :
    Environment.readMemory (EntryRelocation.memory source (bytes words)) (160 + 32 * cell) 32 =
      Semantics.wordBytes (words cell).val := by
  rw [EntryRelocation.read_recover, read]

/-- Numeric updates commute with metadata entry, retaining all other bytes. -/
theorem entry_write {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (cell : Nat) (word : Fin Evm.W) :
    EntryRelocation.memory source (bytes (Evm.upd words cell word)) =
      Environment.writeBytes (EntryRelocation.memory source (bytes words))
        (160 + 32 * cell) (Semantics.wordBytes word.val) := by
  rw [write]
  exact EntryWrite.commutes source (bytes words) (32 * cell) (Semantics.wordBytes word.val)

/-- Entry equality recovers both the numeric memory and all five environment words. -/
theorem entry_eq_iff {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (words rest : Nat → Fin Evm.W) :
    EntryRelocation.memory source (bytes words) = EntryRelocation.memory other (bytes rest) ↔
      words = rest ∧ ∀ key : EnvKey, source.envVal key = other.envVal key := by
  rw [EntryRelocation.memory_eq_iff, bytes_eq_iff]

/-- Actual checked loading from the constructed image after metadata entry.
The physical coordinate and stack bound remain explicit component conditions. -/
theorem load {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (cell : Nat) (s : State)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell) (capacity : tail.length + 1 ≤ 1024) :
    let entered : State := { s with data := ⟨s.data.stack, EntryRelocation.memory source (bytes words)⟩ }
    checkedAdvance 2 (before ++ (encode (WordRead.code address) ++ after))
      (entered.withControl ⟨before.length, tail⟩) =
      some (entered.withControl ⟨before.length + 34, BitVec.ofFin (words cell) :: tail⟩, none) := by
  intro entered
  exact WordRead.placed before after entered address (BitVec.ofFin (words cell)) tail
    (by simpa only [coordinate] using entry_read source words cell) capacity

/-- Actual checked storing reaches the encoding of the logical word update. -/
theorem store {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (cell : Nat) (word : Fin Evm.W) (s : State)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell) (capacity : tail.length + 2 ≤ 1024) :
    let entered : State := { s with data := ⟨s.data.stack, EntryRelocation.memory source (bytes words)⟩ }
    checkedAdvance 2 (before ++ (encode (WordWrite.code address) ++ after))
      (entered.withControl ⟨before.length, BitVec.ofFin word :: tail⟩) =
      some ({ s with pc := before.length + 34, data := ⟨tail,
        EntryRelocation.memory source (bytes (Evm.upd words cell word))⟩ }, none) := by
  intro entered
  rw [entry_write]
  simpa only [entered, WordWrite.result, coordinate] using
    WordWrite.placed before after entered address (BitVec.ofFin word) tail capacity

/-- Loading preserves and reflects every independent full-state byte observation. -/
theorem load_observes_iff {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (cell : Nat) (s : State)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell) (capacity : tail.length + 1 ≤ 1024)
    (observation : ByteObservation) :
    let entered : State := { s with data := ⟨s.data.stack, EntryRelocation.memory source (bytes words)⟩ }
    ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
      (entered.withControl ⟨before.length, tail⟩) observation ↔
    ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
      (entered.withControl ⟨before.length + 34, BitVec.ofFin (words cell) :: tail⟩) observation := by
  intro entered
  exact observesBytes_prefix_iff _ _ _ 2
    (load source words cell s before after address tail coordinate capacity) observation

/-- Storing retains the complete observation type, including failure and divergence. -/
theorem store_observes_iff {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (cell : Nat) (word : Fin Evm.W) (s : State)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell) (capacity : tail.length + 2 ≤ 1024)
    (observation : ByteObservation) :
    let entered : State := { s with data := ⟨s.data.stack, EntryRelocation.memory source (bytes words)⟩ }
    ObservesBytes (before ++ (encode (WordWrite.code address) ++ after))
      (entered.withControl ⟨before.length, BitVec.ofFin word :: tail⟩) observation ↔
    ObservesBytes (before ++ (encode (WordWrite.code address) ++ after))
      { s with pc := before.length + 34, data := ⟨tail,
        EntryRelocation.memory source (bytes (Evm.upd words cell word))⟩ } observation := by
  intro entered
  exact observesBytes_prefix_iff _ _ _ 2
    (store source words cell word s before after address tail coordinate capacity) observation

/-- The unchanged compiler Input supplies simultaneous images for every primitive
local. The existential numeric extension makes no assertion about symbolic or
heap cells; it is not the global source-memory encoder or a physical-fit proof. -/
theorem input_images {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) :
    ∃ words : Nat → Fin Evm.W, ∀ {p : PrimTy} (i : Idx Γ (.val p)),
      LocalCoordinates.view b machine.mem (Evm.lvl 0 i) = .val (words (Evm.lvl 0 i)) ∧
      Environment.readMemory (EntryRelocation.memory source (bytes words))
        (160 + 32 * Evm.lvl 0 i) 32 =
          Semantics.wordBytes (Scalar.encodeValue p (source.env.get i)).toNat := by
  let words : Nat → Fin Evm.W := fun cell =>
    match LocalCoordinates.view b machine.mem cell with
    | .val word => word
    | .slot _ => Evm.wmod 0
  refine ⟨words, ?_⟩
  intro p i
  obtain ⟨word, represented, encoded⟩ := LocalCoordinates.input_word r input i
  have selected : words (Evm.lvl 0 i) = word := by simp only [words, represented]
  have numeric : (Scalar.encodeValue p (source.env.get i)).toNat = word.val := by
    rw [encoded, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show word.val < 2 ^ 256 from word.isLt)]
  refine ⟨?_, ?_⟩
  · rw [selected]
    exact represented
  · rw [entry_read, selected, numeric]

#print axioms input_images

#print axioms load
#print axioms store
#print axioms load_observes_iff
#print axioms store_observes_iff

#print axioms byte_defined
#print axioms at_offset
#print axioms read
#print axioms read_v3
#print axioms write
#print axioms bytes_eq_iff
#print axioms frame
#print axioms entry_read
#print axioms entry_write
#print axioms entry_eq_iff
end Solidity.Backend.Passes.Bytes.FullMachine.V2.NumericMemory
