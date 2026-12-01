import Solidity.Backend.Passes.Bytes.FullMachine.EntryWrite
import Solidity.Backend.Passes.Bytes.FullMachine.LocalCoordinates

/-!
# Numeric local footprints across relocated byte execution

Compose the existing numeric WordFrame with local-coordinate projection and
the total entry encoder. Bounds and initial representation are local component
conditions, not compiler acceptance premises. Symbolic slots, pointer scaling,
global frame sizing and construction from Compilation.Input remain obligations.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalFrame
open MemoryOps.Physical (WordFrame)

/-- Projecting an arbitrary-base indexed update is the existing relative update. -/
theorem project_write (machine : Evm.Machine) (b cell : Nat) (word : Evm.Word) :
    { Evm.Memory.writeMachine machine (b + cell) word with
      mem := LocalCoordinates.view b
        (Evm.Memory.writeMachine machine (b + cell) word).mem } =
    Evm.Memory.writeMachine
      { machine with mem := LocalCoordinates.view b machine.mem } cell word := by
  simp only [Evm.Memory.writeMachine, LocalCoordinates.update]

/-- Reuse the original footprint preservation theorem, retaining arbitrary b. -/
theorem write {machine : Evm.Machine} {bytes : Environment.Memory}
    {live : Nat → Prop} (b : Nat)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem } bytes live)
    (cell : Nat) (word : Fin Evm.W) (fits : 32 * cell + 32 ≤ 2 ^ 256) :
    WordFrame
      { Evm.Memory.writeMachine machine (b + cell) (.val word) with
        mem := LocalCoordinates.view b
          (Evm.Memory.writeMachine machine (b + cell) (.val word)).mem }
      (Environment.writeBytes bytes (32 * cell) (Semantics.wordBytes word.val))
      (fun selected => live selected ∨ selected = cell) := by
  rw [project_write]
  exact frame.write cell word fits

/-- Each represented numeric cell has the same full word after metadata entry. -/
theorem image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    {machine : Evm.Machine} {bytes : Environment.Memory} {live : Nat → Prop}
    (b : Nat)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem } bytes live)
    (cell : Nat) (member : live cell) :
    ∃ word : Fin Evm.W, machine.mem (b + cell) = .val word ∧
      Environment.readMemory (EntryRelocation.memory source bytes) (160 + 32 * cell) 32 =
        Semantics.wordBytes word.val := by
  obtain ⟨word, value, bytes⟩ := frame.cells cell member
  refine ⟨word, value, ?_⟩
  rw [EntryRelocation.read_recover]
  exact bytes

/-- Both actual stores execute and the updated relative footprint follows.
The translated span bound is stronger than the unshifted WordFrame bound. -/
theorem store {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (machine : Evm.Machine) (s : State) (b cell : Nat) (word : Fin Evm.W)
    (live : Nat → Prop)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem }
      s.data.memory live)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell)
    (fits : 160 + 32 * cell + 32 ≤ 2 ^ 256) (capacity : tail.length + 2 ≤ 1024) :
    Evm.run [.mstore (b + cell)] (machine.push (.val word)) =
      .ok (Evm.Memory.writeMachine machine (b + cell) (.val word)) 0 ∧
    checkedAdvance 2 (before ++ (encode (WordWrite.code address) ++ after))
      ((EnvironmentIsolation.entry source s).withControl
        ⟨before.length, BitVec.ofFin word :: tail⟩) =
      some ({ s with pc := before.length + 34, data := ⟨tail,
        EntryRelocation.memory source
          (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))⟩ },
        none) ∧
    WordFrame
      { Evm.Memory.writeMachine machine (b + cell) (.val word) with
        mem := LocalCoordinates.view b
          (Evm.Memory.writeMachine machine (b + cell) (.val word)).mem }
      (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))
      (fun selected => live selected ∨ selected = cell) := by
  have unshifted : 32 * cell + 32 ≤ 2 ^ 256 :=
    Nat.le_trans (by omega : 32 * cell + 32 ≤ 160 + 32 * cell + 32) fits
  refine ⟨rfl, ?_, write b frame cell word unshifted⟩
  exact EntryWrite.placed source before after s (32 * cell) address (BitVec.ofFin word)
    tail coordinate capacity

/-- A represented cell determines matching intrinsic and actual byte reads.
All later observations are preserved and reflected by the checked prefix. -/
theorem load {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (machine : Evm.Machine) (s : State) (b cell : Nat) (live : Nat → Prop)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem }
      s.data.memory live) (member : live cell)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell) (capacity : tail.length + 1 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run [.mload (b + cell)] machine = .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 2 (before ++ (encode (WordRead.code address) ++ after))
        ((EnvironmentIsolation.entry source s).withControl ⟨before.length, tail⟩) =
        some ((EnvironmentIsolation.entry source s).withControl
          ⟨before.length + 34, BitVec.ofFin word :: tail⟩, none) ∧
      ∀ observation : ByteObservation,
        ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
          ((EnvironmentIsolation.entry source s).withControl ⟨before.length, tail⟩) observation ↔
        ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
          ((EnvironmentIsolation.entry source s).withControl
            ⟨before.length + 34, BitVec.ofFin word :: tail⟩) observation := by
  obtain ⟨word, value, bytes⟩ := image source b frame cell member
  have represented : Environment.readMemory (EnvironmentIsolation.entry source s).data.memory
      address.toNat 32 = Semantics.wordBytes (BitVec.ofFin word).toNat := by
    simpa only [EnvironmentIsolation.entry, coordinate] using bytes
  refine ⟨word, ?_, WordRead.placed before after (EnvironmentIsolation.entry source s)
    address (BitVec.ofFin word) tail represented capacity, ?_⟩
  · change Evm.Out.ok (machine.push (machine.mem (b + cell))) 0 = _
    rw [value]
  · intro observation
    exact WordRead.observes_iff before after (EnvironmentIsolation.entry source s)
      address (BitVec.ofFin word) tail represented capacity observation


/-- The actual indexed store/load trace reads the word just written. -/
theorem intrinsic_store_load (machine : Evm.Machine) (cell : Nat) (word : Evm.Word) :
    Evm.run [.mstore cell, .mload cell] (machine.push word) =
      .ok ((Evm.Memory.writeMachine machine cell word).push word) 0 := by
  change Evm.Out.ok ((Evm.Memory.writeMachine machine cell word).push
    ((Evm.Memory.writeMachine machine cell word).mem cell)) 0 = _
  simp only [Evm.Memory.writeMachine, Evm.upd_same]

/-- Actual roundtrip execution on both sides derives the updated local footprint.
Only the existing component address/span/stack conditions are used. -/
theorem store_load_frame {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (machine : Evm.Machine) (s : State) (b cell : Nat) (word : Fin Evm.W)
    (live : Nat → Prop)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem }
      s.data.memory live)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell)
    (fits : 160 + 32 * cell + 32 ≤ 2 ^ 256) (capacity : tail.length + 2 ≤ 1024) :
    Evm.run [.mstore (b + cell), .mload (b + cell)] (machine.push (.val word)) =
      .ok ((Evm.Memory.writeMachine machine (b + cell) (.val word)).push (.val word)) 0 ∧
    checkedAdvance 4
      (before ++ (encode (WordWrite.code address ++ WordRead.code address) ++ after))
      ((EnvironmentIsolation.entry source s).withControl
        ⟨before.length, BitVec.ofFin word :: tail⟩) =
      some ({ s with pc := before.length + 68, data := ⟨BitVec.ofFin word :: tail,
        EntryRelocation.memory source
          (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))⟩ },
        none) ∧
    WordFrame
      { Evm.Memory.writeMachine machine (b + cell) (.val word) with
        mem := LocalCoordinates.view b
          (Evm.Memory.writeMachine machine (b + cell) (.val word)).mem }
      (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))
      (fun selected => live selected ∨ selected = cell) := by
  refine ⟨intrinsic_store_load machine (b + cell) (.val word), ?_,
    write b frame cell word (Nat.le_trans (by omega) fits)⟩
  simpa only [WordWrite.result, EnvironmentIsolation.entry, coordinate, EntryWrite.commutes]
    using WordWrite.roundtrip before after (EnvironmentIsolation.entry source s)
      address (BitVec.ofFin word) tail capacity

/-- A selected primitive local obtains its byte image from the original Input.
Preparation replaces payload bytes 0..31 before the existing metadata relocation;
this is not a simultaneous all-local layout or lossless source-memory encoding.
The static read code is independent of the source state and represented word. -/
theorem input_read {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) {p : PrimTy} (i : Idx Γ (.val p))
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    let value := Scalar.encodeValue p (source.env.get i)
    let prepared : State := { s with data := ⟨s.data.stack,
      Environment.writeBytes s.data.memory 0 (Semantics.wordBytes value.toNat)⟩ }
    let entered := EnvironmentIsolation.entry source prepared
    ∃ word : Fin Evm.W, value = BitVec.ofNat 256 word.val ∧
      Evm.run (Evm.compileSimple b (Solidity.Simple.local (C := C) i)) machine =
        .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 2 (before ++ (encode (WordRead.code 160) ++ after))
        (entered.withControl ⟨before.length, tail⟩) =
        some (entered.withControl ⟨before.length + 34, value :: tail⟩, none) ∧
      ∀ observation : ByteObservation,
        ObservesBytes (before ++ (encode (WordRead.code 160) ++ after))
          (entered.withControl ⟨before.length, tail⟩) observation ↔
        ObservesBytes (before ++ (encode (WordRead.code 160) ++ after))
          (entered.withControl ⟨before.length + 34, value :: tail⟩) observation := by
  dsimp only
  let value := Scalar.encodeValue p (source.env.get i)
  let prepared : State := { s with data := ⟨s.data.stack,
    Environment.writeBytes s.data.memory 0 (Semantics.wordBytes value.toNat)⟩ }
  have image : Environment.readMemory
      (EnvironmentIsolation.entry source prepared).data.memory (160 : Scalar.Word).toNat 32 =
      Semantics.wordBytes value.toNat := by
    change Environment.readMemory (EntryRelocation.memory source
      (Environment.writeBytes s.data.memory 0 (Semantics.wordBytes value.toNat)))
      (160 + 0) 32 = _
    rw [EntryRelocation.read_recover]
    simpa only [Environment.wordBytes_length] using
      Environment.read_written (Semantics.wordBytes value.toNat) 0 s.data.memory
  obtain ⟨word, loaded, encoded⟩ := LocalCoordinates.input_word r input i
  refine ⟨word, encoded, ?_, ?_, ?_⟩
  · change Evm.Out.ok (machine.push (machine.mem (Evm.lvl b i))) 0 = _
    rw [← LocalCoordinates.read b machine.mem i, loaded]
  · exact WordRead.placed before after (EnvironmentIsolation.entry source prepared)
      160 value tail image capacity
  · intro observation
    exact WordRead.observes_iff before after (EnvironmentIsolation.entry source prepared)
      160 value tail image capacity observation

#print axioms input_read

#print axioms intrinsic_store_load
#print axioms store_load_frame

#print axioms project_write
#print axioms write
#print axioms image
#print axioms store
#print axioms load

end Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalFrame
