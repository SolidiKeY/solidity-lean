import Solidity.Backend.Passes.Bytes.FullMachine.ObservationPrefix
import Solidity.Backend.Passes.Bytes.FullMachine.Coverage
import Solidity.Backend.MemoryOps.PhysicalWordFrame
import Solidity.Yul.World.LoadV2Port

/-!
# Full-width byte-image readback

Prerequisite for `Solidity.Goals.compilerTotal` under H3146/H3153. Reuse the
existing memory evaluator and independent word encoding, including identities
above 160 bits. The image is a local memory assertion, not a new global entry
premise: placement, initialization and isolation remain producer obligations.
No physical Frame or opcode changes, reserved slots or external EVM claims.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.WordImage

/-- Read the complete word from its actual bytes at any representable address. -/
theorem load (frame : Environment.Frame) (memory : Environment.Memory)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory memory address.toNat 32 =
      Semantics.wordBytes value.toNat) :
    Environment.LoadV2.step frame (.op .MLOAD)
      (NumericSlice.toEnvironment ⟨address :: tail, memory⟩) =
      some (NumericSlice.toEnvironment ⟨value :: tail, memory⟩) := by
  exact Yul.World.LoadV2Port.load_image frame memory (environmentWord address)
    ⟨value.toNat, value.isLt⟩ (tail.map environmentWord) image

/-- The image follows from an actual write, without an endian axiom. -/
theorem written (memory : Environment.Memory) (address value : Scalar.Word) :
    Environment.readMemory
      (Environment.writeBytes memory address.toNat (Semantics.wordBytes value.toNat))
      address.toNat 32 = Semantics.wordBytes value.toNat := by
  simpa only [Environment.wordBytes_length] using
    Environment.read_written (Semantics.wordBytes value.toNat) address.toNat memory

/-- Disjoint writes preserve the image; no global layout is selected here. -/
theorem framed (memory : Environment.Memory) (address value : Scalar.Word)
    (destination : Nat) (bytes : List UInt8)
    (image : Environment.readMemory memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (separate : address.toNat + 32 ≤ destination ∨
      destination + bytes.length ≤ address.toNat) :
    Environment.readMemory (Environment.writeBytes memory destination bytes)
      address.toNat 32 = Semantics.wordBytes value.toNat := by
  rw [MemoryOps.Physical.readMemory_write_frame memory address.toNat 32
    destination bytes separate]
  exact image

/-- Exact fetched full-state read: only the PC and top stack word change. -/
theorem checked (code : List UInt8) (s : State) (address value : Scalar.Word)
    (tail : Scalar.Stack) (rest : List UInt8)
    (stack : s.data.stack = address :: tail)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (capacity : tail.length + 1 ≤ 1024)
    (inside : s.pc < code.length)
    (fetch : Creation.fetch (code.drop s.pc) = some (.op .MLOAD, rest)) :
    checkedAdvance 1 code s =
      some (s.withData 1 ⟨value :: tail, s.data.memory⟩, none) := by
  rw [checkedAdvance, runFor_one, checkedStep_fetch code s _ rest inside fetch]
  apply checkedEffect_of_effect code (.op .MLOAD) s
    (s.withData 1 ⟨value :: tail, s.data.memory⟩) none (by decide) (by decide)
  · simpa only [stack, List.length_cons] using capacity
  · exact capacity
  · apply (effect_memory_iff code (.op .MLOAD) s
      ⟨value :: tail, s.data.memory⟩ rfl).mpr
    have data : s.data = ⟨address :: tail, s.data.memory⟩ := by
      change NumericSlice.mk s.data.stack s.data.memory = _
      rw [stack]
    rw [data]
    exact load s.frame s.data.memory address value tail image

/-- Both directions cover every exit/payload, divergence and coverage refusal. -/
theorem observes_iff (code : List UInt8) (s : State) (address value : Scalar.Word)
    (tail : Scalar.Stack) (rest : List UInt8)
    (stack : s.data.stack = address :: tail)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (capacity : tail.length + 1 ≤ 1024)
    (inside : s.pc < code.length)
    (fetch : Creation.fetch (code.drop s.pc) = some (.op .MLOAD, rest))
    (observation : ByteObservation) :
    ObservesBytes code s observation ↔
      ObservesBytes code (s.withData 1 ⟨value :: tail, s.data.memory⟩) observation :=
  observesBytes_prefix_iff code s _ 1
    (checked code s address value tail rest stack image capacity inside fetch) observation

/-- Byte placement discharges fetch and end-PC conditions, at any prefix. -/
theorem placed (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 1 (before ++ ((Instr.op .MLOAD).encode ++ after))
      (s.withControl ⟨before.length, address :: tail⟩) =
      some (s.withControl ⟨before.length + 1, value :: tail⟩, none) := by
  exact checked _ (s.withControl ⟨before.length, address :: tail⟩)
    address value tail after rfl image capacity
    (by simp only [State.withControl, List.length_append, Instr.length_encode,
          Instr.size]; omega)
    (LabelExec.fetch_prefix before (.op .MLOAD) after)

#print axioms placed

#print axioms load
#print axioms written
#print axioms framed
#print axioms checked
#print axioms observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.WordImage
