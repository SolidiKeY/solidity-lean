import Solidity.Backend.Passes.Bytes.FullMachine.WordRead

/-!
# Checked stores establish the full-word image

Local initialization component for `Solidity.Goals.compilerTotal` (H3146/H3153).
The stored value is a runtime stack operand; code selects only its static address.
Reuses the unchanged MSTORE and checked PUSH semantics. No global layout,
initialization source, ownership premise or accepted-domain restriction is chosen.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.WordWrite

def code (address : Scalar.Word) : Program :=
  [Scalar.pushWord address, .op .MSTORE]

/-- Complete result, including the existing byte writer and preserved frame/store. -/
def result (s : State) (pc : Nat) (address value : Scalar.Word)
    (tail : Scalar.Stack) : State :=
  { s with pc := pc, data := ⟨tail,
      Environment.writeBytes s.data.memory address.toNat (Semantics.wordBytes value.toNat)⟩ }

private theorem store (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 1 (before ++ ((Instr.op .MSTORE).encode ++ after))
      (s.withControl ⟨before.length, address :: value :: tail⟩) =
      some (result s (before.length + 1) address value tail, none) := by
  rw [checkedAdvance, runFor_one, checkedStep_fetch _ _ (.op .MSTORE) after
    (by simp only [State.withControl, List.length_append, Instr.length_encode,
          Instr.size]; omega)
    (LabelExec.fetch_prefix before (.op .MSTORE) after)]
  apply checkedEffect_of_effect _ (.op .MSTORE) _ _ none (by decide) (by decide)
  · exact capacity
  · change tail.length ≤ 1024
    omega
  · apply (effect_memory_iff _ (.op .MSTORE) _
      ⟨tail, Environment.writeBytes s.data.memory address.toNat
        (Semantics.wordBytes value.toNat)⟩ rfl).mpr
    rfl

/-- Actual address push and write, without assuming the desired memory image. -/
theorem placed (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 2 (before ++ (encode (code address) ++ after))
      (s.withControl ⟨before.length, value :: tail⟩) =
      some (result s (before.length + 34) address value tail, none) := by
  have first := WordRead.push before ((Instr.op .MSTORE).encode ++ after)
    s address (value :: tail) capacity
  have second := store (before ++ (Scalar.pushWord address).encode)
    after s address value tail capacity
  simp only [List.length_append, Instr.length_encode, Scalar.pushWord, Instr.size] at second
  change checkedAdvance (1 + 1) _ _ = _
  rw [checkedAdvance_add]
  simp only [code, encode_cons, encode_nil, List.nil_append, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume]
  simpa only [Nat.add_assoc] using second

/-- The reached memory actually contains all 32 bytes of the runtime operand. -/
theorem image (s : State) (pc : Nat) (address value : Scalar.Word) (tail : Scalar.Stack) :
    Environment.readMemory (result s pc address value tail).data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat :=
  WordImage.written s.data.memory address value

/-- Exact full-state observation transport through the actual initialization. -/
theorem observes_iff (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (code address) ++ after))
      (s.withControl ⟨before.length, value :: tail⟩) observation ↔
    ObservesBytes (before ++ (encode (code address) ++ after))
      (result s (before.length + 34) address value tail) observation :=
  observesBytes_prefix_iff _ _ _ 2
    (placed before after s address value tail capacity) observation

/-- A real store followed by a real read recovers the full runtime word.
The byte image is proved from execution, not supplied as a premise. -/
theorem roundtrip (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 4
      (before ++ (encode (code address ++ WordRead.code address) ++ after))
      (s.withControl ⟨before.length, value :: tail⟩) =
      some (result s (before.length + 68) address value (value :: tail), none) := by
  have first := placed before (encode (WordRead.code address) ++ after)
    s address value tail capacity
  have second := WordRead.placed (before ++ encode (code address)) after
    (result s 0 address value tail) address value tail (image s 0 address value tail)
    (by omega)
  have width : size (code address) = 34 := rfl
  simp only [List.length_append, length_encode, width, result, State.withControl] at second
  change checkedAdvance (2 + 2) _ _ = _
  rw [checkedAdvance_add]
  simp only [encode_append, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume, result]
  simpa only [Nat.add_assoc] using second

/-- Preserve and reflect every observation after the initialized readback. -/
theorem roundtrip_observes_iff (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (code address ++ WordRead.code address) ++ after))
      (s.withControl ⟨before.length, value :: tail⟩) observation ↔
    ObservesBytes (before ++ (encode (code address ++ WordRead.code address) ++ after))
      (result s (before.length + 68) address value (value :: tail)) observation :=
  observesBytes_prefix_iff _ _ _ 4
    (roundtrip before after s address value tail capacity) observation

#print axioms roundtrip_observes_iff
#print axioms roundtrip

#print axioms placed
#print axioms image
#print axioms observes_iff

/-- A fetched read followed by a fetched write copies the full runtime word.
The read precedes the write, so self-copy and overlapping windows need no
separation premise. This is a local component, not a global layout proof. -/
theorem copy (before after : List UInt8) (s : State)
    (source destination value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory source.toNat 32 =
      Semantics.wordBytes value.toNat) (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 4
      (before ++ (encode (WordRead.code source ++ code destination) ++ after))
      (s.withControl ⟨before.length, tail⟩) =
      some (result s (before.length + 68) destination value tail, none) := by
  have first := WordRead.placed before (encode (code destination) ++ after)
    s source value tail image (by omega)
  have second := placed (before ++ encode (WordRead.code source)) after
    s destination value tail capacity
  have width : size (WordRead.code source) = 34 := rfl
  simp only [List.length_append, length_encode, width] at second
  change checkedAdvance (2 + 2) _ _ = _
  rw [checkedAdvance_add]
  simp only [encode_append, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume]
  simpa only [Nat.add_assoc] using second

/-- Copying transports the complete byte observation in both directions. -/
theorem copy_observes_iff (before after : List UInt8) (s : State)
    (source destination value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory source.toNat 32 =
      Semantics.wordBytes value.toNat) (capacity : tail.length + 2 ≤ 1024)
    (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (WordRead.code source ++ code destination) ++ after))
      (s.withControl ⟨before.length, tail⟩) observation ↔
    ObservesBytes (before ++ (encode (WordRead.code source ++ code destination) ++ after))
      (result s (before.length + 68) destination value tail) observation :=
  observesBytes_prefix_iff _ _ _ 4
    (copy before after s source destination value tail image capacity) observation

#print axioms copy
#print axioms copy_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.WordWrite
