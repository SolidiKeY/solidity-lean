import Solidity.Backend.Passes.Bytes.FullMachine.SymbolicCheck
import Solidity.Backend.Passes.Bytes.FullMachine.ConditionalEmission

/-! Checked execution of the actual symbolically assembled check packet.
The entry word is still a local component parameter; literal selection is joined
separately. Memory, storage and environment survive the continuing packet. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicCheck

def fallthrough (condition assertion : Bool) (suffix : Program) : Nat :=
  33 + (Instr.push (width condition assertion suffix)
    (immediate condition assertion suffix)).size + 1

def target (condition assertion : Bool) (suffix : Program) : Nat :=
  (Scalar.immediate (immediate condition assertion suffix).toList).toNat

/-- Both actual branch arms use the operand emitted by the assembler. -/
theorem entry (condition assertion : Bool) (suffix : Program) (word : Scalar.Word)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 2 (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨33, word :: tail⟩) =
      some (s.withControl ⟨if word == 0 then fallthrough condition assertion suffix
        else target condition assertion suffix, tail⟩, none) := by
  have valid := valid_target condition assertion suffix
  rw [packet] at valid
  have actual := checked_jumpi_packet (encode (conditionCode condition))
    (width condition assertion suffix) (immediate condition assertion suffix)
    (encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix))
    word tail s capacity (Or.inr valid)
  rw [← packet] at actual
  simpa only [length_encode, condition_size, fallthrough, target] using actual

/-- Preservation and reflection retain all observations, including failures and divergence. -/
theorem entry_observes_iff (condition assertion : Bool) (suffix : Program)
    (word : Scalar.Word) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨33, word :: tail⟩) observation ↔
    ObservesBytes (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨if word == 0 then fallthrough condition assertion suffix
        else target condition assertion suffix, tail⟩) observation :=
  observesBytes_prefix_iff _ _ _ 2 (entry condition assertion suffix word tail s capacity) observation

/-- The false arm reaches precisely the existing emitter's full state and payload. -/
theorem false_observes_iff (condition assertion : Bool) (suffix : Program)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    let body := Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix
    let middle := s.withControl ⟨fallthrough condition assertion suffix, tail⟩
    ∃ used, used ≤ body.length ∧ ∀ observation,
      ObservesBytes (encode (artifact condition assertion suffix).code)
        (s.withControl ⟨33, 0 :: tail⟩) observation ↔
      observation = .finite (middle.withData (size (body.take used))
        { middle.data with memory := Failure.Slice.putBytes middle.data.memory 0 (CheckFragment.input assertion).bytes })
        (.completed (CheckFragment.input assertion).observation) := by
  have actual := conditional_emitted_observes_iff (encode (conditionCode condition))
    (width condition assertion suffix) (immediate condition assertion suffix) 0
    (CheckFragment.input assertion) (.op .JUMPDEST :: suffix) [] s tail
    (CheckFragment.input_fits assertion) capacity
  simp only [List.append_nil] at actual
  rw [← packet] at actual
  simpa only [List.length_append, length_encode, condition_size, Instr.length_encode,
    Instr.size, fallthrough, Nat.add_assoc] using actual

#print axioms entry
#print axioms entry_observes_iff
#print axioms false_observes_iff
end Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicCheck
