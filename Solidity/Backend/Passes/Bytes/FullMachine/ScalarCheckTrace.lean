import Solidity.Backend.Passes.Bytes.FullMachine.AssembledScalar
import Solidity.Backend.Passes.Bytes.FullMachine.ScalarCheck
import Solidity.Backend.Passes.Bytes.FullMachine.ConditionalEmission

/-! Composing existing scalar runs and terminal packets in actual assembled bytes.
All contracts here are local; concrete source clients must discharge them. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.ScalarCheck

theorem prefix_run (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32)
    (input output : Scalar.Stack) (actual : Scalar.run pre input = some output)
    (capacity : Scalar.stackBound pre (input.length : Int) = true) (s : State) :
    checkedAdvance pre.length (encode (artifact pre assertion suffix fits).code)
      (s.withControl ⟨0, input⟩) = some (s.withControl ⟨size pre, output⟩, none) := by
  apply checked_scalar_prefix pre (.pushTag 0 :: .instr (.op .JUMPI) :: post assertion suffix)
    _ ?_ input output actual capacity s
  rw [items_split]
  exact assembly pre assertion suffix fits

theorem prefix_observes_iff (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32)
    (input output : Scalar.Stack) (actual : Scalar.run pre input = some output)
    (capacity : Scalar.stackBound pre (input.length : Int) = true) (s : State)
    (observation : ByteObservation) :
    ObservesBytes (encode (artifact pre assertion suffix fits).code)
      (s.withControl ⟨0, input⟩) observation ↔
    ObservesBytes (encode (artifact pre assertion suffix fits).code)
      (s.withControl ⟨size pre, output⟩) observation :=
  observesBytes_prefix_iff _ _ _ pre.length
    (prefix_run pre assertion suffix fits input output actual capacity s) observation

/-- Both arms follow the actual emitted target, preserving the complete state. -/
theorem packet_run (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32)
    (word : Scalar.Word) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 2 (encode (artifact pre assertion suffix fits).code)
      (s.withControl ⟨size pre, word :: tail⟩) =
      some (s.withControl ⟨if word == 0 then
        size pre + (Instr.push (width pre assertion suffix) (immediate pre assertion suffix)).size + 1
        else (Scalar.immediate (immediate pre assertion suffix).toList).toNat, tail⟩, none) := by
  obtain ⟨bytes, valid⟩ := layout pre assertion suffix fits
  rw [bytes] at valid
  have actual := checked_jumpi_packet (encode pre) (width pre assertion suffix)
    (immediate pre assertion suffix)
    (encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix))
    word tail s capacity (Or.inr valid)
  rw [← bytes] at actual
  simpa only [length_encode] using actual

/-- Both computed branch arms preserve and reflect all continuation observations. -/
theorem computed_observes_iff (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32)
    (input tail : Scalar.Stack) (word : Scalar.Word)
    (actual : Scalar.run pre input = some (word :: tail))
    (prefixCapacity : Scalar.stackBound pre (input.length : Int) = true)
    (capacity : tail.length + 2 ≤ 1024) (s : State) (observation : ByteObservation) :
    ObservesBytes (encode (artifact pre assertion suffix fits).code)
      (s.withControl ⟨0, input⟩) observation ↔
    ObservesBytes (encode (artifact pre assertion suffix fits).code)
      (s.withControl ⟨if word == 0 then
        size pre + (Instr.push (width pre assertion suffix) (immediate pre assertion suffix)).size + 1
        else (Scalar.immediate (immediate pre assertion suffix).toList).toNat, tail⟩) observation :=
  (prefix_observes_iff pre assertion suffix fits input (word :: tail) actual prefixCapacity s
    observation).trans (observesBytes_prefix_iff _ _ _ 2
      (packet_run pre assertion suffix fits word tail s capacity) observation)

/-- A computed false word reaches the exact payload and full emitter state from PC zero. -/
theorem false_observes_iff (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32)
    (input tail : Scalar.Stack) (actual : Scalar.run pre input = some (0 :: tail))
    (prefixCapacity : Scalar.stackBound pre (input.length : Int) = true)
    (capacity : tail.length + 2 ≤ 1024) (s : State) :
    let body := Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix
    let middle := s.withControl ⟨size pre +
      (Instr.push (width pre assertion suffix) (immediate pre assertion suffix)).size + 1, tail⟩
    ∃ used, used ≤ body.length ∧ ∀ observation,
      ObservesBytes (encode (artifact pre assertion suffix fits).code)
        (s.withControl ⟨0, input⟩) observation ↔
      observation = .finite (middle.withData (size (body.take used))
        { middle.data with memory := Failure.Slice.putBytes middle.data.memory 0 (CheckFragment.input assertion).bytes })
        (.completed (CheckFragment.input assertion).observation) := by
  have terminal := conditional_emitted_observes_iff (encode pre) (width pre assertion suffix)
    (immediate pre assertion suffix) 0 (CheckFragment.input assertion)
    (.op .JUMPDEST :: suffix) [] s tail (CheckFragment.input_fits assertion) capacity
  simp only [List.append_nil] at terminal
  rw [← (layout pre assertion suffix fits).1] at terminal
  obtain ⟨used, bound, observed⟩ := terminal
  refine ⟨used, bound, fun observation => ?_⟩
  have result := (prefix_observes_iff pre assertion suffix fits input (0 :: tail) actual
    prefixCapacity s observation).trans (by simpa only [length_encode] using observed observation)
  simpa only [List.length_append, length_encode, Instr.length_encode, Instr.size,
    Nat.add_assoc] using result

#print axioms prefix_run
#print axioms prefix_observes_iff
#print axioms packet_run
#print axioms computed_observes_iff
#print axioms false_observes_iff
end Solidity.Backend.Passes.Bytes.FullMachine.V2.ScalarCheck
