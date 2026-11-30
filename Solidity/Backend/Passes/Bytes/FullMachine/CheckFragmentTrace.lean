import Solidity.Backend.Passes.Bytes.FullMachine.CheckFragment
import Solidity.Backend.Passes.Bytes.FullMachine.ConditionalEmission

/-! Both runtime arms of the statically selected require/assert fragment.
No payload-fit or destination-validity hypothesis is supplied by the caller.
Capacity remains a local obligation; source condition lowering is not assumed proved. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment

/-- Actual artifact bytes consume the condition and choose the physical arm. -/
theorem entry (assertion : Bool) (suffix : Program) (condition : Scalar.Word)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 2 (encode (artifact assertion suffix).code)
      (s.withControl ⟨0, condition :: tail⟩) =
      some (s.withControl ⟨if condition == 0 then 34 else destination assertion, tail⟩, none) := by
  rw [artifact_code]
  have valid : validJumpdest (LabelExec.branchCode [] width (immediate assertion) .JUMPI
      (encode (Failure.emit 0 (input assertion) ++ (.op .JUMPDEST :: suffix))))
      (Scalar.immediate (immediate assertion).toList).toNat = true := by
    rw [← packet, immediate_value]
    exact valid_destination assertion suffix
  have actual := checked_jumpi_packet [] width (immediate assertion)
    (encode (Failure.emit 0 (input assertion) ++ (.op .JUMPDEST :: suffix)))
    condition tail s capacity (Or.inr valid)
  simpa only [← packet, immediate_value, List.length_nil, width, Instr.size, Nat.zero_add] using actual

/-- Every observation of either selected arm is preserved and reflected. -/
theorem observes_iff (assertion : Bool) (suffix : Program) (condition : Scalar.Word)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024)
    (observation : ByteObservation) :
    ObservesBytes (encode (artifact assertion suffix).code)
      (s.withControl ⟨0, condition :: tail⟩) observation ↔
    ObservesBytes (encode (artifact assertion suffix).code)
      (s.withControl ⟨if condition == 0 then 34 else destination assertion, tail⟩) observation :=
  observesBytes_prefix_iff _ _ _ 2 (entry assertion suffix condition tail s capacity) observation

/-- The false arm emits exactly the statically selected payload and reached state.
The continuation is unrestricted because the failure emitter never executes it. -/
theorem false_observes_iff (assertion : Bool) (suffix : Program) (tail : Scalar.Stack)
    (s : State) (capacity : tail.length + 2 ≤ 1024) :
    let middle := s.withControl ⟨34, tail⟩
    ∃ used, used ≤ (Failure.emit 0 (input assertion) ++ (.op .JUMPDEST :: suffix)).length ∧
      ∀ observation, ObservesBytes (encode (artifact assertion suffix).code)
        (s.withControl ⟨0, 0 :: tail⟩) observation ↔
        observation = .finite
          (middle.withData (size ((Failure.emit 0 (input assertion) ++
            (.op .JUMPDEST :: suffix)).take used))
            { middle.data with memory := Failure.Slice.putBytes middle.data.memory 0 (input assertion).bytes })
          (.completed (input assertion).observation) := by
  rw [artifact_code]
  have actual := conditional_emitted_observes_iff [] width (immediate assertion)
    0 (input assertion) (.op .JUMPDEST :: suffix) [] s tail (input_fits assertion) capacity
  simpa only [List.append_nil, ← packet, List.nil_append, List.length_append,
    Instr.length_encode, Instr.size, width, List.length_nil, Nat.zero_add] using actual

#print axioms entry
#print axioms observes_iff
#print axioms false_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment
