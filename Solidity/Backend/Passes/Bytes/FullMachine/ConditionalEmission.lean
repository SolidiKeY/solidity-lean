import Solidity.Backend.Passes.Bytes.FullMachine.PacketTrace
import Solidity.Backend.Passes.Bytes.FullMachine.TerminalEmission
import Solidity.Backend.Passes.Bytes.FullMachine.Observation

/-! Conditional terminal composition using the existing jump packet and emitter.
The payload input is a component parameter, not a runtime source-result oracle.
Source-aware selection and the successful continuation remain separate obligations. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- A false condition falls through to the original terminal emitter, even when
its unused jump destination is invalid. Full reached state and payload survive. -/
theorem conditional_emitted_trace (pre : List UInt8) (width : Fin 33)
    (imm : Vector UInt8 width) (a : Nat) (input : Failure.Input) (suffix : Program)
    (after : List UInt8) (s : State) (tail : Scalar.Stack)
    (fits : Failure.Fits a input.bytes) (capacity : tail.length + 2 ≤ 1024) :
    let before := pre ++ ((Instr.push width imm).encode ++ (Instr.op .JUMPI).encode)
    let middle := s.withControl ⟨before.length, tail⟩
    ∃ used, used ≤ (Failure.emit a input ++ suffix).length ∧
      checkedAdvance (2 + (Failure.emit a input ++ suffix).length)
        (LabelExec.branchCode pre width imm .JUMPI
          (encode (Failure.emit a input ++ suffix) ++ after))
        (s.withControl ⟨pre.length, 0 :: tail⟩) =
        some (middle.withData (size ((Failure.emit a input ++ suffix).take used))
          { middle.data with memory := Failure.Slice.putBytes middle.data.memory a input.bytes },
          some (.completed input.observation)) := by
  dsimp only
  let before := pre ++ ((Instr.push width imm).encode ++ (Instr.op .JUMPI).encode)
  let middle := s.withControl ⟨before.length, tail⟩
  have bytes : LabelExec.branchCode pre width imm .JUMPI
      (encode (Failure.emit a input ++ suffix) ++ after) =
      before ++ (encode (Failure.emit a input ++ suffix) ++ after) := by
    simp only [LabelExec.branchCode, before, List.append_assoc]
  have entryRun : checkedAdvance 2 (before ++ (encode (Failure.emit a input ++ suffix) ++ after))
      (s.withControl ⟨pre.length, 0 :: tail⟩) = some (middle, none) := by
    have packet := checked_jumpi_packet pre width imm
      (encode (Failure.emit a input ++ suffix) ++ after) 0 tail s capacity (Or.inl rfl)
    rw [bytes] at packet
    simpa only [middle, before, List.length_append, Instr.length_encode,
      Instr.size, Nat.add_assoc, beq_self_eq_true, if_true] using packet
  obtain ⟨used, bound, actual⟩ := emitted_checked_trace a input suffix before after middle rfl fits
    (by simpa only [middle, State.withControl] using capacity)
  refine ⟨used, bound, ?_⟩
  rw [bytes, checkedAdvance_add, entryRun]
  simpa only [Option.bind_some, resume] using actual

/-- Exact observation agreement for the reached false branch, in both directions;
other finite payloads, divergence and coverage refusal are all excluded. -/
theorem conditional_emitted_observes_iff (pre : List UInt8) (width : Fin 33)
    (imm : Vector UInt8 width) (a : Nat) (input : Failure.Input) (suffix : Program)
    (after : List UInt8) (s : State) (tail : Scalar.Stack)
    (fits : Failure.Fits a input.bytes) (capacity : tail.length + 2 ≤ 1024) :
    let before := pre ++ ((Instr.push width imm).encode ++ (Instr.op .JUMPI).encode)
    let middle := s.withControl ⟨before.length, tail⟩
    ∃ used, used ≤ (Failure.emit a input ++ suffix).length ∧
      ∀ observation, ObservesBytes
        (LabelExec.branchCode pre width imm .JUMPI
          (encode (Failure.emit a input ++ suffix) ++ after))
        (s.withControl ⟨pre.length, 0 :: tail⟩) observation ↔
        observation = .finite
          (middle.withData (size ((Failure.emit a input ++ suffix).take used))
            { middle.data with memory := Failure.Slice.putBytes middle.data.memory a input.bytes })
          (.completed input.observation) := by
  obtain ⟨used, bound, actual⟩ :=
    conditional_emitted_trace pre width imm a input suffix after s tail fits capacity
  refine ⟨used, bound, fun observation => ⟨?_, ?_⟩⟩
  · intro observed
    exact observesBytes_unique _ _ _ _ observed ⟨_, actual⟩
  · rintro rfl
    exact ⟨_, actual⟩

#print axioms conditional_emitted_trace
#print axioms conditional_emitted_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
