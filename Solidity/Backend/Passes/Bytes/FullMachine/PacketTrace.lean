import Solidity.Backend.Passes.Bytes.FullMachine.V1Trace
import Solidity.Backend.LabelExec.Packets
import Solidity.Backend.Passes.Bytes.FullMachine.ObservationPrefix

/-! Checked full-state transport of the existing fetched PUSH/JUMPI packet.
Capacity and taken-target validity are local component obligations, not added
compiler-domain premises. Untaken targets are deliberately unrestricted. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

private theorem jumpi_safe (pre : List UInt8) (width : Fin 33)
    (imm : Vector UInt8 width) (post : List UInt8) (condition : Scalar.Word)
    (tail : Scalar.Stack) (finish : Nat) (capacity : tail.length + 2 ≤ 1024)
    (actual : LabelExec.advance 2 (LabelExec.branchCode pre width imm .JUMPI post)
      ⟨pre.length, condition :: tail⟩ = some ⟨finish, tail⟩) :
    Selection.ExecutionTrace.Safe (LabelExec.branchCode pre width imm .JUMPI post)
      2 ⟨pre.length, condition :: tail⟩ ⟨finish, tail⟩ := by
  refine ⟨actual, ?_⟩
  intro k within
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases_k with rfl | rfl | rfl
  · exact ⟨_, rfl, by simpa only [List.length_cons] using (by omega : tail.length + 1 ≤ 1024)⟩
  · refine ⟨⟨pre.length + (Instr.push width imm).size,
      Scalar.immediate imm.toList :: condition :: tail⟩, ?_, ?_⟩
    · simpa only [LabelExec.advance, LabelExec.branchCode, Option.bind_some] using
        congrArg (fun result : Option LabelExec.State => result.bind (LabelExec.advance 0
          (LabelExec.branchCode pre width imm .JUMPI post)))
          (LabelExec.push_prefix pre width imm ((Instr.op .JUMPI).encode ++ post)
            (condition :: tail))
    · simpa only [List.length_cons] using capacity
  · exact ⟨_, actual, by change tail.length ≤ 1024; omega⟩

/-- Two actual instructions consume the condition and destination. No support
or successful execution is assumed: both come from the existing packet theorem. -/
theorem checked_jumpi_packet (pre : List UInt8) (width : Fin 33)
    (imm : Vector UInt8 width) (post : List UInt8) (condition : Scalar.Word)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024)
    (target : condition == 0 ∨
      validJumpdest (LabelExec.branchCode pre width imm .JUMPI post)
        (Scalar.immediate imm.toList).toNat = true) :
    checkedAdvance 2 (LabelExec.branchCode pre width imm .JUMPI post)
      (s.withControl ⟨pre.length, condition :: tail⟩) =
      some (s.withControl ⟨if condition == 0 then
        pre.length + (Instr.push width imm).size + 1
        else (Scalar.immediate imm.toList).toNat, tail⟩, none) := by
  have actual : LabelExec.advance 2 (LabelExec.branchCode pre width imm .JUMPI post)
      ⟨pre.length, condition :: tail⟩ = some ⟨if condition == 0 then
        pre.length + (Instr.push width imm).size + 1
        else (Scalar.immediate imm.toList).toNat, tail⟩ := by
    rw [LabelExec.jumpi_packet]
    by_cases zero : condition == 0
    · simp only [zero, if_true]
    · have valid := target.resolve_left zero
      simp only [zero, Bool.false_eq_true, if_false, valid, if_true]
  have safe := jumpi_safe pre width imm post condition tail _ capacity actual
  have checked := checkedAdvance_of_safe _ 2
    (s.withControl ⟨pre.length, condition :: tail⟩) _
    (by simpa only [State.control_withControl] using safe)
  simpa only [State.withControl_withControl] using checked

/-- The same actual branch prefix preserves and reflects every observation of
its selected continuation, including later memory/storage changes and failures. -/
theorem jumpi_observes_iff (pre : List UInt8) (width : Fin 33)
    (imm : Vector UInt8 width) (post : List UInt8) (condition : Scalar.Word)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024)
    (target : condition == 0 ∨
      validJumpdest (LabelExec.branchCode pre width imm .JUMPI post)
        (Scalar.immediate imm.toList).toNat = true) (observation : ByteObservation) :
    ObservesBytes (LabelExec.branchCode pre width imm .JUMPI post)
      (s.withControl ⟨pre.length, condition :: tail⟩) observation ↔
    ObservesBytes (LabelExec.branchCode pre width imm .JUMPI post)
      (s.withControl ⟨if condition == 0 then
        pre.length + (Instr.push width imm).size + 1
        else (Scalar.immediate imm.toList).toNat, tail⟩) observation :=
  observesBytes_prefix_iff _ _ _ 2
    (checked_jumpi_packet pre width imm post condition tail s capacity target) observation

#print axioms checked_jumpi_packet
#print axioms jumpi_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
