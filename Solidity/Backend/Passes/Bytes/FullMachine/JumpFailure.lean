import Solidity.Backend.Passes.Bytes.FullMachine.OperandFailure
import Solidity.Backend.Passes.Bytes.FullMachine.Coverage

/-! Exact invalid-jump and underflow causes of supported raw effect failure. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Destination rejection is tested only for a jump that is actually taken. -/
def invalidJump (code : List UInt8) : Instr → Scalar.Stack → Bool
  | .op .JUMP, target :: _ => !validJumpdest code target.toNat
  | .op .JUMPI, target :: condition :: _ =>
      !(condition == 0) && !validJumpdest code target.toNat
  | _, _ => false

theorem invalidJump_noncontrol (code : List UInt8) (i : Instr) (stack : Scalar.Stack)
    (kind : component i ≠ .control) : invalidJump code i stack = false := by
  cases i with
  | push width imm => rfl
  | op opcode => cases opcode <;> first | rfl | exact (kind rfl).elim

theorem invalidJump_of_arity (code : List UInt8) (i : Instr) (stack : Scalar.Stack)
    (a b : Nat) (row : LabelExec.arity i = some (a, b)) : invalidJump code i stack = false := by
  cases i with
  | push width imm => rfl
  | op opcode => cases opcode <;> first | rfl | cases row

private theorem control_noarity (i : Instr) (kind : component i = .control)
    (row : LabelExec.arity i = none) (support : supported i = true) (nonstop : i ≠ .op .STOP) :
    i = .op .JUMP ∨ i = .op .JUMPI ∨ i = .op .JUMPDEST := by
  cases i with
  | push width imm => cases row
  | op opcode => cases opcode <;> simp_all [supported]

/-- Untaken JUMPI never faults merely because its unused destination is invalid. -/
theorem jump_failure_iff (code : List UInt8) (i : Instr) (s : State)
    (jump : i = .op .JUMP ∨ i = .op .JUMPI ∨ i = .op .JUMPDEST) :
    effect code i s = none ↔
      s.data.stack.length < operands i ∨ invalidJump code i s.data.stack = true := by
  rcases s with ⟨pc, ⟨stack, memory⟩, store, frame⟩
  rcases jump with rfl | rfl | rfl <;>
    simp only [effect, component, Option.map_eq_none_iff, liftControl_none_iff, State.control]
  · cases stack with
    | nil => simp [LabelExec.effect, operands, invalidJump, Scalar.step, Scalar.numericStep,
        Scalar.unary, Scalar.binary, Scalar.ternary]
    | cons target tail =>
        cases valid : validJumpdest code target.toNat <;>
          simp [LabelExec.effect, operands, invalidJump, valid]
  · cases stack with
    | nil => simp [LabelExec.effect, operands, invalidJump, Scalar.step, Scalar.numericStep,
        Scalar.unary, Scalar.binary, Scalar.ternary]
    | cons target tail =>
        cases tail with
        | nil => simp [LabelExec.effect, operands, invalidJump, Scalar.step, Scalar.numericStep,
            Scalar.unary, Scalar.binary, Scalar.ternary]
        | cons condition tail =>
            cases zero : condition == 0 <;> cases valid : validJumpdest code target.toNat <;>
              simp_all [LabelExec.effect, operands, invalidJump] <;> omega
  · simp [LabelExec.effect, operands, invalidJump]

/-- Complete raw failure classification on the approved supported non-STOP family. -/
theorem effect_failure_iff (code : List UInt8) (i : Instr) (s : State)
    (support : supported i = true) (nonstop : i ≠ .op .STOP) :
    effect code i s = none ↔
      s.data.stack.length < operands i ∨ invalidJump code i s.data.stack = true := by
  cases kind : component i with
  | control =>
      cases row : LabelExec.arity i with
      | none => exact jump_failure_iff code i s (control_noarity i kind row support nonstop)
      | some counts =>
          obtain ⟨a, b⟩ := counts
          rw [scalar_effect_failure_iff code i s a b row,
            invalidJump_of_arity code i s.data.stack a b row]
          simp
  | memory =>
      rw [effect, kind, Option.map_eq_none_iff, memory_failure_iff i s kind,
        invalidJump_noncontrol code i s.data.stack (by simp [kind])]
      simp
  | storage =>
      rw [effect, kind, Option.map_eq_none_iff, storage_failure_iff i s kind,
        invalidJump_noncontrol code i s.data.stack (by simp [kind])]
      simp
  | terminal =>
      rw [effect, kind, terminal_failure_iff i s kind,
        invalidJump_noncontrol code i s.data.stack (by simp [kind])]
      simp

/-- Checked faults are exactly capacity violations, underflow or taken bad jumps. -/
theorem checked_fault_causes (code : List UInt8) (i : Instr) (s : State)
    (support : supported i = true) (nonstop : i ≠ .op .STOP) :
    checkedEffect code i s = some (s, some .fault) ↔
      ¬ s.data.stack.length ≤ 1024 ∨
      (s.data.stack.length < operands i ∨ invalidJump code i s.data.stack = true) ∨
      ∃ t outcome, effect code i s = some (t, outcome) ∧ ¬ t.data.stack.length ≤ 1024 := by
  rw [checkedEffect_fault_iff code i s support nonstop, effect_failure_iff code i s support nonstop]

#print axioms invalidJump_noncontrol
#print axioms invalidJump_of_arity
#print axioms jump_failure_iff
#print axioms effect_failure_iff
#print axioms checked_fault_causes

end Solidity.Backend.Passes.Bytes.FullMachine.V2
