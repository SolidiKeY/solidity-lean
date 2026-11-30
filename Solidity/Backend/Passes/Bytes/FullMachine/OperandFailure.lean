import Solidity.Backend.Passes.Bytes.FullMachine.Effect
import Solidity.Backend.Passes.Bytes.FullMachine.ScalarFailure

/-! Operand requirements describe failure of existing evaluators; they add no
execution rules. Unsupported instructions require a separate support premise. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Static input count, reusing the scalar arity table on its entire domain. -/
def operands : Instr → Nat
  | .op .MLOAD | .op .BALANCE | .op .SLOAD | .op .JUMP => 1
  | .op .MSTORE | .op .MSTORE8 | .op .KECCAK256 | .op .SSTORE |
    .op .RETURN | .op .REVERT | .op .JUMPI => 2
  | .op .ADDRESS | .op .CALLER | .op .CALLVALUE | .op .TIMESTAMP |
    .op .SELFBALANCE | .op .JUMPDEST | .op .STOP => 0
  | i => ((LabelExec.arity i).map Prod.fst).getD 0

theorem operands_of_arity (i : Instr) (a b : Nat)
    (row : LabelExec.arity i = some (a, b)) : operands i = a := by
  cases i with
  | push width imm => cases row; rfl
  | op opcode => cases opcode <;> cases row <;> rfl

/-- The memory/hash/environment component fails exactly on operand underflow. -/
theorem memory_failure_iff (i : Instr) (s : State) (kind : component i = .memory) :
    memoryStep i s = none ↔ s.data.stack.length < operands i := by
  rw [memoryStep, liftData_none_iff, transport_none_iff]
  cases i with
  | push width imm => cases kind
  | op opcode =>
      cases opcode <;> cases kind
      all_goals
        cases s with
        | mk pc data store frame =>
            cases data with
            | mk stack memory =>
                cases stack with
                | nil =>
                    simp [NumericSlice.toEnvironment, Environment.LoadV2.step,
                      Environment.sliceStep, Environment.step, Environment.cryptoStep,
                      Environment.dataStep, operands]
                | cons a stack =>
                    cases stack <;>
                      simp [NumericSlice.toEnvironment, Environment.LoadV2.step,
                        Environment.sliceStep, Environment.step, Environment.cryptoStep,
                        Environment.dataStep, operands]

/-- SLOAD/SSTORE keep their existing stack protocol and storage implementation. -/
theorem storage_failure_iff (i : Instr) (s : State) (kind : component i = .storage) :
    storageEffect i s = none ↔ s.data.stack.length < operands i := by
  rw [storageEffect, Option.map_eq_none_iff]
  cases i with
  | push width imm => cases kind
  | op opcode =>
      cases opcode <;> cases kind
      all_goals
        cases stack : s.data.stack with
        | nil => simp [storageStep, stack, operands]
        | cons a tail =>
            cases tail with
            | nil => simp [storageStep, stack, operands]
            | cons b tail => simp [storageStep, stack, operands]

/-- Complete RETURN/REVERT payload computation fails only for missing operands. -/
theorem terminal_failure_iff (i : Instr) (s : State) (kind : component i = .terminal) :
    terminalEffect i s = none ↔ s.data.stack.length < operands i := by
  rw [terminalEffect, Option.map_eq_none_iff, terminalStep, transportTerminal_none_iff]
  cases i with
  | push width imm => cases kind
  | op opcode =>
      cases opcode <;> cases kind
      all_goals
        cases s with
        | mk pc data store frame =>
            cases data with
            | mk stack memory =>
                cases stack with
                | nil => simp [NumericSlice.toFailure, Failure.Slice.step, operands]
                | cons a tail =>
                    cases tail <;> simp [NumericSlice.toFailure, Failure.Slice.step, operands]

/-- Scalar-family refusal is the same underflow, after full-state transport. -/
theorem scalar_effect_failure_iff (code : List UInt8) (i : Instr) (s : State)
    (a b : Nat) (row : LabelExec.arity i = some (a, b)) :
    effect code i s = none ↔ s.data.stack.length < operands i := by
  have hasRow : (LabelExec.arity i).isSome = true := by rw [row]; rfl
  rw [effect, component_of_arity i hasRow, Option.map_eq_none_iff, liftControl_none_iff]
  unfold State.control
  rw [Bytes.effect_of_arity code i s.pc s.data.stack hasRow, Option.map_eq_none_iff,
    scalar_failure_iff i a b s.data.stack row, operands_of_arity i a b row]

#print axioms operands_of_arity
#print axioms memory_failure_iff
#print axioms storage_failure_iff
#print axioms terminal_failure_iff
#print axioms scalar_effect_failure_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
