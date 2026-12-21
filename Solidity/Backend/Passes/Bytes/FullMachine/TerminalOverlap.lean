import Solidity.Backend.Passes.Bytes.FullMachine.Overlap
import Solidity.Backend.Passes.Bytes.FullMachine.Coverage

/-! Exact overlap with the independently defined terminal slice. The slice's
successful steps derive their support; unsupported suffixes after a halt need
not satisfy any family condition. No transaction rollback is asserted. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

theorem pushed_immediate (bs : List UInt8) :
    BitVec.ofFin (Failure.Slice.pushed bs) = Scalar.immediate bs := rfl

/-- Equality includes underflow and the complete reached data. -/
theorem effect_push_terminal (code : List UInt8) (width : Fin 33)
    (imm : Vector UInt8 width.val) (s : State) :
    effect code (.push width imm) s = terminalEffect (.push width imm) s := by
  rw [effect_crypto code (.push width imm) s rfl]
  cases s with
  | mk pc data storage frame =>
    cases data with
    | mk stack memory =>
      simp only [memoryStep, liftData, transport, Environment.LoadV2.step,
        Environment.sliceStep, Environment.cryptoStep, NumericSlice.toEnvironment,
        NumericSlice.ofEnvironment, terminalEffect, terminalStep, transportTerminal,
        NumericSlice.toFailure, NumericSlice.ofFailure, Failure.Slice.step,
        Option.map_some, List.map_cons, List.map_map, Function.comp_def,
        encode_immediate, encode_environmentWord, pushed_immediate,
        BitVec.ofFin_toFin, List.map_id']

theorem effect_mstore8_terminal (code : List UInt8) (s : State) :
    effect code (.op .MSTORE8) s = terminalEffect (.op .MSTORE8) s := by
  cases s with
  | mk pc data storage frame =>
    cases data with
    | mk stack memory =>
      cases stack with
      | nil => rfl
      | cons a stack =>
        cases stack with
        | nil => rfl
        | cons v tail =>
          simp only [effect, component, memoryStep, liftData, transport,
            Environment.LoadV2.step, Environment.sliceStep, Environment.dataStep,
            NumericSlice.toEnvironment, NumericSlice.ofEnvironment, terminalEffect,
            terminalStep, transportTerminal, NumericSlice.toFailure, NumericSlice.ofFailure,
            Failure.Slice.step, Option.map_some, List.map_cons, List.map_map,
            Function.comp_def, environmentWord_nat, encode_environmentWord,
            BitVec.ofFin_toFin, List.map_id']
          rfl

/-- Successful independent slice execution itself identifies the overlap. -/
theorem effect_of_terminal_step (code : List UInt8) (i : Instr) (s : State)
    (t : NumericSlice) (outcome : Option Roadmap.Outcome)
    (actual : Failure.Slice.step i s.data.toFailure = some (t.toFailure, outcome)) :
    effect code i s = some (s.withData i.size t, outcome) := by
  have same : effect code i s = terminalEffect i s := by
    cases i with
    | push width imm => exact effect_push_terminal code width imm s
    | op opcode =>
      cases opcode <;> first
        | exact effect_mstore8_terminal code s
        | rfl
        | cases actual
  rw [same]
  simp only [terminalEffect, (terminal_step_iff i s.data t outcome).mpr actual,
    Option.map_some]

theorem terminal_step_supported (i : Instr) (s t : Failure.Slice.Machine)
    (outcome : Option Roadmap.Outcome) (actual : Failure.Slice.step i s = some (t, outcome)) :
    supported i = true ∧ i ≠ .op .STOP := by
  cases i with
  | push width imm => exact ⟨rfl, by intro h; cases h⟩
  | op opcode =>
    cases opcode
    case STOP => cases actual
    all_goals first | exact ⟨rfl, by intro h; cases h⟩ | cases actual

/-- Reached capacity conditions are exactly the original checked-slice boundary. -/
theorem checkedStep_of_terminal (code : List UInt8) (i : Instr) (rest : List UInt8)
    (s : State) (t : NumericSlice) (outcome : Option Roadmap.Outcome)
    (fetch : Creation.fetch (code.drop s.pc) = some (i, rest))
    (actual : Failure.Slice.step i s.data.toFailure = some (t.toFailure, outcome))
    (pre : s.data.stack.length ≤ 1024) (post : t.stack.length ≤ 1024) :
    checkedStep code s = some (s.withData i.size t, outcome.map Exit.completed) := by
  obtain ⟨support, nonstop⟩ := terminal_step_supported i _ _ outcome actual
  have inside : s.pc < code.length := by
    by_cases inside : s.pc < code.length
    · exact inside
    have empty : code.drop s.pc = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [empty] at fetch
    cases fetch
  rw [checkedStep_fetch code s i rest inside fetch]
  exact checkedEffect_of_effect code i s (s.withData i.size t) outcome support nonstop pre post
    (effect_of_terminal_step code i s t outcome actual)

#print axioms terminal_step_supported
#print axioms checkedStep_of_terminal

#print axioms pushed_immediate
#print axioms effect_push_terminal
#print axioms effect_mstore8_terminal
#print axioms effect_of_terminal_step

end Solidity.Backend.Passes.Bytes.FullMachine.V2
