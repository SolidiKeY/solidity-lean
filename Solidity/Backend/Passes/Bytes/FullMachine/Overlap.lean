import Solidity.Backend.Passes.Bytes.FullMachine.WordOverlap
import Solidity.Backend.Passes.Bytes.FullMachine.Effect
import Solidity.Backend.Passes.Bytes.Stage

/-! Exact overlap of the existing byte-memory and scalar instruction semantics.
The intersection is derived from their existing instruction-family predicates. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine

/-- Both successful results and refusals agree, with the entire memory retained. -/
theorem memory_scalar_overlap (frame : Environment.Frame) (i : Instr) (s : NumericSlice)
    (crypto : Environment.cryptoInstruction i = true)
    (scalar : (LabelExec.arity i).isSome = true) :
    transport (Environment.LoadV2.step frame i) s =
      (Scalar.step i s.stack).map (fun stack => { s with stack := stack }) := by
  cases i with
  | push width imm =>
      cases s
      simp only [transport, Environment.LoadV2.step, Environment.sliceStep,
        Environment.cryptoStep, NumericSlice.toEnvironment, NumericSlice.ofEnvironment,
        Scalar.step, Option.map_some, List.map_cons, List.map_map, Function.comp_def,
        encode_environmentWord, encode_immediate, List.map_id']
  | op opcode =>
      cases opcode <;> cases crypto
      all_goals cases scalar
      all_goals
        cases s with
        | mk stack memory =>
            cases stack with
            | nil => rfl
            | cons a stack =>
                cases stack with
                | nil => rfl
                | cons b tail =>
                    simp only [transport, Environment.LoadV2.step, Environment.sliceStep,
                      Environment.cryptoStep, NumericSlice.toEnvironment, NumericSlice.ofEnvironment,
                      Scalar.step, Scalar.numericStep, Scalar.unary, Scalar.binary,
                      Scalar.applyBinary, Option.map_some, List.map_cons, List.map_map,
                      Function.comp_def, environmentWord_nat, encode_environmentWord,
                      encode_sub, encode_shl_guarded, encode_shr_guarded, List.map_id']

namespace V2

/-- The overlapping component updates exactly the same full-state coordinates. -/
theorem memoryStep_control (code : List UInt8) (i : Instr) (s : State)
    (crypto : Environment.cryptoInstruction i = true)
    (scalar : (LabelExec.arity i).isSome = true) :
    memoryStep i s = liftControl (LabelExec.effect code i) s := by
  rw [memoryStep, liftData, memory_scalar_overlap s.frame i s.data crypto scalar]
  unfold liftControl State.control
  rw [Bytes.effect_of_arity code i s.pc s.data.stack scalar]
  simp only [Option.map_map, Function.comp_def, State.withData, State.withControl]

theorem effect_crypto (code : List UInt8) (i : Instr) (s : State)
    (crypto : Environment.cryptoInstruction i = true) :
    effect code i s = (memoryStep i s).map (fun t => (t, none)) := by
  cases i with
  | push width imm =>
      exact congrArg (Option.map (fun t => (t, none)))
        (memoryStep_control code (.push width imm) s rfl rfl).symm
  | op opcode =>
      cases opcode <;> cases crypto
      all_goals first
      | rfl
      | exact congrArg (Option.map (fun t => (t, none))) (memoryStep_control code _ s rfl rfl).symm

#print axioms memoryStep_control
#print axioms effect_crypto

end V2

#print axioms memory_scalar_overlap

end Solidity.Backend.Passes.Bytes.FullMachine
