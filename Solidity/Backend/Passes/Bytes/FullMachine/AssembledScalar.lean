import Solidity.Backend.Passes.Bytes.FullMachine.V1Trace
import Solidity.Backend.Passes.Bytes.FullMachine.ObservationPrefix

/-! Full-state transport of existing scalar execution through actual assembly.
Assembly, scalar execution and capacity are local composition hypotheses, not
new compiler-domain premises or a replacement producer certificate. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Existing placed scalar execution preserves all non-control machine fields. -/
theorem checked_placed_scalar (before after : List (Item Nat Empty)) (code : Program)
    (out : Assembled Empty)
    (assembly : assemble 0 LabelExec.emptyLink (before ++ code.map Item.instr ++ after) = some out)
    (input output : Scalar.Stack) (actual : Scalar.run code input = some output)
    (capacity : Scalar.stackBound code (input.length : Int) = true) (s : State) :
    let pc := size (LabelExec.emitPrefix (before ++ code.map Item.instr ++ after) before)
    checkedAdvance code.length (encode out.code) (s.withControl ⟨pc, input⟩) =
      some (s.withControl ⟨pc + size code, output⟩, none) := by
  have safe := Selection.ExecutionTrace.placed_scalar before after code out assembly
    input output actual capacity
  rw [Selection.ExecutionTrace.emit_append,
    Selection.ExecutionTrace.emit_instructions, Selection.ExecutionTrace.size_append] at safe
  have checked := checkedAdvance_of_safe _ _
    (s.withControl ⟨size (LabelExec.emitPrefix (before ++ code.map Item.instr ++ after) before), input⟩)
    _ (by simpa only [State.control_withControl] using safe)
  simpa only [State.withControl_withControl] using checked

/-- Preserve and reflect every observation after the assembled scalar block. -/
theorem placed_scalar_observes_iff (before after : List (Item Nat Empty)) (code : Program)
    (out : Assembled Empty)
    (assembly : assemble 0 LabelExec.emptyLink (before ++ code.map Item.instr ++ after) = some out)
    (input output : Scalar.Stack) (actual : Scalar.run code input = some output)
    (capacity : Scalar.stackBound code (input.length : Int) = true) (s : State)
    (observation : ByteObservation) :
    let pc := size (LabelExec.emitPrefix (before ++ code.map Item.instr ++ after) before)
    ObservesBytes (encode out.code) (s.withControl ⟨pc, input⟩) observation ↔
    ObservesBytes (encode out.code) (s.withControl ⟨pc + size code, output⟩) observation :=
  observesBytes_prefix_iff _ _ _ code.length
    (checked_placed_scalar before after code out assembly input output actual capacity s) observation

/-- A scalar prefix starts at byte zero regardless of the following labelled items. -/
theorem checked_scalar_prefix (code : Program) (after : List (Item Nat Empty))
    (out : Assembled Empty)
    (assembly : assemble 0 LabelExec.emptyLink (code.map Item.instr ++ after) = some out)
    (input output : Scalar.Stack) (actual : Scalar.run code input = some output)
    (capacity : Scalar.stackBound code (input.length : Int) = true) (s : State) :
    checkedAdvance code.length (encode out.code) (s.withControl ⟨0, input⟩) =
      some (s.withControl ⟨size code, output⟩, none) := by
  have run := checked_placed_scalar [] after code out (by simpa using assembly)
    input output actual capacity s
  simpa only [LabelExec.emitPrefix, List.map_nil, size, List.sum_nil, Nat.zero_add] using run

#print axioms checked_placed_scalar
#print axioms placed_scalar_observes_iff
#print axioms checked_scalar_prefix
end Solidity.Backend.Passes.Bytes.FullMachine.V2
