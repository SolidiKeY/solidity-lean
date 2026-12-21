import Solidity.Backend.Passes.Bytes.FullMachine.Observation
import Solidity.Backend.Selection.Composition

/-! Actual assembly for literal opcode programs, reusing the existing assembler
existence theorem. This constructs an artifact without a semantic certificate;
selection, relocation and source agreement are separate obligations. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Assemble literal instructions; no symbolic relocation is introduced here. -/
def literalArtifact (code : Program) : Assembled Empty :=
  (assemble 0 LabelExec.emptyLink
    (code.map (Item.instr (L := Nat) (Lib := Empty)))).get
      (Selection.scalar_assembly code)

/-- The artifact comes from the actual assembler, without a caller premise. -/
theorem literalArtifact_assembly (code : Program) :
    assemble 0 LabelExec.emptyLink (code.map (Item.instr (L := Nat) (Lib := Empty))) =
      some (literalArtifact code) := (Option.some_get _).symm

/-- Literal assembly retains every opcode and operand, including unsupported ones. -/
theorem literalArtifact_code (code : Program) : (literalArtifact code).code = code := by
  have emitted : (literalArtifact code).code =
      LabelExec.emitPrefix (code.map Item.instr) (code.map Item.instr) :=
    (assemble_eq (literalArtifact_assembly code)).2.1
  exact emitted.trans (Selection.ExecutionTrace.emit_instructions _ _)

/-- An artifact with the empty library type has no unresolved library reference. -/
theorem literalArtifact_linkRefs (code : Program) :
    (literalArtifact code).linkRefs = [] := by
  cases h : (literalArtifact code).linkRefs with
  | nil => rfl
  | cons entry rest => exact nomatch entry.2

/-- Every full-state observation is preserved in both directions by assembly. -/
theorem literalArtifact_observes_iff (code : Program) (initial : State)
    (observation : ByteObservation) :
    ObservesBytes (encode (literalArtifact code).code) initial observation ↔
      ObservesBytes (encode code) initial observation := by
  rw [literalArtifact_code]

#print axioms literalArtifact_assembly
#print axioms literalArtifact_code
#print axioms literalArtifact_linkRefs
#print axioms literalArtifact_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
