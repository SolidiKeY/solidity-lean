import Solidity.Backend.Passes.Bytes.FullMachine.SymbolicCheck

/-! Static scalar-prefix check assembly. The fit proof is a local layout contract;
concrete clients discharge it. This is not the full accepted-domain Producer. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.ScalarCheck

def post (assertion : Bool) (suffix : Program) : List (Item Nat Empty) :=
  (Failure.emit 0 (CheckFragment.input assertion)).map Item.instr ++
    .tag 0 :: suffix.map Item.instr

theorem items_split (pre : Program) (assertion : Bool) (suffix : Program) :
    pre.map Item.instr ++ .pushTag 0 :: .instr (.op .JUMPI) :: post assertion suffix =
      SymbolicCheck.items pre assertion suffix := by
  simp only [post, SymbolicCheck.items, SymbolicCheck.front, List.append_assoc,
    List.cons_append, List.nil_append]

def artifact (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32) : Assembled Empty :=
  (assemble 0 LabelExec.emptyLink (SymbolicCheck.items pre assertion suffix)).get
    (SymbolicCheck.assembly_exists pre assertion suffix fits)

theorem assembly (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32) :
    assemble 0 LabelExec.emptyLink (SymbolicCheck.items pre assertion suffix) =
      some (artifact pre assertion suffix fits) := (Option.some_get _).symm

/-- Existing literal artifacts are exactly the specialization of this construction. -/
theorem literal_compatible (condition assertion : Bool) (suffix : Program) :
    artifact (SymbolicCheck.conditionCode condition) assertion suffix
      (SymbolicCheck.condition_fits condition assertion) =
      SymbolicCheck.artifact condition assertion suffix := rfl

def width (pre : Program) (assertion : Bool) (suffix : Program) : Fin 33 :=
  asmWidths 0 (SymbolicCheck.items pre assertion suffix) 0

def immediate (pre : Program) (assertion : Bool) (suffix : Program) :
    Vector UInt8 (width pre assertion suffix) :=
  LabelExec.labelImm (SymbolicCheck.items pre assertion suffix) 0

/-- Existing label resolution supplies exact bytes and the actual scanner-valid target. -/
theorem layout (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32) :
    encode (artifact pre assertion suffix fits).code =
      LabelExec.branchCode (encode pre) (width pre assertion suffix)
        (immediate pre assertion suffix) .JUMPI
        (encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix)) ∧
    validJumpdest (encode (artifact pre assertion suffix fits).code)
      (Scalar.immediate (immediate pre assertion suffix).toList).toNat = true := by
  have actual : assemble 0 LabelExec.emptyLink
      (pre.map Item.instr ++ .pushTag 0 :: .instr (.op .JUMPI) :: post assertion suffix) =
      some (artifact pre assertion suffix fits) := by
    rw [items_split]; exact assembly pre assertion suffix fits
  obtain ⟨_, _, bytes, _, valid⟩ :=
    LabelExec.resolved_layout (pre.map Item.instr) (post assertion suffix) 0 .JUMPI _ actual
  rw [items_split] at bytes valid
  rw [Selection.ExecutionTrace.emit_instructions] at bytes
  have emitted : LabelExec.emitPrefix (SymbolicCheck.items pre assertion suffix)
      (post assertion suffix) = Failure.emit 0 (CheckFragment.input assertion) ++
        .op .JUMPDEST :: suffix := by
    rw [post, Selection.ExecutionTrace.emit_append, Selection.ExecutionTrace.emit_instructions]
    change Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST ::
      LabelExec.emitPrefix (SymbolicCheck.items pre assertion suffix) (suffix.map Item.instr) = _
    rw [Selection.ExecutionTrace.emit_instructions]
  rw [emitted] at bytes
  exact ⟨bytes, valid⟩

#print axioms assembly
#print axioms literal_compatible
#print axioms layout
end Solidity.Backend.Passes.Bytes.FullMachine.V2.ScalarCheck
