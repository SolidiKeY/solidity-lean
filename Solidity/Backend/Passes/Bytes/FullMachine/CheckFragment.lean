import Solidity.Backend.Passes.Bytes.FullMachine.Artifact
import Solidity.Backend.Failure.Correct

/-! A static require/assert failure fragment built from the existing emitter.
The tag selects payload syntax before execution; it is not the runtime condition.
This is a base-zero component, not the full typed-source producer. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment

def input (assertion : Bool) : Failure.Input :=
  if assertion then .panic ⟨1, by decide⟩ else .empty

theorem input_length (assertion : Bool) :
    (input assertion).bytes.length = if assertion then 36 else 0 := by
  cases assertion with
  | false => rfl
  | true => exact Failure.panic_length ⟨1, by decide⟩

/-- Scratch zero fits both statically selected payloads, without a caller bound. -/
theorem input_fits (assertion : Bool) : Failure.Fits 0 (input assertion).bytes := by
  simp only [Failure.Fits, input_length]
  cases assertion <;> decide

private theorem writes_size (a : Nat) (bs : List UInt8) :
    size (Failure.writes a bs) = 36 * bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    rw [Failure.writes, Selection.ExecutionTrace.size_append, ih]
    simp only [size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Failure.pushByte, Failure.pushNat, Instr.size, List.length_cons]
    omega

private theorem emit_size (a : Nat) (i : Failure.Input) :
    size (Failure.emit a i) = 36 * i.bytes.length + 67 := by
  rw [Failure.emit, Selection.ExecutionTrace.size_append, writes_size]
  simp only [size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Failure.pushNat, Instr.size]
  omega

def destination (assertion : Bool) : Nat := 34 + size (Failure.emit 0 (input assertion))

theorem destination_fits (assertion : Bool) : destination assertion < Failure.wordLimit := by
  rw [destination, emit_size, input_length]
  cases assertion <;> decide

def width : Fin 33 := ⟨32, by decide⟩
def immediate (assertion : Bool) : Vector UInt8 width := toBytesBE 32 (destination assertion)

/-- The caller supplies only a continuation; target validity is proved below. -/
def program (assertion : Bool) (suffix : Program) : Program :=
  .push width (immediate assertion) :: .op .JUMPI ::
    (Failure.emit 0 (input assertion) ++ (.op .JUMPDEST :: suffix))

def artifact (assertion : Bool) (suffix : Program) : Assembled Empty :=
  literalArtifact (program assertion suffix)

theorem artifact_code (assertion : Bool) (suffix : Program) :
    (artifact assertion suffix).code = program assertion suffix := literalArtifact_code _

theorem assembly (assertion : Bool) (suffix : Program) :
    assemble 0 LabelExec.emptyLink
      ((program assertion suffix).map (Item.instr (L := Nat) (Lib := Empty))) =
      some (artifact assertion suffix) := literalArtifact_assembly _

theorem immediate_value (assertion : Bool) :
    (Scalar.immediate (immediate assertion).toList).toNat = destination assertion :=
  LabelExec.immediate_fit width (destination assertion) (destination_fits assertion)

theorem destination_offset (assertion : Bool) (suffix : Program) :
    offset (program assertion suffix) ((Failure.emit 0 (input assertion)).length + 2) =
      destination assertion := by
  have lastOffset : offset (Failure.emit 0 (input assertion) ++ (.op .JUMPDEST :: suffix))
      (Failure.emit 0 (input assertion)).length = size (Failure.emit 0 (input assertion)) := by
    simpa only [Nat.add_zero, offset, List.take_zero, size, List.map_nil, List.sum_nil]
      using offset_append (Failure.emit 0 (input assertion)) (.op .JUMPDEST :: suffix) 0
  simp only [program, offset_cons_succ, lastOffset, Instr.size, width, destination]
  omega

theorem valid_destination (assertion : Bool) (suffix : Program) :
    validJumpdest (encode (program assertion suffix)) (destination assertion) = true := by
  apply (validJumpdest_encode_iff _ _).mpr
  refine ⟨(Failure.emit 0 (input assertion)).length + 2, ?_, destination_offset assertion suffix⟩
  simp only [program, List.getElem?_cons_succ,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem packet (assertion : Bool) (suffix : Program) :
    encode (program assertion suffix) = LabelExec.branchCode [] width (immediate assertion)
      .JUMPI (encode (Failure.emit 0 (input assertion) ++ (.op .JUMPDEST :: suffix))) := by
  simp only [program, LabelExec.branchCode, encode_cons, List.nil_append]

#print axioms input_fits
#print axioms destination_fits
#print axioms assembly
#print axioms valid_destination

end Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment
