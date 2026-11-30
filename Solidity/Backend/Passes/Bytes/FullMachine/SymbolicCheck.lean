import Solidity.Backend.Passes.Bytes.FullMachine.CheckFragment
import Solidity.Backend.Scalar.Values

/-! Symbolic check assembly uses the existing assembler and label resolution.
The Boolean literal is static source syntax. No runtime state or desired outcome
is supplied to artifact construction; arbitrary literal continuations are retained. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicCheck

def front (pre : Program) (assertion : Bool) : List (Item Nat Empty) :=
  pre.map Item.instr ++ [.pushTag 0, .instr (.op .JUMPI)] ++
    (Failure.emit 0 (CheckFragment.input assertion)).map Item.instr

def items (pre : Program) (assertion : Bool) (suffix : Program) :
    List (Item Nat Empty) := front pre assertion ++ .tag 0 :: suffix.map Item.instr

theorem tags_eq (pre : Program) (assertion : Bool) (suffix : Program) :
    tags (items pre assertion suffix) = [0] := by
  simp only [items, front, tags, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, Item.tag?]
  rw [← tags, ← tags, ← tags]
  simp only [Selection.tags_instructions, List.nil_append, List.append_nil]

theorem refs_eq (pre : Program) (assertion : Bool) (suffix : Program) :
    refs (items pre assertion suffix) = [0] := by
  simp only [items, front, refs, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, Item.ref?]
  rw [← refs, ← refs, ← refs]
  simp only [Selection.refs_instructions, List.nil_append, List.append_nil]

theorem tag_index (pre : Program) (assertion : Bool) (suffix : Program) :
    tagIndex (items pre assertion suffix) 0 = some (front pre assertion).length := by
  apply tagIndex_unique
  · rw [tags_eq]; simp
  · simp only [items, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]

private theorem literal_size (W : Widths Nat) (code : Program) :
    ((code.map (Item.instr (L := Nat) (Lib := Empty))).map (Item.size W)).sum =
      size code := by
  simp only [List.map_map, Function.comp_def, Item.size, size]

theorem target_offset (pre : Program) (assertion : Bool) (suffix : Program)
    (W : Widths Nat) :
    tagOffset W (items pre assertion suffix) 0 =
      size pre + (W 0).val + 2 + size (Failure.emit 0 (CheckFragment.input assertion)) := by
  rw [tagOffset, tag_index]
  simp only [itemOffset, items, List.take_left, front, List.map_append,
    List.sum_append_nat, literal_size, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Item.size, Instr.size]
  omega

/-- This is a local layout bound, not a new accepted-source premise. -/
theorem assembly_exists (pre : Program) (assertion : Bool) (suffix : Program)
    (fits : size pre + CheckFragment.destination assertion < 256 ^ 32) :
    (assemble 0 LabelExec.emptyLink (items pre assertion suffix)).isSome := by
  apply assemble_isSome
  · rw [tags_eq]; simp
  · intro label member
    rw [refs_eq, List.mem_singleton] at member
    subst label
    rw [tag_index]; rfl
  · intro label member
    rw [refs_eq, List.mem_singleton] at member
    subst label
    rw [target_offset]
    simp only [Nat.zero_add]
    change size pre + 32 + 2 + _ < 256 ^ 32
    unfold CheckFragment.destination at fits
    omega

/-- Existing literal selection is independent of source state and context. -/
def conditionCode (condition : Bool) : Program := Scalar.literal .bool condition

theorem condition_size (condition : Bool) : size (conditionCode condition) = 33 := by
  cases condition <;> rfl

/-- Both payload shapes fit after a literal condition, proved internally. -/
theorem condition_fits (condition assertion : Bool) :
    size (conditionCode condition) + CheckFragment.destination assertion < 256 ^ 32 := by
  rw [condition_size]
  cases assertion <;> decide

def artifact (condition assertion : Bool) (suffix : Program) : Assembled Empty :=
  (assemble 0 LabelExec.emptyLink (items (conditionCode condition) assertion suffix)).get
    (assembly_exists _ _ _ (condition_fits condition assertion))

theorem assembly (condition assertion : Bool) (suffix : Program) :
    assemble 0 LabelExec.emptyLink (items (conditionCode condition) assertion suffix) =
      some (artifact condition assertion suffix) := (Option.some_get _).symm

def width (condition assertion : Bool) (suffix : Program) : Fin 33 :=
  asmWidths 0 (items (conditionCode condition) assertion suffix) 0

def immediate (condition assertion : Bool) (suffix : Program) :
    Vector UInt8 (width condition assertion suffix) :=
  LabelExec.labelImm (items (conditionCode condition) assertion suffix) 0

theorem immediate_value (condition assertion : Bool) (suffix : Program) :
    (Scalar.immediate (immediate condition assertion suffix).toList).toNat =
      33 + (width condition assertion suffix).val + 2 +
        size (Failure.emit 0 (CheckFragment.input assertion)) := by
  have fit : 0 + tagOffset (asmWidths 0 (items (conditionCode condition) assertion suffix))
      (items (conditionCode condition) assertion suffix) 0 <
      256 ^ (width condition assertion suffix).val := by
    apply asmWidths_fit
    · rw [refs_eq]; simp
    · rw [target_offset]
      have bounded := condition_fits condition assertion
      rw [condition_size] at bounded
      simp only [Nat.zero_add, condition_size]
      change 33 + 32 + 2 + _ < 256 ^ 32
      unfold CheckFragment.destination at bounded
      omega
  simp only [Nat.zero_add, width] at fit
  rw [immediate, LabelExec.labelImm, LabelExec.immediate_fit _ _ fit,
    target_offset, condition_size]
  rfl

/-- Exact literal preservation around the actually resolved symbolic PUSH. -/
theorem code (condition assertion : Bool) (suffix : Program) :
    (artifact condition assertion suffix).code = conditionCode condition ++
      [.push (width condition assertion suffix) (immediate condition assertion suffix),
        .op .JUMPI] ++ Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix := by
  rw [(assemble_eq (assembly condition assertion suffix)).2.1]
  simp only [items, front, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, Item.emit, List.map_id', Nat.zero_add]
  rfl

/-- The real assembled operand names a destination accepted by the byte scanner. -/
theorem valid_target (condition assertion : Bool) (suffix : Program) :
    validJumpdest (encode (artifact condition assertion suffix).code)
      (Scalar.immediate (immediate condition assertion suffix).toList).toNat = true := by
  let pre : List (Item Nat Empty) := (conditionCode condition).map Item.instr
  let post : List (Item Nat Empty) :=
    (Failure.emit 0 (CheckFragment.input assertion)).map Item.instr ++
      .tag 0 :: suffix.map Item.instr
  have split : pre ++ .pushTag 0 :: .instr (.op .JUMPI) :: post =
      items (conditionCode condition) assertion suffix := by
    simp only [pre, post, items, front, List.append_assoc, List.cons_append, List.nil_append]
  have actual : assemble 0 LabelExec.emptyLink
      (pre ++ .pushTag 0 :: .instr (.op .JUMPI) :: post) =
      some (artifact condition assertion suffix) := by
    rw [split]; exact assembly condition assertion suffix
  obtain ⟨_, _, _, _, valid⟩ := LabelExec.resolved_layout pre post 0 .JUMPI _ actual
  rw [split] at valid
  exact valid

/-- Exact bytes retain the selected payload and arbitrary continuation. -/
theorem packet (condition assertion : Bool) (suffix : Program) :
    encode (artifact condition assertion suffix).code =
      LabelExec.branchCode (encode (conditionCode condition))
        (width condition assertion suffix) (immediate condition assertion suffix) .JUMPI
        (encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix)) := by
  rw [code]
  simp only [encode_append, encode_cons, encode_nil, LabelExec.branchCode,
    List.append_nil, List.append_assoc]

#print axioms assembly
#print axioms target_offset
#print axioms code
#print axioms valid_target
end Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicCheck
