import Solidity.Backend.Passes.Bytes.FullMachine.ProducerEntry
import Solidity.Backend.Passes.Bytes.FullMachine.ExitObservation

/-!
# The produced program's entry run composed with the byte exit observations

UNFROZEN draft for `Solidity.Goals.compilerTotal` (bxa-fm-produced-exit),
composing `ProducerEntry` (M1/M2) with `ExitObservation` (M3/M4).

All results assume the prologue capacity `height + 6 ≤ 1024` of `entry_run`.
* `entry_exit`: from an `Entry` state `s` the prologue reaches `t` at PC 170 with
  `Readback σ t`; observations from `s` are exactly those of the body at its
  offset 170 from `t`, and exit views are their projections at the entry `s`.
* `symbolic_false`, `fragment_false`, `negated`: for ANY static body selecting a
  covered failing check, the produced program's exit views are the exit that the
  CHECK's own source prescribes (nothing links it to the compiled `P`). The check
  is re-run at offset 170 (`placed_false`) under the existing theorems' premises.
* `produced_covered`: the same for `produce`, by `select_scalar`; vacuous.

Obstructions, checked and reported to bxa-full-machine-model-rest (nothing weakened):
* `covered_unselected`: the scalar selection emits no `JUMPI` (`scalar_no_jump`), so
  it selects NO covered check; `produced_covered` is vacuous on master.
* `symbolic_true_faults`: a taken jump has no offset shift. The passing literal
  check as a static body keeps its unshifted target, not a valid destination of
  the produced bytes, and faults where its source succeeds: the passing arms of
  `SymbolicCheck.exit_iff`/`exitAgrees`, `CheckFragment.exit_iff` do NOT relocate.
* `closed_refused`: the fail-closed `INVALID` body is unsupported by the checked
  semantics; its exit view is `refused`, not a fault.

Not covered: the programs the scalar selection does select (`accepted_exit_iff` at
PC 0 is NOT transferred to offset 170 here), every passing check, halting
conditions, returned data, storage, heap and source divergence.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.ProducedExit
open ProducerEntry
open EnvironmentImageLossless (allKeys)

private theorem certificate_no_jump (i : Evm.Instr) (c : Selection.InstructionCertificate i)
    (h : Selection.selectScalar i = some c) : Instr.op .JUMPI ∉ c.code := by
  cases i <;> first | cases h | skip
  case push w =>
    cases w <;> first | cases h | skip
    simp [Selection.literalCertificate, Scalar.pushWord]
  case dup n | swap n =>
    cases n <;> first | cases h | skip
    rename_i k
    by_cases valid : k < 16 <;>
      simp [Selection.selectScalar, Selection.selectNumeric, Selection.selectStack, valid] at h
    subst h
    simp [Selection.dupCertificate, Selection.swapCertificate, Selection.certificateOfStep]
  all_goals decide

/-- The scalar selection emits no conditional jump, for any intrinsic code. -/
theorem scalar_no_jump (ir : List Evm.Instr) (code : Program)
    (selected : Selection.compileScalar ir = some code) : Instr.op .JUMPI ∉ code := by
  induction ir generalizing code with
  | nil => cases selected; exact List.not_mem_nil
  | cons i rest ih =>
    simp only [Selection.compileScalar, Selection.compileWith, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at selected
    obtain ⟨c, first, tailCode, next, rfl⟩ := selected
    exact fun mem => (List.mem_append.mp mem).elim (certificate_no_jump i c first)
      (ih tailCode next)

private theorem last_only (A : Program) (clean : Instr.op .JUMPDEST ∉ A) (n : Nat)
    (differs : size A ≠ n) : validJumpdest (encode (A ++ [.op .JUMPDEST])) n = false := by
  refine Bool.eq_false_iff.mpr fun valid => ?_
  obtain ⟨k, found, place⟩ := (validJumpdest_encode_iff _ _).mp valid
  by_cases inside : k < A.length
  · rw [List.getElem?_append_left inside] at found
    exact clean (List.mem_of_getElem? found)
  · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at found
    have last : k = A.length + 0 := by
      cases gap : k - A.length with
      | zero => omega
      | succ n => rw [gap] at found; cases found
    rw [last, offset_append] at place
    simp only [offset, List.take_zero] at place
    exact differs place

private theorem target_invalid (assertion : Bool) :
    validJumpdest (encode prologue ++ encode (SymbolicCheck.artifact true assertion []).code)
      (SymbolicCheck.target true assertion []) = false := by
  rw [← encode_append, SymbolicCheck.code, ← List.append_assoc]
  have h1 : Instr.op .JUMPDEST ∉ prologue ++ SymbolicCheck.conditionCode true := by decide
  have h3 : Instr.op .JUMPDEST ∉ Failure.emit 0 (CheckFragment.input assertion) := by
    cases assertion <;> decide
  have pro : size prologue = 170 := by rw [← length_encode]; exact width
  refine last_only _ (by simpa [h3] using h1) _ ?_
  rw [Selection.ExecutionTrace.size_append, Selection.ExecutionTrace.size_append,
    Selection.ExecutionTrace.size_append, pro, SymbolicCheck.condition_size,
    SymbolicCheck.target, SymbolicCheck.immediate_value]
  simp only [size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Instr.size]
  omega

private theorem scalar_uncovered (ir : List Evm.Instr) (pre : Program) (w : Fin 33)
    (imm : Vector UInt8 w) (post : Program) (code : Program)
    (selected : Selection.compileScalar ir = some code) :
    encode code ≠ LabelExec.branchCode (encode pre) w imm .JUMPI (encode post) := by
  intro same
  have shape : code = pre ++ .push w imm :: .op .JUMPI :: post := encode_injective (by
    simpa only [LabelExec.branchCode, encode_append, encode_cons] using same)
  exact scalar_no_jump ir code selected (by simp [shape])

/-- Obstruction to the instantiation: no covered check is ever selected. -/
theorem covered_unselected (ir : List Evm.Instr) (assertion : Bool) (suffix : Program) :
    (∀ condition, Selection.compileScalar ir ≠
      some (SymbolicCheck.artifact condition assertion suffix).code) ∧
    Selection.compileScalar ir ≠ some (CheckFragment.artifact assertion suffix).code ∧
    Selection.compileScalar ir ≠ some (NegatedCheck.artifact assertion suffix).code :=
  ⟨fun condition selected => scalar_uncovered ir _ _ _ _ _ selected
      (SymbolicCheck.packet condition assertion suffix),
    fun selected => scalar_uncovered ir [] _ _ _ _ selected
      ((congrArg encode (CheckFragment.artifact_code assertion suffix)).trans
        (CheckFragment.packet assertion suffix)),
    fun selected => scalar_uncovered ir _ _ _ _ _ selected (ScalarCheck.layout _ _ _ _).1⟩

section Composition
variable (body : Body) {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
  {P : Solidity.Prog C Γ Δ} {b L frame : Nat} (height : Nat)
  (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
  {σ : Solidity.State C Γ} {m : Evm.Machine}

/-- (1) and (2): from an `Entry` state the emitted bytes reach
`t = u.withControl ⟨170, tail⟩` with the packet consumed and `Readback σ t`;
observations from `s` are exactly those of the body at offset 170 from `t`. -/
theorem entry_exit {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) :
    ∃ (u : State) (tail : Scalar.Stack), tail.length = height ∧
      s.data.stack = EnvironmentPacket.values σ allKeys ++ tail ∧
      checkedAdvance 10 (producedBytes (producer body) b L frame height F P r) s =
        some (u.withControl ⟨170, tail⟩, none) ∧
      Readback σ (u.withControl ⟨170, tail⟩) ∧
      (∀ observation,
        ObservesBytes (producedBytes (producer body) b L frame height F P r) s observation ↔
        ObservesBytes (encode prologue ++ encode (body b L frame height F P r))
          (u.withControl ⟨170, tail⟩) observation) ∧
      ∀ view, ObservesExit (producedBytes (producer body) b L frame height F P r) s view ↔
        ∃ observation, ObservesBytes (encode prologue ++ encode (body b L frame height F P r))
          (u.withControl ⟨170, tail⟩) observation ∧ exitView s observation = view := by
  obtain ⟨input, raw, tail, rfl, rfl⟩ := entry
  obtain ⟨run, environment, locals⟩ := entry_frame body tail.length r input raw tail capacity
  rw [entered, width] at run environment locals
  refine ⟨_, tail, rfl, rfl, run, ⟨environment, locals⟩, fun observation => ?_, fun view => ?_⟩
  · rw [← bytes]
    exact observesBytes_prefix_iff _ _ _ 10 run observation
  · rw [← bytes]
    exact observesExit_of_exhausted _ _ _ 10 run view

/-- Offset shift of the failing check: behind ANY byte prefix, a scalar condition
evaluating to zero and the check packet have one observation, the selected revert. -/
theorem placed_false (before : List UInt8) (pre : Program) (width : Fin 33)
    (imm : Vector UInt8 width) (assertion : Bool) (suffix : Program)
    (input tail : Scalar.Stack) (run : Scalar.run pre input = some (0 :: tail))
    (bound : Scalar.stackBound pre (input.length : Int) = true)
    (capacity : tail.length + 2 ≤ 1024) (u : State) :
    ∃ final, ∀ observation,
      ObservesBytes (before ++ LabelExec.branchCode (encode pre) width imm .JUMPI
        (encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix)))
        (u.withControl ⟨before.length, input⟩) observation ↔
      observation = .finite final (.completed (CheckFragment.input assertion).observation) := by
  have safe := Selection.ExecutionTrace.scalar_bytes pre before
    ((Instr.push width imm).encode ++ ((Instr.op .JUMPI).encode ++
      encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix)))
    input (0 :: tail) run bound
  have lifted := checkedAdvance_of_safe _ pre.length (u.withControl ⟨before.length, input⟩) _
    (by simpa only [State.control_withControl] using safe)
  obtain ⟨used, _, observed⟩ := conditional_emitted_observes_iff (before ++ encode pre) width
    imm 0 (CheckFragment.input assertion) (.op .JUMPDEST :: suffix) [] u tail
    (CheckFragment.input_fits assertion) capacity
  refine ⟨_, fun observation => Iff.trans ?_ (observed observation)⟩
  simp only [LabelExec.branchCode, List.append_assoc, List.append_nil, List.length_append,
    length_encode, State.withControl_withControl] at lifted ⊢
  exact observesBytes_prefix_iff _ _ _ pre.length lifted observation

/-- A failing check selected as the body: every exit view of the produced
program from an `Entry` state is the exit of the check's source tag. -/
theorem failing {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (pre : Program) (w : Fin 33) (imm : Vector UInt8 w)
    (assertion : Bool) (suffix : Program)
    (selected : encode (body b L frame height F P r) =
      LabelExec.branchCode (encode pre) w imm .JUMPI
        (encode (Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix)))
    (run : ∀ tail : Scalar.Stack, tail.length = height →
      s.data.stack = EnvironmentPacket.values σ allKeys ++ tail →
      ∃ rest, Scalar.run pre tail = some (0 :: rest) ∧
        Scalar.stackBound pre (tail.length : Int) = true ∧ rest.length + 2 ≤ 1024)
    {α : Type} (encodeReturn : α → List UInt8) (commit : α → State) (view : ExitView) :
    ObservesExit (producedBytes (producer body) b L frame height F P r) s view ↔
      sourceExit encodeReturn commit s (.error (CheckFragment.halt assertion)) = some view := by
  obtain ⟨u, tail, tall, stack, _, _, _, exits⟩ := entry_exit body height r entry capacity
  obtain ⟨rest, ran, bound, room⟩ := run tail tall stack
  obtain ⟨final, all⟩ := placed_false (encode prologue) pre w imm assertion suffix tail rest
    ran bound room u
  rw [width, ← selected] at all
  rw [exits]
  constructor
  · rintro ⟨observation, observed, rfl⟩
    rw [(all observation).mp observed]
    cases assertion <;> rfl
  · intro prescribed
    refine ⟨_, (all _).mpr rfl, ?_⟩
    cases assertion <;> exact Option.some.inj prescribed

/-- The literal check `false`, any continuation: the produced program's exit views
are exactly the source-prescribed exit (`silent` is not needed on this arm). -/
theorem symbolic_false {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (assertion : Bool) (suffix : Program)
    (selected : body b L frame height F P r =
      (SymbolicCheck.artifact false assertion suffix).code)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (commit : Solidity.Out C σ.H Γ → State) (view : ExitView) :
    ObservesExit (producedBytes (producer body) b L frame height F P r) s view ↔
      sourceExit encodeReturn commit s
        ((CheckFragment.source assertion (.simple (.bool false))).run σ) = some view := by
  rw [CheckFragment.source_false assertion _ σ rfl]
  refine failing body height r entry capacity (SymbolicCheck.conditionCode false) _ _ assertion
    suffix ((congrArg encode selected).trans (SymbolicCheck.packet false assertion suffix))
    (fun tail tall _ => ⟨tail, Scalar.literal_correct .bool false tail, ?_, by omega⟩) _ _ view
  simp only [SymbolicCheck.conditionCode, Scalar.literal, Scalar.pushWord, Scalar.stackBound,
    Scalar.heightTrace, Scalar.stackDelta, List.all_cons, List.all_nil, Scalar.safeHeight,
    Bool.and_eq_true, decide_eq_true_eq, and_true]
  omega

/-- Failing arm of the static check fragment, with the premises of
`CheckFragment.false_exit_iff`: the evaluated source condition, and the zero
condition word on top of the entry operands. -/
theorem fragment_false {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (assertion : Bool) (condition : Val C Γ .bool)
    (evaluated : condition.evalT σ = .ok false) (suffix : Program) (tail : Scalar.Stack)
    (operand : s.data.stack = EnvironmentPacket.values σ allKeys ++ 0 :: tail)
    (selected : body b L frame height F P r = (CheckFragment.artifact assertion suffix).code)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (commit : Solidity.Out C σ.H Γ → State) (view : ExitView) :
    ObservesExit (producedBytes (producer body) b L frame height F P r) s view ↔
      sourceExit encodeReturn commit s
        ((CheckFragment.source assertion condition).run σ) = some view := by
  rw [CheckFragment.source_false assertion condition σ evaluated]
  refine failing body height r entry capacity [] CheckFragment.width
    (CheckFragment.immediate assertion) assertion suffix
    ((congrArg encode (selected.trans (CheckFragment.artifact_code assertion suffix))).trans
      (CheckFragment.packet assertion suffix))
    (fun rest tall stack => ⟨tail, ?_, ?_, ?_⟩) _ _ view
  all_goals cases List.append_cancel_left (operand.symm.trans stack)
  · rfl
  · simp only [Scalar.stackBound, Scalar.heightTrace, List.all_cons, List.all_nil,
      Scalar.safeHeight, Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega
  · simp only [List.length_cons] at tall
    omega

/-- The compiled condition `!true`, any continuation. -/
theorem negated {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (assertion : Bool) (suffix : Program)
    (selected : body b L frame height F P r = (NegatedCheck.artifact assertion suffix).code)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (commit : Solidity.Out C σ.H Γ → State) (view : ExitView) :
    ObservesExit (producedBytes (producer body) b L frame height F P r) s view ↔
      sourceExit encodeReturn commit s ((CheckFragment.source assertion
        (.unop .not rfl rfl (.simple (.bool true)))).run σ) = some view := by
  rw [CheckFragment.source_false assertion _ σ (Scalar.negatedTrue_source σ)]
  exact failing body height r entry capacity NegatedCheck.conditionCode _ _ assertion suffix
    ((congrArg encode selected).trans (ScalarCheck.layout _ _ _ _).1)
    (fun tail tall _ => ⟨tail, NegatedCheck.condition_run tail,
      NegatedCheck.condition_capacity tail (by omega), by omega⟩) _ _ view

/-- Obstruction to relocating a passing check: selected as the body, the true
literal check jumps to its absolute target, no destination of the produced bytes;
every exit view is the fault at the entry, although its source succeeds. -/
theorem symbolic_true_faults {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (assertion : Bool)
    (selected : body b L frame height F P r = (SymbolicCheck.artifact true assertion []).code)
    (view : ExitView) :
    ObservesExit (producedBytes (producer body) b L frame height F P r) s view ↔
      view = .fault s := by
  obtain ⟨u, tail, tall, _, _, _, _, exits⟩ := entry_exit body height r entry capacity
  refine (exits view).trans ?_
  have invalid := target_invalid assertion
  rw [selected]
  let lead : Program := SymbolicCheck.conditionCode true ++ [.push
    (SymbolicCheck.width true assertion []) (SymbolicCheck.immediate true assertion [])]
  let post := encode (Failure.emit 0 (CheckFragment.input assertion) ++ [.op .JUMPDEST])
  let stack := Scalar.immediate (SymbolicCheck.immediate true assertion []).toList ::
    Scalar.encodeValue .bool true :: tail
  have shape : encode prologue ++ encode (SymbolicCheck.artifact true assertion []).code =
      encode prologue ++ encode lead ++ ((Instr.op .JUMPI).encode ++ post) := by
    rw [SymbolicCheck.code]
    simp only [lead, post, encode_append, encode_cons, encode_nil, List.append_assoc,
      List.append_nil]
  rw [shape] at invalid ⊢
  generalize whole : encode prologue ++ encode lead ++ ((Instr.op .JUMPI).encode ++ post) =
    B at *
  have first : checkedAdvance lead.length B (u.withControl ⟨170, tail⟩) =
      some (u.withControl ⟨170 + size lead, stack⟩, none) := by
    have safe := Selection.ExecutionTrace.scalar_bytes lead (encode prologue)
      ((Instr.op .JUMPI).encode ++ post) tail stack rfl (by
        simp only [lead, SymbolicCheck.conditionCode, Scalar.literal, Scalar.pushWord,
          List.cons_append, List.nil_append, Scalar.stackBound, Scalar.heightTrace,
          Scalar.stackDelta, List.all_cons, List.all_nil, Scalar.safeHeight, Bool.and_eq_true,
          decide_eq_true_eq, and_true]
        omega)
    rw [← List.append_assoc, whole, width] at safe
    simpa only [State.withControl_withControl] using
      checkedAdvance_of_safe B _ (u.withControl ⟨170, tail⟩) _ safe
  have third : checkedStep B (u.withControl ⟨170 + size lead, stack⟩) =
      some (u.withControl ⟨170 + size lead, stack⟩, some .fault) := by
    have fetched := LabelExec.fetch_prefix (encode prologue ++ encode lead) (.op .JUMPI) post
    rw [whole, List.length_append, width, length_encode] at fetched
    rw [checkedStep_fetch B _ (.op .JUMPI) post (by
      change 170 + size lead < B.length
      rw [← whole, List.length_append, List.length_append, width, length_encode,
        List.length_append, Instr.length_encode]
      change _ < _ + (1 + _)
      omega) fetched]
    refine (checked_fault_causes B _ _ rfl (by decide)).mpr (.inr (.inl (.inr ?_)))
    change (!(Scalar.encodeValue .bool true == 0) &&
      !validJumpdest B (SymbolicCheck.target true assertion [])) = true
    rw [invalid]
    decide
  have actual : ObservesBytes B (u.withControl ⟨170, tail⟩)
      (.finite (u.withControl ⟨170 + size lead, stack⟩) .fault) := by
    refine ⟨lead.length + 1, ?_⟩
    rw [checkedAdvance_add, first]
    simpa only [Option.bind_some, resume, checkedAdvance, runFor_one] using third
  constructor
  · rintro ⟨observation, observed, rfl⟩
    rw [observesBytes_unique _ _ _ _ observed actual]
    rfl
  · rintro rfl
    exact ⟨_, actual, rfl⟩

/-- (3) at `produce`: whenever the scalar selection of `r.code` is a covered
failing check, the produced program's exit views are the check source's exit.
VACUOUS on master: `covered_unselected` refutes each selection premise. -/
theorem produced_covered {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (assertion : Bool) (suffix : Program)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (commit : Solidity.Out C σ.H Γ → State) (view : ExitView) :
    let observed := ObservesExit (producedBytes produce b L frame height F P r) s view
    let prescribed := fun condition : Val C Γ .bool => sourceExit encodeReturn commit s
      ((CheckFragment.source assertion condition).run σ) = some view
    (Selection.compileScalar r.code = some (SymbolicCheck.artifact false assertion suffix).code →
      (observed ↔ prescribed (.simple (.bool false)))) ∧
    (∀ (condition : Val C Γ .bool) (tail : Scalar.Stack), condition.evalT σ = .ok false →
      s.data.stack = EnvironmentPacket.values σ allKeys ++ 0 :: tail →
      Selection.compileScalar r.code = some (CheckFragment.artifact assertion suffix).code →
      (observed ↔ prescribed condition)) ∧
    (Selection.compileScalar r.code = some (NegatedCheck.artifact assertion suffix).code →
      (observed ↔ prescribed (.unop .not rfl rfl (.simple (.bool true))))) :=
  ⟨fun selected => symbolic_false select height r entry capacity assertion suffix
      (select_scalar height r _ selected) encodeReturn commit view,
    fun condition tail evaluated operand selected => fragment_false select height r entry
      capacity assertion condition evaluated suffix tail operand
      (select_scalar height r _ selected) encodeReturn commit view,
    fun selected => negated select height r entry capacity assertion suffix
      (select_scalar height r _ selected) encodeReturn commit view⟩

/-- A compilation the scalar selection rejects gets `INVALID`, which the checked
semantics refuses: the only exit view is `refused`. -/
theorem closed_refused {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) (closed : Selection.compileScalar r.code = none)
    (view : ExitView) :
    ObservesExit (producedBytes produce b L frame height F P r) s view ↔ view = .refused := by
  obtain ⟨u, tail, _, _, _, _, _, exits⟩ := entry_exit select height r entry capacity
  have chosen : select b L frame height F P r = [.op .INVALID] := by
    rw [select, closed]
    rfl
  have refused : ObservesBytes (encode prologue ++ encode (select b L frame height F P r))
      (u.withControl ⟨170, tail⟩) .refused := by
    refine ⟨1, ?_⟩
    rw [chosen, checkedAdvance, runFor_one]
    refine (checkedStep_unsupported_iff _ _ (.op .INVALID) [] ?_ ?_).mpr rfl
    · change 170 < _; rw [List.length_append, width]; decide
    · change Creation.fetch (List.drop 170 _) = _
      rw [← width]
      exact LabelExec.fetch_prefix (encode prologue) (.op .INVALID) []
  refine (exits view).trans ⟨?_, ?_⟩
  · rintro ⟨observation, observed, rfl⟩
    rw [observesBytes_unique _ _ _ _ observed refused]
    rfl
  · rintro rfl
    exact ⟨_, refused, rfl⟩

end Composition

#print axioms entry_exit
#print axioms placed_false
#print axioms failing
#print axioms symbolic_false
#print axioms fragment_false
#print axioms negated
#print axioms symbolic_true_faults
#print axioms scalar_no_jump
#print axioms covered_unselected
#print axioms produced_covered
#print axioms closed_refused

end Solidity.Backend.Passes.Bytes.FullMachine.V2.ProducedExit
