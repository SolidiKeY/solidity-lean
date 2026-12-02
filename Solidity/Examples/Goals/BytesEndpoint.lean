import Solidity.Backend.Passes.Bytes.Stage

/-! Exact refusal controls for the existing scalar bytes stage. These preserve
its branch order and do not claim full-endpoint coverage or specify source normal
completion. In particular capacity refusal is not an intrinsic execution fault.
The full bytes-endpoint declaration and its open roadmap guard remain separate. -/
namespace Solidity.Examples.Goals.BytesEndpoint

open Solidity.Backend Solidity.Backend.Selection Solidity.Backend.Passes.Bytes

/-- Height refusal requires selection and shape, and precedes capacity checking. -/
theorem legacy_height_iff (ir : List Evm.Instr) (n : Nat) :
    stage ir n = .error .height ↔
      ∃ program : Program, compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = true ∧
        heightAfter program n = none := by
  constructor
  · intro refused
    obtain ⟨program, selected, shaped, fits⟩ := stage_height_spec refused
    exact ⟨program, selected, List.all_eq_true.mpr shaped, fits⟩
  · rintro ⟨program, selected, shaped, fits⟩
    unfold stage
    split
    · next absent => simp [selected] at absent
    · next actual found =>
      have same : actual = program := Option.some.inj (found.symm.trans selected)
      subst actual
      simp only [shaped, ↓reduceIte]
      split <;> simp_all

/-- Capacity refusal includes the failing bound, not just successful height checking. -/
theorem legacy_capacity_iff (ir : List Evm.Instr) (n : Nat) :
    stage ir n = .error .capacity ↔
      ∃ (program : Program) (output : Nat), compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = true ∧
        heightAfter program n = some output ∧
        Scalar.stackBound program (n : Int) = false := by
  constructor
  · intro refused
    unfold stage at refused
    split at refused
    · cases refused
    · next program selected =>
      split at refused
      · next shaped =>
        split at refused
        · cases refused
        · next output fits =>
          split at refused
          · cases refused
          · next unbounded =>
            cases bound : Scalar.stackBound program (n : Int) with
            | false => exact ⟨program, output, selected, shaped, fits, bound⟩
            | true => exact False.elim (unbounded bound)
      · cases refused
  · rintro ⟨program, output, selected, shaped, fits, unbounded⟩
    unfold stage
    split
    · next absent => simp [selected] at absent
    · next actual found =>
      have same : actual = program := Option.some.inj (found.symm.trans selected)
      subst actual
      simp only [shaped, unbounded, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      split <;> simp_all

/-- Shape refusal is tested before either the height or the capacity check. -/
theorem legacy_unshaped_iff (ir : List Evm.Instr) (n : Nat) :
    stage ir n = .error .unshaped ↔
      ∃ program : Program, compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = false := by
  constructor
  · intro refused
    unfold stage at refused
    split at refused
    · cases refused
    · next program selected =>
      split at refused
      · split at refused
        · cases refused
        · split at refused <;> cases refused
      · next unshaped =>
        cases shape : program.all (fun i => (LabelExec.arity i).isSome) with
        | false => exact ⟨program, selected, shape⟩
        | true => exact False.elim (unshaped shape)
  · rintro ⟨program, selected, unshaped⟩
    unfold stage
    split
    · next absent => simp [selected] at absent
    · next actual found =>
      have same : actual = program := Option.some.inj (found.symm.trans selected)
      subst actual
      simp only [unshaped, Bool.false_eq_true, ↓reduceIte]

/-- The complete legacy classification, without an endpoint acceptance premise. -/
example (ir : List Evm.Instr) (n : Nat) :
    (stage ir n = .error .unselected ↔ compileScalar ir = none) ∧
    (stage ir n = .error .height ↔
      ∃ program : Program, compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = true ∧
        heightAfter program n = none) ∧
    (stage ir n = .error .capacity ↔
      ∃ (program : Program) (output : Nat), compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = true ∧
        heightAfter program n = some output ∧
        Scalar.stackBound program (n : Int) = false) ∧
    (stage ir n = .error .unshaped ↔
      ∃ program : Program, compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = false) :=
  ⟨stage_unselected ir n, legacy_height_iff ir n,
    legacy_capacity_iff ir n, legacy_unshaped_iff ir n⟩

/-- Keep every original premise of the selected-code fault equivalence. -/
example {ir : List Evm.Instr} {n : Nat} {program : Program}
    (selected : compileScalar ir = some program) (shaped : stage ir n ≠ .error .unshaped)
    (input : Scalar.Stack) (height : input.length = n)
    (m : Evm.Machine) (stack : m.stack = irStack input) :
    Evm.run ir m = .fault ↔ stage ir n = .error .height :=
  selected_fault_iff selected shaped input height m stack

/-- Exact legacy acceptance conditions; this is not full compiler-domain coverage. -/
theorem legacy_accepted_iff (ir : List Evm.Instr) (n : Nat) :
    (∃ accepted : Accepted ir n, stage ir n = .ok accepted) ↔
      ∃ (program : Program) (output : Nat), compileScalar ir = some program ∧
        (program.all fun i => (LabelExec.arity i).isSome) = true ∧
        heightAfter program n = some output ∧
        Scalar.stackBound program (n : Int) = true := by
  constructor
  · rintro ⟨accepted, staged⟩
    unfold stage at staged
    split at staged
    · cases staged
    · next program selected =>
      split at staged
      · next shaped =>
        split at staged
        · cases staged
        · next output fits =>
          split at staged
          · next bounded => exact ⟨program, output, selected, shaped, fits, bounded⟩
          · cases staged
      · cases staged
  · rintro ⟨program, output, selected, shaped, fits, bounded⟩
    unfold stage
    split
    · next absent => simp [selected] at absent
    · next actual found =>
      have same : actual = program := Option.some.inj (found.symm.trans selected)
      subst actual
      simp only [shaped, ↓reduceIte]
      split
      · next absent => simp [fits] at absent
      · next actual found =>
        have same : actual = output := Option.some.inj (found.symm.trans fits)
        subst actual
        simp only [bounded, ↓reduceDIte]
        exact ⟨_, rfl⟩

/-- The selected instructions and the actual assembled bytes belong to one certificate.
This only records existing scalar provenance, not full-machine assembly coverage. -/
example {ir : List Evm.Instr} {n : Nat} (accepted : Accepted ir n) :
    compileScalar ir = some accepted.program ∧
      assemble 0 LabelExec.emptyLink
        (accepted.code.instructions.map (Item.instr (L := Nat) (Lib := Empty))) =
          some accepted.composition.assembled ∧
      accepted.bytes = encode
        (scalarComposition ir accepted.code accepted.selected).assembled.code ∧
      accepted.finish = size accepted.program := by
  refine ⟨?_, accepted.composition.assembly, rfl, rfl⟩
  rw [accepted.program_eq]
  exact accepted.selected

#print axioms legacy_accepted_iff

#print axioms legacy_height_iff
#print axioms legacy_capacity_iff
#print axioms legacy_unshaped_iff

end Solidity.Examples.Goals.BytesEndpoint
