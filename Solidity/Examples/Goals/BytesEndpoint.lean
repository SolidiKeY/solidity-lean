import Solidity.Backend.Passes.Bytes.Stage
import Solidity.Backend.Passes.Bytes.FullMachine.ObservationTotal
import Solidity.Goals.BytesEndpoint
import Solidity.Backend.CompilerTotal

/-! Exact refusal controls for the existing scalar bytes stage. These preserve
its branch order and do not claim full-endpoint coverage or specify source normal
completion. In particular capacity refusal is not an intrinsic execution fault.
The goal `bytesEndpointCorrect` is pinned `unstated` below; section `Draft` checks
what the unfrozen draft `Solidity.Goals.BytesEndpoint.Statement` says, for every
connection record, without proving the draft for any. -/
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

/-! ## Draft

The goal stays unstated until the user approves the draft statement. -/

/--
info: unstated Solidity.Goals.bytesEndpointCorrect ← Solidity.Backend.bytes_endpoint_correct plan bxa-bytes-endpoint-goal
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.bytesEndpointCorrect

section Draft

open Solidity.Goals.BytesEndpoint
open Solidity.Backend.Passes.Bytes.FullMachine Solidity.Backend.Passes.Bytes.FullMachine.V2

variable (K : Connections) {C : Contract} {Γ Δ : Ctx} (σ : Solidity.State C Γ) (entry : V2.State)

/-- Success: only a finite successful exit, whose final state reads back as the
source state exactly. The output is not constrained here (only by M3). -/
theorem exact_success (out : Solidity.Out C σ.H Δ) (obs : ByteObservation)
    (h : Exact K σ entry (.ok out) obs) :
    ∃ final output, obs = .finite final (.completed (.success output)) ∧
      K.recover σ final = some out.st := by
  rcases obs with ⟨final, ⟨output | payload⟩ | _⟩ | _ | _
  · exact ⟨final, output, rfl, h⟩
  all_goals exact h.elim

/-- Failure: only a finite `REVERT` carrying exactly the source tag's payload.
The readback conjunct concerns the entry state only and already follows from
`recover_entry`; the reached state is not constrained. -/
theorem exact_failure (halt : THalt) (finite : halt ≠ .diverge) (obs : ByteObservation)
    (h : Exact K (Δ := Δ) σ entry (.error halt) obs) :
    ∃ final payload, obs = .finite final (.completed (.revert payload)) ∧
      Failure.HaltObserves halt (.revert payload) ∧ K.recover (Δ := Γ) σ entry = some σ := by
  cases halt with
  | diverge => exact absurd rfl finite
  | _ =>
    rcases obs with ⟨final, ⟨output | payload⟩ | _⟩ | _ | _
    · exact False.elim h
    · exact ⟨final, payload, rfl, h⟩
    all_goals exact False.elim h

/-- Without the fault disjunct, divergence matches only actual byte divergence. -/
theorem exact_diverge_iff (obs : ByteObservation) :
    Exact K (Δ := Δ) σ entry (.error .diverge) obs ↔ obs = .diverges := by
  rcases obs with ⟨final, ⟨output | payload⟩ | _⟩ | _ | _
  · exact ⟨False.elim, fun h => (nomatch h)⟩
  · exact ⟨fun h => (nomatch h.1), fun h => (nomatch h)⟩
  · exact ⟨False.elim, fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => (nomatch h)⟩

/-- Source exhaustion matches no observation: it is not divergence. -/
theorem exact_not_exhausted (obs : ByteObservation) :
    ¬ Exact K (Δ := Δ) σ entry (.error .exhausted) obs := by
  rcases obs with ⟨final, ⟨output | payload⟩ | _⟩ | _ | _
  · exact id
  · exact fun h => (nomatch h.1)
  all_goals exact id

/-- No source result matches a byte fault or a refused byte run. -/
theorem exact_not_fault_or_refused (o : TRes (Solidity.Out C σ.H Δ)) (final : V2.State) :
    ¬ Exact K σ entry o (.finite final .fault) ∧ ¬ Exact K σ entry o .refused := by
  rcases o with (_ | _ | _ | _ | _) | out <;> exact ⟨id, id⟩

/-- H6970: a diverging source matches exactly real byte divergence or a byte fault. -/
theorem matches_diverge_iff (L frame height : Nat) (obs : ByteObservation) :
    Matches K (Δ := Δ) σ entry L frame height (.error .diverge) obs ↔
      obs = .diverges ∨ ∃ final, obs = .finite final .fault := by
  constructor
  · rintro (⟨_, exact⟩ | ⟨_, fault⟩)
    · exact .inl ((exact_diverge_iff K σ entry obs).mp exact)
    · exact .inr fault
  · rintro (rfl | fault)
    · exact .inl ⟨(K.exitAgrees_diverge σ L frame height _).mpr rfl, trivial⟩
    · exact .inr ⟨rfl, fault⟩

/-- A byte fault matches a diverging source and no other result. -/
theorem matches_fault_iff (L frame height : Nat) (o : TRes (Solidity.Out C σ.H Δ))
    (final : V2.State) :
    Matches K σ entry L frame height o (.finite final .fault) ↔ o = .error .diverge := by
  constructor
  · rintro (⟨_, exact⟩ | ⟨diverges, _⟩)
    · exact absurd exact (exact_not_fault_or_refused K σ entry o final).1
    · exact diverges
  · rintro rfl
    exact .inr ⟨rfl, final, rfl⟩

/-- No source result matches a refused byte run. -/
theorem matches_not_refused (L frame height : Nat) (o : TRes (Solidity.Out C σ.H Δ)) :
    ¬ Matches K σ entry L frame height o .refused := by
  rintro (⟨_, exact⟩ | ⟨_, final, fault⟩)
  · exact (exact_not_fault_or_refused K σ entry o entry).2 exact
  · cases fault

/-- The draft at one accepted world: the produced bytes have exactly one
observation, it matches the source result, and it is the only one that does. -/
theorem statement_exactly_one (draft : Statement K) (P : Solidity.Prog C Γ Δ)
    (ok : Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P)
    (b L frame height : Nat) (bound : L ≤ Evm.Lmax)
    (r : Evm.Compiler.Compilation b (Evm.Frag.init Γ) P)
    (compiled : Evm.Compiler.compile b (Evm.Frag.init Γ) P = some r)
    (base : Nat → Fin Evm.W) (m : Evm.Machine) (input : r.Input L frame base σ m)
    (realized : K.Entry r L frame height base σ m entry) :
    ∃ obs, ObservesBytes (producedBytes K.produce b L frame height (Evm.Frag.init Γ) P r)
        entry obs ∧ Matches K σ entry L frame height (P.run σ) obs ∧
      ∀ other, Matches K σ entry L frame height (P.run σ) other → other = obs := by
  have both := draft C Γ Δ P ok b L frame height bound r compiled base σ m entry input realized
  obtain ⟨obs, actual, only⟩ := observesBytes_exactly_one
    (producedBytes K.produce b L frame height (Evm.Frag.init Γ) P r) entry
  exact ⟨obs, actual, (both obs).mp actual, fun other h => only other ((both other).mpr h)⟩

/-- The draft excludes source exhaustion on its whole domain. -/
theorem statement_not_exhausted (draft : Statement K) (P : Solidity.Prog C Γ Δ)
    (ok : Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P)
    (b L frame height : Nat) (bound : L ≤ Evm.Lmax)
    (r : Evm.Compiler.Compilation b (Evm.Frag.init Γ) P)
    (compiled : Evm.Compiler.compile b (Evm.Frag.init Γ) P = some r)
    (base : Nat → Fin Evm.W) (m : Evm.Machine) (input : r.Input L frame base σ m)
    (realized : K.Entry r L frame height base σ m entry) :
    P.run σ ≠ .error .exhausted := by
  obtain ⟨obs, _, matched, _⟩ := statement_exactly_one K σ entry draft P ok b L frame
    height bound r compiled base m input realized
  intro exhausted
  rw [exhausted] at matched
  rcases matched with ⟨_, exact⟩ | ⟨diverges, _⟩
  · exact exact_not_exhausted K σ entry obs exact
  · cases diverges

end Draft

#print axioms exact_success
#print axioms exact_failure
#print axioms exact_diverge_iff
#print axioms exact_not_exhausted
#print axioms exact_not_fault_or_refused
#print axioms matches_diverge_iff
#print axioms matches_fault_iff
#print axioms matches_not_refused
#print axioms statement_exactly_one
#print axioms statement_not_exhausted

end Solidity.Examples.Goals.BytesEndpoint
