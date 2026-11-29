import Solidity.Backend.Passes.Bytes.FullMachine.Transport
import Solidity.Backend.Failure.Slice

/-!
# Exact terminal-slice coordinates

Compatibility building block for the full-machine bytes prerequisite of
`Solidity.Goals.compilerTotal`. Reuse the existing terminal evaluator and
preserve its entire optional outcome, including every return/revert byte.
Outer refusal remains distinct from inner continuation. Returned slice memory
is preserved as-is: this is not a transaction rollback or intrinsic-outcome
agreement interface, and it introduces no new opcode semantics.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine

def NumericSlice.toFailure (s : NumericSlice) : Failure.Slice.Machine :=
  ⟨s.stack.map BitVec.toFin, s.memory⟩

def NumericSlice.ofFailure (s : Failure.Slice.Machine) : NumericSlice :=
  ⟨s.stack.map BitVec.ofFin, s.memory⟩

theorem NumericSlice.of_toFailure (s : NumericSlice) :
    ofFailure s.toFailure = s := by
  cases s with
  | mk stack memory =>
    simp only [toFailure, ofFailure, List.map_map]
    have h : (fun w : Scalar.Word => BitVec.ofFin w.toFin) = id := by
      funext w
      exact BitVec.ofFin_toFin w
    simp only [Function.comp_def, h, List.map_id]

theorem NumericSlice.to_ofFailure (s : Failure.Slice.Machine) :
    (ofFailure s).toFailure = s := by
  cases s with
  | mk stack memory =>
    simp only [toFailure, ofFailure, List.map_map]
    have h : (fun w : Roadmap.Word => (BitVec.ofFin w).toFin) = id := by
      funext w
      exact BitVec.toFin_ofFin w
    simp only [Function.comp_def, h, List.map_id]

/-- Only machine coordinates change; the complete terminal observation is retained. -/
def transportTerminal
    (f : Failure.Slice.Machine → Option (Failure.Slice.Machine × Option Roadmap.Outcome))
    (s : NumericSlice) : Option (NumericSlice × Option Roadmap.Outcome) :=
  (f s.toFailure).map fun result => (NumericSlice.ofFailure result.1, result.2)

theorem transportTerminal_some_iff
    (f : Failure.Slice.Machine → Option (Failure.Slice.Machine × Option Roadmap.Outcome))
    (s t : NumericSlice) (outcome : Option Roadmap.Outcome) :
    transportTerminal f s = some (t, outcome) ↔
      f s.toFailure = some (t.toFailure, outcome) := by
  constructor
  · intro h
    cases step : f s.toFailure with
    | none => simp only [transportTerminal, step, Option.map_none, reduceCtorEq] at h
    | some result =>
      obtain ⟨next, seen⟩ := result
      simp only [transportTerminal, step, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨state, observed⟩
      rw [← state, NumericSlice.to_ofFailure, ← observed]
  · intro h
    simp only [transportTerminal, h, Option.map_some, NumericSlice.of_toFailure]

theorem transportTerminal_none_iff
    (f : Failure.Slice.Machine → Option (Failure.Slice.Machine × Option Roadmap.Outcome))
    (s : NumericSlice) :
    transportTerminal f s = none ↔ f s.toFailure = none := by
  cases step : f s.toFailure <;> simp only [transportTerminal, step,
    Option.map_none, Option.map_some, reduceCtorEq]

/-- The existing instruction step, without duplicated RETURN/REVERT cases. -/
def terminalStep (i : Instr) (s : NumericSlice) :=
  transportTerminal (Failure.Slice.step i) s

/-- Ordinary execution retains the original slice's lack of an enforced stack cap. -/
def terminalRun (p : Program) (s : NumericSlice) :=
  transportTerminal (Failure.Slice.run p) s

/-- Bounded execution reuses the existing reached-stack capacity check. -/
def terminalCheckedRun (p : Program) (s : NumericSlice) :=
  transportTerminal (Failure.Slice.checkedRun p) s

theorem terminal_step_iff (i : Instr) (s t : NumericSlice) (o : Option Roadmap.Outcome) :
    terminalStep i s = some (t, o) ↔
      Failure.Slice.step i s.toFailure = some (t.toFailure, o) :=
  transportTerminal_some_iff _ _ _ _

theorem terminal_run_iff (p : Program) (s t : NumericSlice) (o : Option Roadmap.Outcome) :
    terminalRun p s = some (t, o) ↔
      Failure.Slice.run p s.toFailure = some (t.toFailure, o) :=
  transportTerminal_some_iff _ _ _ _

theorem terminal_checkedRun_iff (p : Program) (s t : NumericSlice)
    (o : Option Roadmap.Outcome) :
    terminalCheckedRun p s = some (t, o) ↔
      Failure.Slice.checkedRun p s.toFailure = some (t.toFailure, o) :=
  transportTerminal_some_iff _ _ _ _

#print axioms NumericSlice.of_toFailure
#print axioms NumericSlice.to_ofFailure
#print axioms transportTerminal_some_iff
#print axioms transportTerminal_none_iff
#print axioms terminal_step_iff
#print axioms terminal_run_iff
#print axioms terminal_checkedRun_iff

end Solidity.Backend.Passes.Bytes.FullMachine
