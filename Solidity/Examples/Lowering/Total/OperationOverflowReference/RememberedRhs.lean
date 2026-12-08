import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RememberedRhs

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.RememberedRhs
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (origin frame original value arithmetic) (st : StageState E Γ) :
    (rememberRhs (E := E) (Γ := Γ) (τ := τ) origin frame original value arithmetic).run st =
      (.ok ⟨origin, frame, original, value, arithmetic, st⟩, st) :=
  rememberRhs_run origin frame original value arithmetic st

example (E : Env) (saved : RememberedRhs E Γ τ) (scalar : Candidate.SVal E.layout τ)
    (st : StageState E Γ) :
    (prepareWrite saved scalar).run st =
      (.ok { origin := saved.origin
             invocation := saved.snapshot.core.active.invocation
             frame := saved.frame
             original := saved.original
             value := scalar
             arithmetic := saved.arithmetic }, st) := prepareWrite_run saved scalar st

theorem extraction_control (E : Env) (saved : RememberedRhs E Γ τ) (st : StageState E Γ) :
    (prepareSaved saved).run st = match Candidate.get saved.value with
      | .ok scalar => (prepareWrite saved scalar).run st
      | .error h => (.error (.source h), st) := by
  rw [prepareSaved_run]
  cases Candidate.get saved.value <;> rfl

example (E : Env) (saved : RememberedRhs E Γ τ) (scalar : Candidate.SVal E.layout τ)
    (h : saved.value = .val scalar) (st : StageState E Γ) :
    (prepareSaved saved).run st = (prepareWrite saved scalar).run st :=
  prepareSaved_value saved scalar h st

example (E : Env) (saved : RememberedRhs E Γ τ) (h : Halt)
    (hg : Candidate.get saved.value = .error h) (st : StageState E Γ) :
    (prepareSaved saved).run st = (.error (.source h), st) := prepareSaved_error saved h hg st

example (E : Env) (saved : RememberedRhs E Γ τ) (st : StageState E Γ) :
    ((prepareSaved saved).run st).2 = st := prepareSaved_state saved st

example (E : Env) (origin frame original arithmetic) (scalar : Candidate.SVal E.layout τ)
    (before current : StageState E Γ) :
    (prepareSaved (E := E) ⟨origin, frame, original, .val scalar, arithmetic, before⟩).run current =
      (.ok ⟨origin, before.core.active.invocation, frame, original, scalar, arithmetic⟩, current) :=
  prepare_remembered_value origin frame original arithmetic scalar before current

/-- Literal extraction preserves Source's exact error and the later current state. -/
example (E : Env) (q : Q) (saved : RememberedRhs E Γ (.rational q))
    (h : saved.value = .const q) (current : StageState E Γ) :
    (prepareSaved saved).run current = (.error (.source (.stuck "not a plain value")), current) := by
  apply prepareSaved_error
  rw [h]
  rfl

/-- Wide pending extraction neither narrows the value nor substitutes the later invocation. -/
example (E : Env) (origin frame) (before current : StageState E Γ)
    (original : RExpr E Γ (.int ⟨false, 8, by decide⟩)) :
    let scalar : Candidate.SVal E.layout (.int ⟨false, 8, by decide⟩) :=
      .wideInt false (.int 256 (by decide))
    (prepareSaved ⟨origin, frame, original, .val scalar, none, before⟩).run current =
      (.ok ⟨origin, before.core.active.invocation, frame, original, scalar, none⟩, current) := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.RememberedRhs
