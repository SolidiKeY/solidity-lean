import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

/-! Saved RHS bookkeeping only; no recursive evaluation or independently established provenance. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}

structure RememberedRhs (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  origin : LoopExhaustionReference.Origin
  frame : Source.Fr
  original : Source.RExpr E Γ τ
  value : SRVal E.layout τ
  arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)
  snapshot : StageState E Γ

def rememberRhs (origin : LoopExhaustionReference.Origin) (frame : Source.Fr)
    (original : Source.RExpr E Γ τ) (value : SRVal E.layout τ)
    (arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)) :
    SM E Γ (RememberedRhs E Γ τ) :=
  ExceptT.mk fun st => (.ok ⟨origin, frame, original, value, arithmetic, st⟩, st)

def prepareWrite (saved : RememberedRhs E Γ τ) (scalar : SVal E.layout τ) :
    SM E Γ (PreparedValue E Γ τ) :=
  pure { origin := saved.origin
         invocation := saved.snapshot.core.active.invocation
         frame := saved.frame
         original := saved.original
         value := scalar
         arithmetic := saved.arithmetic }

/-- Extract from the retained raw value; no caller-supplied scalar agreement or current-history search. -/
def prepareSaved (saved : RememberedRhs E Γ τ) : SM E Γ (PreparedValue E Γ τ) :=
  match get saved.value with
  | .ok scalar => prepareWrite saved scalar
  | .error h => SM.halt (.source h)

theorem rememberRhs_run (origin frame original value arithmetic) (st : StageState E Γ) :
    (rememberRhs (E := E) (Γ := Γ) (τ := τ) origin frame original value arithmetic).run st =
      (.ok ⟨origin, frame, original, value, arithmetic, st⟩, st) := rfl

theorem prepareWrite_run (saved : RememberedRhs E Γ τ) (scalar : SVal E.layout τ)
    (st : StageState E Γ) :
    (prepareWrite saved scalar).run st =
      (.ok { origin := saved.origin
             invocation := saved.snapshot.core.active.invocation
             frame := saved.frame
             original := saved.original
             value := scalar
             arithmetic := saved.arithmetic }, st) := rfl

theorem prepareSaved_run (saved : RememberedRhs E Γ τ) (st : StageState E Γ) :
    (prepareSaved saved).run st = match get saved.value with
      | .ok scalar => (prepareWrite saved scalar).run st
      | .error h => (.error (.source h), st) := by
  cases hg : get saved.value <;> simp only [prepareSaved, hg, sm_halt_run]

theorem prepareSaved_value (saved : RememberedRhs E Γ τ) (scalar : SVal E.layout τ)
    (h : saved.value = .val scalar) (st : StageState E Γ) :
    (prepareSaved saved).run st = (prepareWrite saved scalar).run st := by
  rw [prepareSaved_run, h]
  rfl

theorem prepareSaved_error (saved : RememberedRhs E Γ τ) (h : Source.Halt)
    (hg : get saved.value = .error h) (st : StageState E Γ) :
    (prepareSaved saved).run st = (.error (.source h), st) := by rw [prepareSaved_run, hg]

theorem prepareSaved_state (saved : RememberedRhs E Γ τ) (st : StageState E Γ) :
    ((prepareSaved saved).run st).2 = st := by
  rw [prepareSaved_run]
  cases get saved.value <;> rfl

/-- A later current state does not replace the snapshot or invocation saved after the RHS. -/
theorem prepare_remembered_value (origin frame original arithmetic)
    (scalar : SVal E.layout τ) (before current : StageState E Γ) :
    (prepareSaved (E := E) ⟨origin, frame, original, .val scalar, arithmetic, before⟩).run current =
      (.ok ⟨origin, before.core.active.invocation, frame, original, scalar, arithmetic⟩, current) := rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
