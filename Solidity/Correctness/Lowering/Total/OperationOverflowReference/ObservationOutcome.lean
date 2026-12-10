import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

/-! Raw staged observations and the ordinary outcome component of projection. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ Δ : Source.RCtx}

abbrev StageOutcome (E : Source.Env) (Γ Δ : Source.RCtx) :=
  Except (StageHalt E) (StageOut E Γ Δ)

abbrev StageResult (E : Source.Env) (Γ Δ : Source.RCtx) :=
  StageOutcome E Γ Δ × StageState E []

/-- The raw observation keeps the complete reached state even after a halt. -/
structure StageObservation (E : Source.Env) (Γ Δ : Source.RCtx) where
  result : StageResult E Γ Δ

def observe (r : StageResult E Γ Δ) : StageObservation E Γ Δ := ⟨r⟩

theorem result_observe (r : StageResult E Γ Δ) : (observe r).result = r := rfl

theorem observe_injective {a b : StageResult E Γ Δ} : observe a = observe b ↔ a = b :=
  ⟨congrArg StageObservation.result, congrArg observe⟩

/-- Only the original finite-horizon timeout has this observation. -/
def StageObservation.TimedOut (o : StageObservation E Γ Δ) : Prop :=
  o.result.1 = .error (.source .timeout)

def embedOut : Source.Out E.layout Γ Δ → StageOut E Γ Δ
  | .normal l => .normal (embedLocals l)
  | .ret l => .ret (embedLocals l)
  | .brk l => .brk (embedLocals l)
  | .cont l => .cont (embedLocals l)

def projectOut : StageOut E Γ Δ → Option (Source.Out E.layout Γ Δ)
  | .normal l => (projectLocals l).map .normal
  | .ret l => (projectLocals l).map .ret
  | .brk l => (projectLocals l).map .brk
  | .cont l => (projectLocals l).map .cont

def OutRep : StageOut E Γ Δ → Source.Out E.layout Γ Δ → Prop
  | .normal l, .normal x => projectLocals l = some x
  | .ret l, .ret x => projectLocals l = some x
  | .brk l, .brk x => projectLocals l = some x
  | .cont l, .cont x => projectLocals l = some x
  | _, _ => False

theorem projectOut_embed (o : Source.Out E.layout Γ Δ) : projectOut (embedOut o) = some o := by
  cases o <;> simp only [embedOut, projectOut, projectLocals_embedLocals, Option.map_some]

theorem projectOut_exact (staged : StageOut E Γ Δ) (ordinary : Source.Out E.layout Γ Δ) :
    projectOut staged = some ordinary ↔ OutRep staged ordinary := by
  cases staged <;> cases ordinary <;> simp [projectOut, OutRep, Option.map_eq_some_iff]

def embedOutcome : Source.R (Source.Out E.layout Γ Δ) → StageOutcome E Γ Δ
  | .ok o => .ok (embedOut o)
  | .error h => .error (.source h)

/-- This projects only the outcome. Reached storage, memory and journal have
separate projection obligations even when the outcome is an ordinary revert. -/
def projectOutcome : StageOutcome E Γ Δ → Option (Source.R (Source.Out E.layout Γ Δ))
  | .ok o => (projectOut o).map .ok
  | .error (.source h) => some (.error h)
  | .error (.refused _) | .error (.assertion _) => none

def OutcomeRep : StageOutcome E Γ Δ → Source.R (Source.Out E.layout Γ Δ) → Prop
  | .ok o, .ok t => OutRep o t
  | .error (.source h), .error t => h = t
  | _, _ => False

theorem projectOutcome_embed (r : Source.R (Source.Out E.layout Γ Δ)) :
    projectOutcome (embedOutcome r) = some r := by
  cases r <;> simp only [embedOutcome, projectOutcome, projectOut_embed, Option.map_some]

theorem projectOutcome_exact (staged : StageOutcome E Γ Δ)
    (ordinary : Source.R (Source.Out E.layout Γ Δ)) :
    projectOutcome staged = some ordinary ↔ OutcomeRep staged ordinary := by
  cases staged with
  | ok o => cases ordinary <;> simp [projectOutcome, OutcomeRep, Option.map_eq_some_iff, projectOut_exact]
  | error h => cases h <;> cases ordinary <;> simp [projectOutcome, OutcomeRep]

theorem projectOutcome_timeout (r : StageResult E Γ Δ) :
    projectOutcome r.1 = some (.error .timeout) ↔ (observe r).TimedOut := by
  rw [projectOutcome_exact]
  cases hr : r.1 with
  | ok o => simp [OutcomeRep, StageObservation.TimedOut, observe, hr]
  | error h => cases h <;> simp [OutcomeRep, StageObservation.TimedOut, observe, hr]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
