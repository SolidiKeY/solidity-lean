import Solidity.Semantics.Run

/-! Observations of the actual intrinsic result, without inventing post-state
for errors or conflating exhaustion with divergence. -/
namespace Solidity.ExecutionObservation

structure Observation (C : Contract) (H : HTy) (Γ : Ctx) where
  result : TRes (Out C H Γ)

def observe {C H Γ} (r : TRes (Out C H Γ)) : Observation C H Γ := ⟨r⟩

theorem result_observe {C H Γ} (r : TRes (Out C H Γ)) : (observe r).result = r := rfl

theorem observe_result {C H Γ} (o : Observation C H Γ) : observe o.result = o := rfl

theorem observe_injective {C H Γ} {a b : TRes (Out C H Γ)} :
    observe a = observe b ↔ a = b :=
  ⟨fun h => congrArg Observation.result h, congrArg observe⟩

def Exhausted {C H Γ} (o : Observation C H Γ) : Prop := o.result = .error .exhausted

def Diverges {C H Γ} (o : Observation C H Γ) : Prop := o.result = .error .diverge

theorem exhausted_not_diverges {C H Γ} {o : Observation C H Γ} (h : Exhausted o) :
    ¬ Diverges o := by
  intro d
  have bad : (Except.error THalt.exhausted : TRes (Out C H Γ)) = .error .diverge :=
    h.symm.trans d
  cases bad

/-- Complete intrinsic execution; success retains the heap extension and full state. -/
noncomputable def execute {C Γ Δ} (p : Prog C Γ Δ) (s : State C Γ) :
    Observation C s.H Δ := observe (p.run s)

theorem execute_result {C Γ Δ} (p : Prog C Γ Δ) (s : State C Γ) :
    (execute p s).result = p.run s := rfl

end Solidity.ExecutionObservation
