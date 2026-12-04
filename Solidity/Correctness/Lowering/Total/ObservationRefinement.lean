import Solidity.Correctness.Lowering.Total.SemanticAdapter

namespace Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3

open Solidity.Roadmap Solidity.Roadmap.G49Final

/-- The legacy projection loses only the exhausted terminal. A completed
ordinary prefix still forces equality of the events and the rich terminal. -/
theorem prefix_le_of_forget {a b : Prefix Event Outcome} (ordinary : (forget a).Le (forget b))
    (exhausted : a.final = some .exhausted → b = a) : a.Le b := by
  refine ⟨ordinary.1, ?_⟩
  cases left : a.final with
  | none => exact .inl rfl
  | some terminal =>
    right
    cases terminal with
    | exhausted => exact exhausted left
    | completed value =>
      have completed : (forget a).final = some value := by simp [forget, left]
      have same := ordinary.final_eq completed
      have events : b.events = a.events := congrArg (fun p : Prefix Event Roadmap.Outcome => p.events) same
      have finals : b.final = a.final := by
        have observed := congrArg Prefix.final same
        cases result : b.final with
        | none => simp [forget, left, result] at observed
        | some terminal =>
          cases terminal with
          | exhausted => simp [forget, left, result] at observed
          | completed other =>
            simp [forget, left, result] at observed
            exact (congrArg (fun o => some (Outcome.completed o)) observed).trans left.symm
      cases a
      cases b
      congr

/-- Dropping an exhausted terminal preserves the finite-prefix order. -/
theorem forget_preserves_prefix {a b : Prefix Event Outcome} (h : a.Le b) :
    (forget a).Le (forget b) :=
  ⟨h.1, h.2.elim
    (fun noFinal => .inl (by simp [forget, noFinal]))
    (fun same => .inr (congrArg forget same))⟩

section

variable {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
variable {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
variable {sl : ObservationPolicy se} {tl : ObservationPolicy te}
variable {sr : Policy se} {tr : Policy te}

local notation "sourcePrefix" => fun e n => sr.observe e n (se e)
local notation "targetPrefix" => fun e n => tr.observe e n (te e)

/-- Reuse the legacy environment map and forward resource bound. For each
side, only an exhausted terminal needs an extra witness. The reverse witness
may choose a later Source horizon, with the original admissibility and guard. -/
def CoupledRefinement.ofExhaustion (legacy : PassCorrect sl.behaviour tl.behaviour)
    (sourceProject : ∀ e n, forget (sourcePrefix e n) = sl.observe e n (se e))
    (targetProject : ∀ e n, forget (targetPrefix e n) = tl.observe e n (te e))
    (forwardExhausted : ∀ e n, tl.allowed e → sl.behaviour.Ready (legacy.envAbs e) n →
      (sourcePrefix (legacy.envAbs e) n).final = some .exhausted →
        targetPrefix e (legacy.need e n) = sourcePrefix (legacy.envAbs e) n)
    (backExhausted : ∀ e n, tl.allowed e → tl.admissible n → tl.guard e n →
      (targetPrefix e n).final = some .exhausted →
        ∃ m, sl.admissible m ∧ sl.guard (legacy.envAbs e) m ∧
          sourcePrefix (legacy.envAbs e) m = targetPrefix e n) :
    CoupledRefinement sl tl sr tr where
  legacy := legacy
  rich := {
    envSound := legacy.envSound
    envOnto := legacy.envOnto
    need := fun _ _ => legacy.need
    need_ok := by
      intro _ _ e n allowed admissible forward guard
      have ready : sl.behaviour.Ready (legacy.envAbs e) n := ⟨admissible, forward, guard⟩
      obtain ⟨⟨admissible', forward', guard'⟩, observed⟩ := legacy.need_ok e n allowed ready
      refine ⟨admissible', forward', guard', prefix_le_of_forget ?_ (forwardExhausted e n allowed ready)⟩
      change (forget (sourcePrefix (legacy.envAbs e) n)).Le (forget (targetPrefix e (legacy.need e n)))
      rw [sourceProject, targetProject]
      exact observed
    back := by
      intro _ _ e n allowed admissible guard
      by_cases exhausted : (targetPrefix e n).final = some .exhausted
      · obtain ⟨m, admissible', guard', exactPrefix⟩ := backExhausted e n allowed admissible guard exhausted
        refine ⟨m, admissible', guard', ?_⟩
        change (targetPrefix e n).Le (sourcePrefix (legacy.envAbs e) m)
        rw [exactPrefix]
        exact Prefix.Le.refl _
      · obtain ⟨m, admissible', guard', observed⟩ := legacy.back e n allowed admissible guard
        refine ⟨m, admissible', guard', prefix_le_of_forget ?_ (fun h => (exhausted h).elim)⟩
        change (forget (targetPrefix e n)).Le (forget (sourcePrefix (legacy.envAbs e) m))
        rw [targetProject, sourceProject]
        exact observed
  }
  need_eq := fun _ _ => rfl

/-- With exact projections, the rich certificate also proves the legacy
refinement with the same environment abstraction and forward resource map. -/
def CoupledRefinement.ofRich (abs : TE → SE)
    (rich : Cert (comparison sl tl sr tr abs))
    (sourceProject : ∀ e n, forget (sourcePrefix e n) = sl.observe e n (se e))
    (targetProject : ∀ e n, forget (targetPrefix e n) = tl.observe e n (te e)) :
    CoupledRefinement sl tl sr tr where
  legacy := {
    envAbs := abs
    envSound := rich.envSound
    envOnto := rich.envOnto
    need := rich.need () trivial
    need_ok := fun e n allowed ready =>
      let ⟨admissible, forward, guard, observed⟩ :=
        rich.need_ok () trivial e n allowed ready.1 ready.2.1 ready.2.2
      ⟨⟨admissible, forward, guard⟩,
        by simpa only [Policy.language, comparison, ObservationPolicy.behaviour,
            sourceProject, targetProject] using
          forget_preserves_prefix observed⟩
    back := fun e n allowed admissible guard =>
      (rich.back () trivial e n allowed admissible guard).imp fun m h =>
        ⟨h.1, h.2.1,
          by simpa only [Policy.language, comparison, ObservationPolicy.behaviour,
            sourceProject, targetProject] using
            forget_preserves_prefix h.2.2⟩
  }
  rich := rich
  need_eq := fun _ _ => rfl

end
end Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3
