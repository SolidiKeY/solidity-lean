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

private def translateTerminal : Roadmap.Outcome ⊕ Unit → Outcome
  | .inl result => .completed result
  | .inr _ => .exhausted

private def translatePrefix (p : Prefix Event (Roadmap.Outcome ⊕ Unit)) : Prefix Event Outcome :=
  ⟨p.events, p.final.map translateTerminal⟩

/-- Observe the annotated Source evaluator at the requested horizon. Its
terminal comes from the actual result, including a checked assumption refusal. -/
def annotatedSource (a : LoopExhaustionReference.Program) :
    Policy (LoopExhaustionReference.execute a) where
  observe _ n run := translatePrefix ⟨[], LoopExhaustionReference.terminal (run n)⟩
  consistent e n m le := by
    have observed := LoopExhaustionReference.observe_consistent a e n m le
    change (translatePrefix (LoopExhaustionReference.observe a e n)).Le
      (translatePrefix (LoopExhaustionReference.observe a e m))
    exact ⟨observed.1, observed.2.elim
      (fun pending => .inl (by simp [translatePrefix, pending]))
      (fun equal => .inr (congrArg translatePrefix equal))⟩

theorem annotatedSource_exhausted (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    ((annotatedSource a).observe e n (LoopExhaustionReference.execute a e)).final = some .exhausted ↔
      LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute a e n) := by
  rw [← LoopExhaustionReference.observe_exhausted a e n]
  change ((LoopExhaustionReference.observe a e n).final.map translateTerminal =
    some .exhausted) ↔ _
  cases tag : (LoopExhaustionReference.observe a e n).final with
  | none => simp
  | some terminal => cases terminal <;> simp [translateTerminal]

/-- The legacy alphabet applied to the annotated evaluator. All Source
frames and horizons are admitted by this policy. -/
def annotatedOrdinary (a : LoopExhaustionReference.Program) :
    ObservationPolicy (LoopExhaustionReference.execute a) where
  allowed _ := True
  admissible _ := True
  forward _ _ := True
  guard _ _ := True
  observe e n run := forget ((annotatedSource a).observe e n run)
  consistent e n m le := forget_preserves_prefix ((annotatedSource a).consistent e n m le)

private theorem annotatedOrdinary_ofSource_current (s : SourceProgram)
    (e : SourceExecution s) (n : Nat) :
    (annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).observe e n
        (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
      Observe.silent (Observe.sourceOutcome (e.result n).1) := by
  change forget (translatePrefix ⟨[], LoopExhaustionReference.terminal
    (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e n)⟩) = _
  rw [LoopExhaustionReference.execute_ofSource]
  rcases e.result n with ⟨result, state⟩
  cases result with
  | ok => rfl
  | error why => cases why <;> rfl

/-- For an unannotated program, consistency makes the observation at the
current horizon equal to the first-completion observation. -/
theorem annotatedOrdinary_ofSource (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    (annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).observe e n
        (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
      (Observe.source s).observe e n e.result := by
  let f := fun k => Observe.sourceOutcome (e.result k).1
  have stable {i j : Nat} {o : Roadmap.Outcome} (le : i ≤ j) (seen : f i = some o) :
      f j = some o := by
    have monotone := (annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).consistent e i j le
    change ((annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).observe e i
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e)).Le
      ((annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).observe e j
        (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e)) at monotone
    rw [annotatedOrdinary_ofSource_current s e i, annotatedOrdinary_ofSource_current s e j] at monotone
    have same := monotone.final_eq (show (Observe.silent (f i)).final = some o from seen)
    exact (congrArg Prefix.final same).trans seen
  have first {k : Nat} : Observe.first f k = f k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Observe.first, ih]
      cases previous : f k with
      | none => rfl
      | some o => exact (stable (Nat.le_succ k) previous).symm
  rw [annotatedOrdinary_ofSource_current]
  change Observe.silent (f n) = Observe.silent (Observe.first f n)
  rw [first]

private def intrinsicOutcome {α : Type} : TRes α → Option Outcome
  | .error .exhausted => some .exhausted
  | result => (Observe.targetOutcome result).map .completed

/-- The intrinsic execution has one result at every observation horizon. -/
def intrinsicTarget {C Γ} (p : Blk C Γ) :
    Policy (fun (t : State C Γ) (_ : Nat) => p.2.run t) where
  observe _ n run := ⟨[], intrinsicOutcome (run n)⟩
  consistent _ _ _ _ := Prefix.Le.refl _

theorem intrinsicTarget_forget {C Γ} (p : Blk C Γ) (t : State C Γ) (n : Nat) :
    forget ((intrinsicTarget p).observe t n (fun _ => p.2.run t)) =
      (Observe.target p).observe t n (fun _ => p.2.run t) := by
  cases p.2.run t with
  | ok => rfl
  | error why => cases why <;> rfl

theorem intrinsicTarget_exhausted {C Γ} (p : Blk C Γ) (t : State C Γ) (n : Nat) :
    ((intrinsicTarget p).observe t n (fun _ => p.2.run t)).final = some .exhausted ↔
      p.2.run t = .error .exhausted := by
  cases h : p.2.run t with
  | ok => simp [intrinsicTarget, intrinsicOutcome, Observe.targetOutcome]
  | error why => cases why <;> simp [intrinsicTarget, intrinsicOutcome, Observe.targetOutcome]

end Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3
