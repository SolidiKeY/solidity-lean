import Solidity.Correctness.Lowering.Total.SemanticAdapter.Stage1
import Solidity.Correctness.Lowering.Total.RecursiveObservationRefinement

/-! Interface checks for the Stage 1 policy statement. The landed annotated,
recursive and intrinsic policies discharge their side laws with the existing
laws, and an intrinsic self-certificate on a real false guard exercises both
directions of the interface.
No full Stage 1 instance, association or canonical binding is supplied. -/
namespace Solidity.Examples.Lowering.Total.SemanticAdapter.Stage1

open Solidity.Roadmap Solidity.Roadmap.G49Final Solidity.Correctness.Lowering.Total
open SemanticAdapter.DraftV3 (Policy CoupledRefinement forget forget_preserves_prefix
  annotatedSource annotatedSource_exhausted annotatedOrdinary annotatedOrdinary_ofSource
  intrinsicTarget intrinsicTarget_forget intrinsicTarget_exhausted)
open SemanticAdapter.Stage1

/-- The annotated Source policy: all frames and horizons, exhaustion read from
the annotated Source executor alone. -/
theorem annotated_laws (a : LoopExhaustionReference.Program) :
    SideLaws (annotatedSource a) (annotatedOrdinary a)
      (fun e n => LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute a e n)) :=
  ⟨fun _ => trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, fun _ _ => rfl,
    annotatedSource_exhausted a⟩

/-- The intrinsic policy: exhaustion is the actual intrinsic run's. -/
theorem intrinsic_laws {C Γ} (p : Blk C Γ) :
    SideLaws (intrinsicTarget p) (Observe.target p) (fun t _ => p.2.run t = .error .exhausted) :=
  ⟨fun _ => trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, intrinsicTarget_forget p,
    intrinsicTarget_exhausted p⟩

/-- The legacy alphabet of the recursive terminal policy, at every frame. -/
private def recursiveOrdinary (s : SourceProgram)
    (decorate : (e : SourceExecution s) → LoopExhaustionReference.Recursive.Decoration s e) :
    ObservationPolicy (fun e n => LoopExhaustionReference.Recursive.execute (decorate e) n) where
  allowed _ := True
  admissible _ := True
  forward _ _ := True
  guard _ _ := True
  observe e n run := forget ((SemanticAdapter.DraftV3.RecursiveObservation.policy s decorate).observe e n run)
  consistent e n m le :=
    forget_preserves_prefix ((SemanticAdapter.DraftV3.RecursiveObservation.policy s decorate).consistent e n m le)

/-- The landed recursive policy meets the same side laws for independent
decorations of every complete execution. -/
theorem recursive_laws (s : SourceProgram)
    (decorate : (e : SourceExecution s) → LoopExhaustionReference.Recursive.Decoration s e) :
    SideLaws (SemanticAdapter.DraftV3.RecursiveObservation.policy s decorate)
      (recursiveOrdinary s decorate)
      (fun e n => LoopExhaustionReference.Recursive.Exhausted (decorate e) n) :=
  ⟨fun _ => trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, fun _ _ => rfl,
    fun e n => SemanticAdapter.DraftV3.RecursiveObservation.terminal_exhausted_iff (decorate e) n⟩

/-- The legacy projection equations hold for the annotated policy against the
frozen Boundary Source policy. -/
example (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    LoopExhaustionReference.forget
        (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e n) =
      some (e.result n) ∧
    (annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).observe e n
        (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
      (Observe.source s).observe e n e.result :=
  ⟨LoopExhaustionReference.legacy_compatibility s e n, annotatedOrdinary_ofSource s e n⟩

private def intrinsicSelf {C Γ} (p : Blk C Γ) :
    CoupledRefinement (Observe.target p) (Observe.target p) (intrinsicTarget p) (intrinsicTarget p) :=
  CoupledRefinement.ofExhaustion (PassCorrect.refl _) (intrinsicTarget_forget p) (intrinsicTarget_forget p)
    (fun _ _ _ _ _ => rfl) (fun _ n _ _ _ _ => ⟨n, trivial, trivial, rfl⟩)

/-- Both Stage 1 directions on the actual intrinsic false guard, through a
target self-certificate (identity translation, not a Source certificate): the
forward direction keeps the shared resource map and the exhausted terminal,
and the backward direction recovers the exhausted terminal; the shared
abstraction is sound and onto. -/
theorem falseGuard_both {C Γ} (t : State C Γ) (n : Nat) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    let c := intrinsicSelf p
    let observe (k : Nat) := (intrinsicTarget p).observe t k (fun _ => p.2.run t)
    c.legacy.need t n = n ∧ (observe (c.legacy.need t n)).final = some .exhausted ∧
      (∃ m, (observe m).final = some .exhausted) ∧
      (Observe.target p).allowed (c.legacy.envAbs t) ∧
      ∃ t', (Observe.target p).allowed t' ∧ c.legacy.envAbs t' = t := by
  intro p c observe
  have actual : (observe n).final = some .exhausted :=
    (intrinsicTarget_exhausted p t n).mpr rfl
  have fwd := (forward c t n trivial ⟨trivial, trivial, trivial⟩).2
  obtain ⟨m, _, _, bwd⟩ := back c t n trivial trivial trivial
  exact ⟨rfl, congrArg Prefix.final (fwd.final_eq actual),
    ⟨m, congrArg Prefix.final (bwd.final_eq actual)⟩, envSound c t trivial, envOnto c t trivial⟩

-- An exhausted terminal of the actual run has no legacy terminal.
example {C Γ} (t : State C Γ) (n : Nat) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    ((Observe.target p).observe t n (fun _ => p.2.run t)).final = none :=
  (intrinsic_laws _).exhausted_forget rfl

-- A completed intrinsic terminal stays ordinary and is not exhausted, and both
-- families of the recursive policy have consistent ordered event prefixes.
example {C Γ} (p : Blk C Γ) (t : State C Γ) (n : Nat) (o : Roadmap.Outcome)
    (seen : ((intrinsicTarget p).observe t n (fun _ => p.2.run t)).final = some (.completed o)) :
    ((Observe.target p).observe t n (fun _ => p.2.run t)).final = some o ∧
      p.2.run t ≠ .error .exhausted :=
  (intrinsic_laws p).completed seen

example (s : SourceProgram)
    (decorate : (e : SourceExecution s) → LoopExhaustionReference.Recursive.Decoration s e)
    (e : SourceExecution s) :
    Prefixes.Consistent (fun n => (SemanticAdapter.DraftV3.RecursiveObservation.policy s decorate).observe
        e n (fun k => LoopExhaustionReference.Recursive.execute (decorate e) k)) ∧
      Prefixes.Consistent (fun n => (recursiveOrdinary s decorate).observe
        e n (fun k => LoopExhaustionReference.Recursive.execute (decorate e) k)) :=
  ⟨(recursive_laws s decorate).richConsistent e, (recursive_laws s decorate).ordinaryConsistent e⟩

#check @Statement.admission
#check @Statement.legacyPolicy
#check @Statement.refinement
#check @ofProposed
#check @ofRetained

end Solidity.Examples.Lowering.Total.SemanticAdapter.Stage1
