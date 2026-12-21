import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

namespace Solidity.Examples.Lowering.Total.ObservationRefinement

open Solidity.Roadmap Solidity.Roadmap.G49Final Solidity.Correctness.Lowering.Total
open SemanticAdapter.DraftV3 (CoupledRefinement forget annotatedSource annotatedSource_exhausted
  annotatedOrdinary annotatedOrdinary_ofSource intrinsicTarget intrinsicTarget_forget
  intrinsicTarget_exhausted)

private def intrinsicSelf {C Γ} (p : Blk C Γ) :
    CoupledRefinement (Observe.target p) (Observe.target p) (intrinsicTarget p) (intrinsicTarget p) :=
  CoupledRefinement.ofExhaustion (PassCorrect.refl _) (intrinsicTarget_forget p) (intrinsicTarget_forget p)
    (fun _ _ _ _ _ => rfl) (fun _ n _ _ _ _ => ⟨n, trivial, trivial, rfl⟩)

/-- The actual intrinsic false guard is exhausted at both ends. The forward
certificate keeps its original resource bound, and the backward certificate
must recover the same exhausted terminal. -/
theorem falseGuard_refines_both {C Γ} (s : State C Γ) (n : Nat) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    let c := intrinsicSelf p
    let observe (fuel : Nat) := (intrinsicTarget p).observe s fuel (fun _ => p.2.run s)
    (observe (c.rich.need () trivial s n)).final = some .exhausted ∧
      ∃ m, (observe m).final = some .exhausted := by
  intro p c observe
  have forward := (c.rich.need_ok () trivial s n trivial trivial trivial trivial).2.2.2
  obtain ⟨m, _, _, back⟩ := c.rich.back () trivial s n trivial trivial trivial
  have actual : (observe n).final = some .exhausted :=
    (intrinsicTarget_exhausted p s n).mpr rfl
  exact ⟨congrArg Prefix.final (forward.final_eq actual),
    ⟨m, congrArg Prefix.final (back.final_eq actual)⟩⟩

-- Projecting the intrinsic false guard keeps both prefix comparisons,
-- its state abstraction, and the original forward horizon.
example {C Γ} (s : State C Γ) (n : Nat) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    let c := CoupledRefinement.ofRich id (intrinsicSelf p).rich
      (intrinsicTarget_forget p) (intrinsicTarget_forget p)
    let observe := (Observe.target p).behaviour.observe s
    c.legacy.envAbs s = s ∧ c.legacy.need s n = n ∧
      (observe n).final = none ∧ (observe n).Le (observe (c.legacy.need s n)) ∧
      ∃ m, (observe n).Le (observe m) := by
  intro p c observe
  exact ⟨rfl, rfl, rfl, (c.legacy.need_ok s n trivial ⟨trivial, trivial, trivial⟩).2,
    (c.legacy.back s n trivial trivial trivial).imp fun _ h => h.2.2⟩

-- A literal false assumption produces an explicit refusal for arbitrary
-- execution inputs after its guard has enough fuel.
example (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    let a := (LoopExhaustionReference.Program.ofSource s).assume "guard" (.bool false)
    let rich k := (annotatedSource a).observe e k (LoopExhaustionReference.execute a e)
    let ordinary k := (annotatedOrdinary a).observe e k (LoopExhaustionReference.execute a e)
    (rich 0).final = none ∧ (rich 1).final = none ∧ (rich (n + 2)).final = some .exhausted ∧
      (ordinary (n + 2)).final = none ∧
      (annotatedOrdinary (LoopExhaustionReference.Program.ofSource s)).observe e n
        (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
          (Observe.source s).observe e n e.result := by
  intro a rich ordinary
  have run := LoopExhaustionReference.assume_false e.glob e.frame 1 e.nps e.placeholder
    "guard" (.bool false) (.legacy s.items) e.initial.1 (.nil, e.initial.2) e.plan
    e.calldataKnown [] e.initial
    (LoopExhaustionReference.guardRun_bool e.glob e.frame false e.plan e.calldataKnown e.initial)
  have refused : LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute a e 2) :=
    ⟨_, congrArg Prod.fst run⟩
  have visible : (rich (n + 2)).final = some .exhausted :=
    (annotatedSource_exhausted a e (n + 2)).mpr
      (LoopExhaustionReference.exhausted_mono a e (by omega) refused)
  refine ⟨rfl, rfl, visible, ?_, annotatedOrdinary_ofSource s e n⟩
  change (forget (rich (n + 2))).final = none
  simp [forget, visible]

end Solidity.Examples.Lowering.Total.ObservationRefinement
