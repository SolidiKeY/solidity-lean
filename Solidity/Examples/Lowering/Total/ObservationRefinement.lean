import Solidity.Correctness.Lowering.Total.ObservationRefinement

namespace Solidity.Examples.Lowering.Total.ObservationRefinement

open Solidity.Roadmap Solidity.Roadmap.G49Final Solidity.Correctness.Lowering.Total
open SemanticAdapter.DraftV3 (Policy CoupledRefinement forget)

private def taggedOutcome {α : Type} : TRes α → Option SemanticAdapter.DraftV3.Outcome
  | .error .exhausted => some .exhausted
  | result => (Observe.targetOutcome result).map .completed

private def intrinsicPolicy {C Γ} (p : Blk C Γ) :
    Policy (fun (s : State C Γ) (_ : Nat) => p.2.run s) where
  observe _ n run := ⟨[], taggedOutcome (run n)⟩
  consistent _ _ _ _ := Prefix.Le.refl _

private theorem intrinsicProject {C Γ} (p : Blk C Γ) (s : State C Γ) (n : Nat) :
    forget ((intrinsicPolicy p).observe s n (fun _ => p.2.run s)) =
      (Observe.target p).observe s n (fun _ => p.2.run s) := by
  change forget ⟨[], taggedOutcome (p.2.run s)⟩ = Observe.silent (Observe.targetOutcome (p.2.run s))
  cases p.2.run s with
  | ok _ => rfl
  | error why => cases why <;> rfl

private def intrinsicSelf {C Γ} (p : Blk C Γ) :
    CoupledRefinement (Observe.target p) (Observe.target p) (intrinsicPolicy p) (intrinsicPolicy p) :=
  CoupledRefinement.ofExhaustion (PassCorrect.refl _) (intrinsicProject p) (intrinsicProject p)
    (fun _ _ _ _ _ => rfl) (fun _ n _ _ _ _ => ⟨n, trivial, trivial, rfl⟩)

/-- The actual intrinsic false guard is exhausted at both ends. The forward
certificate keeps its original resource bound, and the backward certificate
must recover the same exhausted terminal. -/
theorem falseGuard_refines_both {C Γ} (s : State C Γ) (n : Nat) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    let c := intrinsicSelf p
    let observe (fuel : Nat) := (intrinsicPolicy p).observe s fuel (fun _ => p.2.run s)
    (observe (c.rich.need () trivial s n)).final = some .exhausted ∧
      ∃ m, (observe m).final = some .exhausted := by
  intro p c observe
  have forward := (c.rich.need_ok () trivial s n trivial trivial trivial trivial).2.2.2
  obtain ⟨m, _, _, back⟩ := c.rich.back () trivial s n trivial trivial trivial
  have actual : (observe n).final = some .exhausted := rfl
  exact ⟨congrArg Prefix.final (forward.final_eq actual),
    ⟨m, congrArg Prefix.final (back.final_eq actual)⟩⟩

-- Projecting the intrinsic false guard keeps both prefix comparisons,
-- its state abstraction, and the original forward horizon.
example {C Γ} (s : State C Γ) (n : Nat) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    let c := CoupledRefinement.ofRich id (intrinsicSelf p).rich
      (intrinsicProject p) (intrinsicProject p)
    let observe := (Observe.target p).behaviour.observe s
    c.legacy.envAbs s = s ∧ c.legacy.need s n = n ∧
      (observe n).final = none ∧ (observe n).Le (observe (c.legacy.need s n)) ∧
      ∃ m, (observe n).Le (observe m) := by
  intro p c observe
  exact ⟨rfl, rfl, rfl, (c.legacy.need_ok s n trivial ⟨trivial, trivial, trivial⟩).2,
    (c.legacy.back s n trivial trivial trivial).imp fun _ h => h.2.2⟩

end Solidity.Examples.Lowering.Total.ObservationRefinement
