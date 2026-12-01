import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-! Checks distinguishing a successful iteration followed by refusal from a
loop with no terminal result. These are intrinsic checks, not pipeline proofs. -/
namespace Solidity.Examples.Lowering.Total.IntrinsicExhaustionSites

open Correctness.Lowering.Total.IntrinsicExhaustionSites

/-- The first iteration succeeds; exhaustion belongs to the second body step. -/
theorem delayed_refusal :
    TLoop.run (fun n : Nat => if n = 0 then .ok 1 else .error .exhausted)
      (fun _ => .ok true) 0 = .error .exhausted := by
  apply TLoop.run_of_iterN (n := 2)
  rfl

/-- A zero horizon is not a terminal exhaustion witness, even for this loop. -/
theorem zero_is_not_exhaustion {α : Type} (body : α → TRes α)
    (cond : α → TRes Bool) (s : α) :
    TLoop.iterN body cond 0 s ≠ .inr (.error .exhausted) := by
  intro h
  cases h

/-- A refused statement prevents its tail from being executed. -/
theorem refused_prefix {C Γ Δ} (s : State C Γ) (tail : Prog C Γ Δ) :
    Prog.run s (.cons .assumeFalse tail) = .error .exhausted := rfl

#print axioms delayed_refusal
#print axioms seq_exhausted_iff
#print axioms loop_exhausted_iff

end Solidity.Examples.Lowering.Total.IntrinsicExhaustionSites
