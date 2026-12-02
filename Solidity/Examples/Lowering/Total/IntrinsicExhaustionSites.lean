import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-! Checks distinguishing a successful iteration followed by refusal from a
nonterminal zero horizon. These are intrinsic checks, not pipeline proofs. -/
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
    Prog.run s (.cons .assumeFalse tail) = .error .exhausted := by
  exact (seq_exhausted_iff (Stmt.runR .assumeFalse) tail.runR s).mpr
    (.inl (assumeFalse_exhausted s))

/-- Delayed refusal has an exact terminal state reachable through successful steps. -/
theorem delayed_origin :
    ∃ t, LoopPrefix (fun n : Nat => if n = 0 then .ok 1 else .error .exhausted)
      (fun _ => .ok true) 0 t ∧
      ((.ok true : TRes Bool) = .error .exhausted ∨
        (.ok true : TRes Bool) = .ok true ∧
        (if t = 0 then .ok 1 else .error .exhausted : TRes Nat) = .error .exhausted) :=
  (loop_origin_iff _ _ _).mp delayed_refusal

#print axioms litBytes_exhausted_iff
#print axioms catchData_exhausted_iff
#print axioms catchBytes_exhausted_iff
#print axioms callReceiver_exhausted_iff
#print axioms afterReceiverPrefix_exhausted_iff
#print axioms callReceiverPush_exhausted_iff
#print axioms alias_push_exhausted_iff
#print axioms pushOpAssign_exhausted_iff
#print axioms pushIncDec_exhausted_iff
#print axioms push_exhausted_iff
#print axioms pushAfterPrefix_exhausted_iff
#print axioms ite_exhausted_iff
#print axioms call_exhausted_iff
#print axioms intrinsic_loop_origin_iff
#print axioms delayed_refusal
#print axioms seq_exhausted_iff
#print axioms loop_exhausted_iff
#print axioms binders_decodeT_ends
#print axioms block_exhausted_iff
#print axioms callRec_exhausted_iff
#print axioms require_ends
#print axioms assert_ends

end Solidity.Examples.Lowering.Total.IntrinsicExhaustionSites
