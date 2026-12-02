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


/-- Quotation depth does not mask refusal in a successfully entered recursive call. -/
theorem recursive_refusal {C Γ Δ ps rs} (f : Name) (depth : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Δ) (s : State C Γ) (a : TEnv C s.H ps)
    (ha : args.evalT s = .ok a) :
    Stmt.run s (.callRec f depth args ret (fun _ => .cons .assumeFalse .nil)) =
      .error .exhausted := by
  apply (callRec_exhausted_iff f depth args ret _ s).mpr
  exact ⟨a, ha, rfl⟩

/-- Even arbitrary revert payload expressions cannot be exhaustion producers. -/
theorem revert_payload_not_exhausted {C Γ} (d : List (RevPart C Γ)) (s : State C Γ) :
    Stmt.run s (.revertData d) ≠ .error .exhausted :=
  (atomicNonproducer_ends (.revertData d) trivial s).2

/-- An unset storage alias is not a capacity-refusal site. -/
theorem unset_alias_not_exhausted {C Γ} (R : RefTy) (s : State C Γ) :
    TRun.declStorage R none s ≠ .error .exhausted :=
  fun h => (declStorage_exhausted_iff R none s).mp h

/-- A diverging self callee does not select any catch-origin predicate. -/
theorem diverging_self_no_origin {C Γ ρ κ ps Γf} (call : ExtCall C Γ)
    (rets : Binders ρ) (code : CodeBinder κ) (args : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) (body : TStep C (ρ ++ ps) Γf) (s : State C Γ)
    (hn : (call.addr.evalT s).1 ≠ 0)
    (he : (call.addr.evalT s).1 = s.tx.selfAddress.1)
    (hd : TRun.call args (.rets rets.toRet) hs body s = .error .diverge) :
    ¬ tryOrigin call rets code args hs body true
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) s := by
  simp only [tryOrigin, hn, he, decide_true, Bool.and_self, if_true, hd, ite_self, not_false_eq_true]

#print axioms atomicNonproducer_ends
#print axioms arhs_exhausted_iff
#print axioms tryCall_origin_iff
#print axioms recursive_refusal


/-- Rebinding an alias to an existing path cannot refuse for capacity. -/
theorem path_rebind_not_exhausted {C Γ R} (i : Idx Γ (.alias R))
    (p : SPath C Γ (.ref R)) (s : State C Γ) :
    TRun.rebind i (.path p) s ≠ .error .exhausted := by
  intro h
  exact (arhs_exhausted_iff (.path p) s).mp ((rebind_exhausted_iff i (.path p) s).mp h)

/-- The delegated assignment push refuses before updating its destination. -/
theorem assignment_push_full {C Γ p} (i : Idx Γ (.val p))
    (b : SPath C Γ (.array (.prim p))) (s : State C Γ) (ref : SRef C (.ref (.array (.prim p))))
    (hr : b.resolveT s = .ok ref) (hf : s.storage.full ref = true) :
    TRun.assignLocalPush i b s = .error .exhausted := by
  apply (assignLocalPush_exhausted_iff i b s).mpr
  exact (push_exhausted_iff b none s).mpr ⟨ref, hr, none, rfl, hf⟩

/-- A receiver pop is not confused with its push counterpart. -/
theorem receiver_pop_not_exhausted {C Γ E} (b : SPath C Γ (.array E)) (s : State C Γ) :
    TRun.receiverOp .pop b s ≠ .error .exhausted :=
  fun h => (receiverOp_exhausted_iff .pop b s).mp h


theorem recursive_origin_frame {C Γ Δ ps rs} (f : Name) (d : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Δ) (s : State C Γ) (a : TEnv C s.H ps) (ha : args.evalT s = .ok a) :
    ∃ b, args.evalT s = .ok b ∧ ProgOrigin (.cons .assumeFalse .nil)
      (ret.enterT (s.withEnv b)).st :=
  (origin_callRec_iff f d args ret _ s).mp
    ((stmt_exhausted_iff_origin _ s).mp (recursive_refusal f d args ret s a ha))
theorem refused_origin_path {C Γ Δ} (s : State C Γ) (tail : Prog C Γ Δ) :
    StmtOrigin .assumeFalse s ∨ ∃ o, Stmt.run s .assumeFalse = .ok o ∧ ProgOrigin tail o.st :=
  (origin_cons_iff .assumeFalse tail s).mp
    ((prog_exhausted_iff_origin _ s).mp (refused_prefix s tail))
#print axioms stmt_exhausted_iff_origin
#print axioms prog_exhausted_iff_origin

end Solidity.Examples.Lowering.Total.IntrinsicExhaustionSites
