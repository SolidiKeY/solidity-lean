import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes

/-! Checks distinguishing a successful iteration followed by refusal from a
nonterminal zero horizon. The pipeline controls preserve exact emitted programs; finite Source timeout
remains distinct from intrinsic exhaustion. -/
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


/-- A finite Source timeout can accompany intrinsic non-exhaustion. The next
Source horizon succeeds with the entire state; no bridge premise is assumed. -/
theorem finite_timeout_without_intrinsic_origin {E R M k Γ C Δ}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (ls : Source.Locals E.layout Γ) (st : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (t : State C Δ) :
    (Source.execItems G F 0 nps ph
      (Source.RItems.nil : Source.RItems E R M k Γ Γ) ls plan known).run st =
        (.error .timeout, st) ∧
    (Source.execItems G F 1 nps ph
      (Source.RItems.nil : Source.RItems E R M k Γ Γ) ls plan known).run st =
        (.ok (.normal ls), st) ∧
    ¬ ProgOrigin (.nil : Prog C Δ Δ) t := by
  refine ⟨rfl, ?_, ?_⟩
  · rfl
  · intro h
    exact h

/-- A bare self revert selects the catch-all, even if the Error handler differs. -/
theorem self_bare_revert_selects_other {C Γ ρ κ ps Γf}
    (call : ExtCall C Γ) (rets : Binders ρ) (code : CodeBinder κ)
    (args : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) (body : TStep C (ρ ++ ps) Γf)
    (P0 : State C (ρ ++ Γ) → Prop) (P1 : State C Γ → Prop)
    (P2 : State C (κ ++ Γ) → Prop) (P3 : State C Γ → Prop)
    (Ps : State C (ρ ++ ps) → Prop) (s : State C Γ)
    (hn : (call.addr.evalT s).1 ≠ 0)
    (he : (call.addr.evalT s).1 = s.tx.selfAddress.1)
    (hr : TRun.call args (.rets rets.toRet) hs body s = .error .revert) :
    tryOrigin call rets code args hs body true P0 P1 P2 P3 Ps s ↔ P3 s := by
  unfold tryOrigin
  rw [if_neg hn]
  simp only [he, decide_true, Bool.and_self, if_true, hr, ite_self]

/-- Malformed successful external return data never enters any handler,
even when every potential handler and callee predicate is true. -/
theorem external_bad_return_no_origin {C Γ ρ κ ps Γf}
    (call : ExtCall C Γ) (rets : Binders ρ) (code : CodeBinder κ)
    (args : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) (body : TStep C (ρ ++ ps) Γf)
    (self : Bool) (s : State C Γ) (vs : List Semantics.Word) (halt : THalt)
    (hn : (call.addr.evalT s).1 ≠ 0)
    (he : (self && decide ((call.addr.evalT s).1 = s.tx.selfAddress.1)) = false)
    (hl : Semantics.lookupBy (call.keyT s) s.tx.ext = some (.ok vs))
    (hd : rets.decodeT (C := C) (H := s.H) vs = .error halt) :
    ¬ tryOrigin call rets code args hs body self
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) s := by
  simp only [tryOrigin, hn, if_false, he, Bool.false_eq_true, hl, hd, not_false_eq_true]

/-- Loop extraction reaches the actual nested syntax origin after a finite
successful prefix, retaining local drops and every heap extension. -/
theorem loop_origin_frame {C Γ Δ} (ann : LoopAnn C Γ) (c : Val C Γ .bool)
    (body : Prog C Γ Δ) (s : State C Γ)
    (h : Stmt.run s (.loop ann c body) = .error .exhausted) :
    ∃ t : Out C s.H Γ,
      LoopPrefix
        (fun o : Out C s.H Γ => (body.runR o.st).map fun u => ⟨u.st.drop body.ext, o.ext.trans u.ext⟩)
        (fun o => c.evalT o.st) ⟨s, List.prefix_refl _⟩ t ∧
      c.evalT t.st = .ok true ∧ ProgOrigin body t.st :=
  (stmt_exhausted_iff_origin (.loop ann c body) s).mp h

/-- Conversely the exact reached body origin reconstructs loop exhaustion. -/
theorem loop_origin_reconstruct {C Γ Δ} (ann : LoopAnn C Γ) (c : Val C Γ .bool)
    (body : Prog C Γ Δ) (s : State C Γ) (t : Out C s.H Γ)
    (hp : LoopPrefix
      (fun o : Out C s.H Γ => (body.runR o.st).map fun u => ⟨u.st.drop body.ext, o.ext.trans u.ext⟩)
      (fun o => c.evalT o.st) ⟨s, List.prefix_refl _⟩ t)
    (hc : c.evalT t.st = .ok true) (ho : ProgOrigin body t.st) :
    Stmt.run s (.loop ann c body) = .error .exhausted :=
  (stmt_exhausted_iff_origin (.loop ann c body) s).mpr ⟨t, hp, hc, ho⟩

/-- A successful true condition retains exactly the chosen child's origin. -/
theorem true_condition_origin {C Γ Δ Ω} (c : Val C Γ .bool)
    (thn : Prog C Γ Δ) (els : Prog C Γ Ω) (s : State C Γ)
    (hc : c.evalT s = .ok true) :
    StmtOrigin (.ite c thn els) s ↔ ProgOrigin thn s := by
  change (∃ v, c.evalT s = .ok v ∧
    (if boolT v then ProgOrigin thn s else ProgOrigin els s)) ↔ ProgOrigin thn s
  simp only [hc, Except.ok.injEq, exists_eq_left', boolT, if_true]

/-- Refusal in a branch that was not selected is not an execution origin. -/
theorem unselected_refusal_no_origin {C Γ} (c : Val C Γ .bool) (s : State C Γ)
    (hc : c.evalT s = .ok false) :
    ¬ StmtOrigin (.ite c (.cons .assumeFalse .nil) .nil) s := by
  change ¬ (∃ v, c.evalT s = .ok v ∧
    (if boolT v then ProgOrigin (.cons .assumeFalse .nil) s else False))
  simp only [hc, Except.ok.injEq, exists_eq_left', boolT, Bool.false_eq_true, if_false,
    not_false_eq_true]

#print axioms finite_timeout_without_intrinsic_origin
#print axioms self_bare_revert_selects_other
#print axioms external_bad_return_no_origin
#print axioms loop_origin_frame
#print axioms loop_origin_reconstruct
#print axioms true_condition_origin
#print axioms unselected_refusal_no_origin

open Correctness.Lowering.Total Solidity.ExecutionObservation

/-- An arbitrary successful pipeline retains its exact observation and recovers
both directions of origin extraction, without a new Request admission premise. -/
theorem pipeline_roundtrip {r : Request} {o : ProductionOutput}
    {after : Correctness.Lowering.Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} (hp : r.pipeline o after parts p)
    (s : State r.contract r.context.ctx) :
    PipelineObservation r o after parts p s (execute p.2 s) ∧
      (Exhausted (execute p.2 s) ↔ ProgOrigin p.2 s) :=
  ⟨pipelineObservation_execute hp s,
    (pipelineObservation_execute hp s).exhausted_iff_origin⟩

/-- A consumer can recover the exact emitted program's complete result, including
success state/heap-extension and every error payload, from the certificate. -/
theorem pipeline_result_roundtrip {r : Request} {o : ProductionOutput}
    {after : Correctness.Lowering.Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} {s : State r.contract r.context.ctx}
    {obs : Observation r.contract s.H p.1}
    (h : PipelineObservation r o after parts p s obs)
    (result : TRes (Out r.contract s.H p.1)) :
    r.pipeline o after parts p ∧ obs = execute p.2 s ∧
      (obs.result = result ↔ p.2.run s = result) :=
  ⟨h.pipeline, ((pipelineObservation_iff r o after parts p s obs).mp h).2,
    h.result_iff result⟩

/-- Refusal's origin does not erase the difference from panic, divergence,
ordinary revert or revert with any payload. -/
theorem refusal_distinct_halts {C Γ} (s : State C Γ) (bytes : List UInt8) :
    let p : Prog C Γ Γ := .cons .assumeFalse .nil
    p.run s ≠ .error .panic ∧ p.run s ≠ .error .diverge ∧
      p.run s ≠ .error .revert ∧ p.run s ≠ .error (.revertWith bytes) := by
  have h : ProgOrigin (.cons .assumeFalse .nil : Prog C Γ Γ) s :=
    (execution_exhausted_iff_origin _ s).mp rfl
  exact ⟨origin_excludes_other_halt h (by decide),
    origin_excludes_other_halt h (by decide), origin_excludes_other_halt h (by decide),
    origin_excludes_other_halt h (by intro eq; cases eq)⟩

#print axioms pipelineObservation_iff
#print axioms PipelineObservation.exhausted_iff_origin
#print axioms PipelineObservation.result_iff

end Solidity.Examples.Lowering.Total.IntrinsicExhaustionSites
