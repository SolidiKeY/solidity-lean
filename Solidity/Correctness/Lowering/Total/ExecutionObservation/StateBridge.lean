import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.AssumptionV2.EventApproximation.Callbacks

/-! Complete terminal-state correspondence and ordered Source events (eo-state-bridge), additive
over the frozen `Simulation.Final` and both `Matches`. The closed recursive family's event-prefix
monotonicity is the one named hypothesis `hEv : EventPrefixMonotone`; it is not proved here. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge

open Solidity.Source (panicData)

/-- A Source terminal view: any ordinary result, or an assumption refusal, with its full state. -/
inductive View (E : Source.Env) (Γ Δ : Source.RCtx) where
  | ordinary (result : Source.ExecutionObservation.Result E Γ Δ)
  | refused (state : Source.Locals E.layout [] × Source.St E)

namespace View
variable {E : Source.Env} {Γ Δ : Source.RCtx}

/-- The complete retained state (with its ordered events), also on failure and refusal. -/
def state : View E Γ Δ → Source.Locals E.layout [] × Source.St E
  | .ordinary result => result.2
  | .refused state => state

/-- Finite timeout of this horizon only; not refusal and not divergence. -/
def TimedOut : View E Γ Δ → Prop
  | .ordinary result => result.1 = .error .timeout
  | .refused _ => False

/-- View of an actual annotated reference result, through its own `forget`. -/
def ofSegment (r : LoopExhaustionReference.Result E Γ Δ) : View E Γ Δ :=
  match LoopExhaustionReference.forget r with
  | some found => .ordinary found
  | none => .refused r.2

/-- View of an actual closed recursive result, through its own `forget`. -/
def ofRecursive (r : Source.AssumptionV2.Result E [] (Source.Out E.layout Γ Δ)) : View E Γ Δ :=
  match Source.AssumptionV2.AM.forget r with
  | some found => .ordinary found
  | none => .refused r.2

theorem ofSegment_state (r : LoopExhaustionReference.Result E Γ Δ) : (ofSegment r).state = r.2 := by
  rcases r with ⟨(why | receipt) | value, state⟩ <;> rfl
theorem ofSegment_refused_iff (r : LoopExhaustionReference.Result E Γ Δ) :
    (∃ state, ofSegment r = .refused state) ↔ LoopExhaustionReference.Exhausted r := by
  rcases r with ⟨(why | receipt) | value, state⟩ <;>
    simp [ofSegment, LoopExhaustionReference.forget, LoopExhaustionReference.Exhausted]
theorem ofSegment_ordinary_iff (r : LoopExhaustionReference.Result E Γ Δ)
    (result : Source.ExecutionObservation.Result E Γ Δ) :
    ofSegment r = .ordinary result ↔ LoopExhaustionReference.forget r = some result := by
  rcases r with ⟨(why | receipt) | value, state⟩ <;> simp [ofSegment, LoopExhaustionReference.forget]
theorem ofSegment_timedOut_iff (r : LoopExhaustionReference.Result E Γ Δ) :
    (ofSegment r).TimedOut ↔ LoopExhaustionReference.TimedOut r := by
  rcases r with ⟨(why | receipt) | value, state⟩ <;>
    simp [ofSegment, TimedOut, LoopExhaustionReference.forget, LoopExhaustionReference.TimedOut]

/-- The view reads only the fuel-independent snapshot of a reference result. -/
theorem ofSegment_eq_of_snapshot {a b : LoopExhaustionReference.Result E Γ Δ}
    (same : LoopExhaustionReference.snapshot a = LoopExhaustionReference.snapshot b) :
    ofSegment a = ofSegment b := by
  rcases a with ⟨(ha | qa) | va, sa⟩ <;> rcases b with ⟨(hb | qb) | vb, sb⟩ <;>
    first | (cases same; rfl) | (cases (congrArg Prod.snd same : sa = sb); rfl) | cases same

end View

section Correspondence
variable {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}

/-- **The complete correspondence of one matched run pair.** Success: final locals related
through `m'` (or, on `return`, the entry locals restored at scope exit through the context
extension) and final globals by `rel.glob` (storage, balances and heap agree as far as the
caller's relation says). Failure: exactly the Source revert data, or a panic whose `code` the
Source data encodes (the intrinsic halt has none). A finite timeout corresponds to divergence
and a refusal to exhaustion only; a stuck run or escaping jump to nothing. -/
inductive Corresponds (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (G : Source.Glob s.env) (F : Source.Fr) :
    View s.env s.before s.after → TRes (Out C H Δ) → Prop where
  | normal {locals state out} (hLocals : m'.Related (rel.val out.st.H) locals out.st.env)
      (hGlob : rel.glob G F state.2 out.st.glob) :
      Corresponds rel m m' emb G F (.ordinary (.ok (.normal locals), state)) (.ok out)
  | returned {locals state out} (hLocals : (m.wk emb).Related (rel.val out.st.H) locals out.st.env)
      (hGlob : rel.glob G F state.2 out.st.glob) :
      Corresponds rel m m' emb G F (.ordinary (.ok (.ret locals), state)) (.ok out)
  | revert (data state) :
      Corresponds rel m m' emb G F (.ordinary (.error (.revert data), state))
        (.error (THalt.ofData data))
  | panic (code state) :
      Corresponds rel m m' emb G F (.ordinary (.error (.revert (panicData code)), state))
        (.error .panic)
  | timeout (state) :
      Corresponds rel m m' emb G F (.ordinary (.error .timeout, state)) (.error .diverge)
  | refusal (state) : Corresponds rel m m' emb G F (.refused state) (.error .exhausted)

variable {rel : Simulation.StateRelation s.env C} {m : Lowering.V07.ContextMap s.before Γ}
  {m' : Lowering.V07.ContextMap s.after Δ} {emb : Thin Γ Δ} {G : Source.Glob s.env} {F : Source.Fr}

/-- **Source to target.** The Source view determines the target result; on ordinary views
this is the frozen `Final`, clause by clause, and a refusal corresponds to exhaustion only. -/
theorem corresponds_iff_of_source (v : View s.env s.before s.after) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb G F v tgt ↔ match v with
      | .ordinary (.ok (.normal locals), state) => ∃ out, tgt = .ok out ∧
          m'.Related (rel.val out.st.H) locals out.st.env ∧ rel.glob G F state.2 out.st.glob
      | .ordinary (.ok (.ret locals), state) => ∃ out, tgt = .ok out ∧
          (m.wk emb).Related (rel.val out.st.H) locals out.st.env ∧ rel.glob G F state.2 out.st.glob
      | .ordinary (.error (.revert data), _) =>
          tgt = .error (THalt.ofData data) ∨ (tgt = .error .panic ∧ ∃ code, data = panicData code)
      | .ordinary (.error .timeout, _) => tgt = .error .diverge
      | .refused _ => tgt = .error .exhausted
      | _ => False := by
  constructor
  · intro corresponds
    cases corresponds <;>
      first | exact ⟨_, rfl, ‹_›, ‹_›⟩ | exact .inl rfl | exact .inr ⟨rfl, _, rfl⟩ | rfl
  · rcases v with ⟨(_ | _ | _) | (_ | _ | _ | _), state⟩ | state
    all_goals first
      | exact False.elim
      | (rintro ⟨out, rfl, hLocals, hGlob⟩
         first | exact .normal hLocals hGlob | exact .returned hLocals hGlob)
      | (rintro (rfl | ⟨rfl, code, rfl⟩) <;> constructor)
      | (rintro rfl; constructor)

/-- **Target to Source**, at the new clause: target exhaustion is exactly Source refusal. -/
theorem corresponds_exhausted_iff (v : View s.env s.before s.after) :
    Corresponds rel m m' emb G F v (.error .exhausted : TRes (Out C H Δ)) ↔
      ∃ state, v = .refused state := by
  rw [corresponds_iff_of_source]
  rcases v with ⟨(data | _ | _) | (_ | _ | _ | _), state⟩ | state
  all_goals (try cases data) <;> simp [THalt.ofData]

/-- Finite timeout stays distinct: it corresponds exactly to target divergence. -/
theorem Corresponds.timedOut_iff {v : View s.env s.before s.after} {tgt : TRes (Out C H Δ)}
    (corresponds : Corresponds rel m m' emb G F v tgt) : v.TimedOut ↔ tgt = .error .diverge := by
  cases corresponds with
  | revert data => cases data <;> exact ⟨nofun, nofun⟩
  | timeout => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨nofun, nofun⟩

/-- The frozen `Final` is exactly the correspondence of an ordinary result; nothing is weakened. -/
theorem final_iff (result : SourceResult s) (tgt : TRes (Out C H Δ)) :
    Simulation.Final rel m m' emb G F result tgt ↔
      Corresponds rel m m' emb G F (.ordinary result) tgt := by
  rw [corresponds_iff_of_source]
  rcases result with ⟨(data | _ | _) | (_ | _ | _ | _), state⟩ <;> rcases tgt with halt | out <;>
    try cases halt
  all_goals simp [Simulation.Final]

/-- The lossless-observation `Matches` on the actual run pair, transported by `relation_iff`. -/
theorem matches_run_iff {Γ₀ : Ctx} (p : Blk C Γ₀) (e : SourceExecution s) (t : State C Γ₀)
    (n : Nat) (m : Lowering.V07.ContextMap s.before Γ₀) (m' : Lowering.V07.ContextMap s.after p.1)
    (emb : Thin Γ₀ p.1) :
    Matches rel m m' emb e.glob e.frame (source e n) (target p t) ↔
      Corresponds rel m m' emb e.glob e.frame (.ordinary (e.result n)) (p.2.run t) :=
  (final_iff _ _).trans (relation_iff p e t n (fun result tgt =>
    Corresponds rel m m' emb e.glob e.frame (.ordinary result) tgt))

/-- The Source state a run commits, by definition: its final state on success, the entry state
otherwise (a failure rolls back to it; a refusal or unresolved horizon has committed nothing;
no claim that a timeout rolls back). Not derived from the evaluator's `rollbackTo`: a control
compares the two. The failure state, with its events, stays in `View.state`. -/
def sourceCommitted (initial : Source.St s.env) : View s.env s.before s.after → Source.St s.env
  | .ordinary (.ok _, state) => state.2
  | _ => initial

/-- The intrinsic commit: the final globals on success; a halt has no post-state. -/
def targetCommitted (t : State C Γ) : TRes (Out C t.H Δ) → State C []
  | .ok out => out.st.glob
  | .error _ => t.glob

/-- **Observed committed state.** From `rel.glob`-related entry globals, a corresponding pair
commits `rel.glob`-related globals: the final ones on success (`Final`'s own clause), the entry
ones otherwise (by the definition of the two commits: a halted target has no other state). -/
theorem Corresponds.committed {initial : Source.St s.env} {t : State C Γ}
    {v : View s.env s.before s.after} {tgt : TRes (Out C t.H Δ)}
    (hInitial : rel.glob G F initial t.glob) (corresponds : Corresponds rel m m' emb G F v tgt) :
    rel.glob G F (sourceCommitted initial v) (targetCommitted t tgt) := by
  cases corresponds with
  | normal hLocals hGlob => exact hGlob
  | returned hLocals hGlob => exact hGlob
  | _ => exact hInitial

open AnnotationInputProposal (execute) in
/-- Through a literal-true annotation the view is the complete legacy result one horizon
earlier (`true_legacy_result`), so both true-annotation matchings (`true_legacy_matches_iff`,
`true_legacy_final_iff`) are the complete correspondence of the actual Source execution. -/
theorem true_legacy_corresponds (spec : AnnotationInputProposal.Specification) (label : String)
    (e : SourceExecution s) (n : Nat) (tgt : TRes (Out C H Δ)) :
    let a := (LoopExhaustionReference.Program.ofSource s).assume label (.bool true)
    View.ofSegment (execute a e (n + 1)) = .ordinary (e.result n) ∧
    (AnnotationInputProposal.Matches spec a rel m m' emb e (n + 1) tgt ↔
      Corresponds rel m m' emb e.glob e.frame (.ordinary (e.result n)) tgt) ∧
    ((∃ ordinary, LoopExhaustionReference.forget (execute a e (n + 1)) = some ordinary ∧
        Simulation.Final (s := s) rel m m' emb e.glob e.frame ordinary tgt) ↔
      Corresponds rel m m' emb e.glob e.frame (.ordinary (e.result n)) tgt) :=
  ⟨by simp only [AnnotationInputProposal.true_legacy_result, View.ofSegment,
      LoopExhaustionReference.forget_inject],
    (AnnotationInputProposal.true_legacy_matches_iff spec s label e n rel m m' emb tgt).trans
      (final_iff _ _),
    (AnnotationInputProposal.true_legacy_final_iff s label e n rel m m' emb tgt).trans
      (final_iff _ _)⟩

end Correspondence

section Annotated
open AnnotationInputProposal (Input Env execute)
variable {C : Contract} {Γ Δ : Ctx} {H : HTy} (spec : AnnotationInputProposal.Specification)
  (a : Input) (rel : Simulation.StateRelation a.erase.env C)
  (m : Lowering.V07.ContextMap a.erase.before Γ) (m' : Lowering.V07.ContextMap a.erase.after Δ)
  (emb : Thin Γ Δ) (e : Env a) (n : Nat) (tgt : TRes (Out C H Δ))

/-- The annotated H4176 `Matches` is exactly the correspondence of the actual annotated result,
refusal against exhaustion included, for every annotated and runtime input. -/
theorem annotated_matches_iff : AnnotationInputProposal.Matches spec a rel m m' emb e n tgt ↔
    Corresponds (s := a.erase) rel m m' emb e.glob e.frame (View.ofSegment (execute a e n)) tgt := by
  by_cases exhausted : tgt = .error .exhausted
  · subst exhausted
    exact (View.ofSegment_refused_iff _).symm.trans (corresponds_exhausted_iff (s := a.erase) _).symm
  · have unfolded : AnnotationInputProposal.Matches spec a rel m m' emb e n tgt ↔
        (¬ LoopExhaustionReference.Exhausted (execute a e n) ∧
          ∃ ordinary, LoopExhaustionReference.forget (execute a e n) = some ordinary ∧
            Simulation.Final (s := a.erase) rel m m' emb e.glob e.frame ordinary tgt) := by
      rcases tgt with (_ | _ | _ | _ | _) | out <;> first | exact (exhausted rfl).elim | exact Iff.rfl
    rw [unfolded]
    constructor
    · rintro ⟨_, ordinary, eq, matched⟩
      rw [(View.ofSegment_ordinary_iff _ _).mpr eq]
      exact (final_iff (s := a.erase) ordinary tgt).mp matched
    · intro corresponds
      cases view : View.ofSegment (execute a e n) with
      | refused state =>
        rw [view] at corresponds
        exact (exhausted ((corresponds_iff_of_source (s := a.erase) _ _).mp corresponds)).elim
      | ordinary ordinary =>
        rw [view] at corresponds
        have eq := (View.ofSegment_ordinary_iff _ _).mp view
        refine ⟨fun refused => ?_, ordinary, eq, (final_iff (s := a.erase) ordinary tgt).mpr corresponds⟩
        rw [(LoopExhaustionReference.forget_none_iff_exhausted _).mpr refused] at eq
        cases eq

/-- **The terminal correspondence and the Source ordered trace across horizons.** The
intrinsic observation carries no event trace, so the events are the Source's. Once a matched
annotated run is resolved (not a finite timeout), every larger horizon has the same view, hence
the same match and ordered trace, and every smaller horizon shows a prefix of that trace. -/
theorem annotated_matches_stable
    (matched : AnnotationInputProposal.Matches spec a rel m m' emb e n tgt)
    (resolved : tgt ≠ .error .diverge) :
    (∀ k, n ≤ k → AnnotationInputProposal.Matches spec a rel m m' emb e k tgt ∧
      (execute a e k).2.2.events = (execute a e n).2.2.events) ∧
    (∀ k, k ≤ n → (execute a e k).2.2.events <+: (execute a e n).2.2.events) := by
  have corresponds := (annotated_matches_iff spec a rel m m' emb e n tgt).mp matched
  refine ⟨fun k le => ?_, fun k le => AnnotationInputProposal.execute_events_mono a e k n le⟩
  have stable : View.ofSegment (execute a e k) = View.ofSegment (execute a e n) := by
    rcases LoopExhaustionReference.run_below e.glob e.frame n k e.nps e.placeholder a.items
        e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] le with timeout | same
    · exact (resolved (corresponds.timedOut_iff.mp ((View.ofSegment_timedOut_iff _).mpr timeout))).elim
    · exact (View.ofSegment_eq_of_snapshot same).symm
  refine ⟨(annotated_matches_iff spec a rel m m' emb e k tgt).mpr (stable ▸ corresponds), ?_⟩
  have states := congrArg View.state stable
  rw [View.ofSegment_state, View.ofSegment_state] at states
  rw [states]

end Annotated

section Recursive
open Source.AssumptionV2
variable {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}

/-- **`hEv`: closed-family ordered event-prefix monotonicity.** For each actual
`Traversal.Invocation` of the closed recursive family, one more unit of horizon is an
`EventApprox`: events only grow, a timeout may reveal more events, and every other result
(success, failure, refusal with its receipt) is retained with its entire state. Stated once, as
`FamilyEventApprox` of consecutive horizons; the parent supplies it. -/
def EventPrefixMonotone {E : Source.Env} (G : Source.Glob E) (program : Program G.prog)
    (plan : Source.FailureExecution.RuntimePlan) : Prop :=
  ∀ n, FamilyEventApprox (family G program plan n) (family G program plan (n + 1))

/-- `hEv` across any two actual horizons of one invocation. -/
theorem EventPrefixMonotone.le {E : Source.Env} {G : Source.Glob E} {program : Program G.prog}
    {plan : Source.FailureExecution.RuntimePlan} {Θ : Source.RCtx} {α : Type}
    (hEv : EventPrefixMonotone G program plan) {n k : Nat} (le : n ≤ k)
    (invocation : Traversal.Invocation E Θ α) :
    EventApprox (invocation.run G program plan n) (invocation.run G program plan k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact EventApprox.refl (FamilyEventApprox.run G program plan (hEv n) invocation).growsFirst
  | succ d ih =>
    have next := FamilyEventApprox.run G program plan (hEv (n + d)) invocation
    refine ⟨ih.growsFirst, next.growsLater, fun before => ?_⟩
    rcases ih.step before with ⟨timeout, tracePrefix⟩ | same
    · exact .inl ⟨timeout, tracePrefix.trans (next.events before)⟩
    · exact same ▸ next.step before

/-- **The terminal correspondence and the Source ordered trace of the closed recursive
family.** Under `hEv`, once the actual root invocation corresponds to the target at a resolved
horizon, every larger horizon has the same complete result (also a refusal with its receipt),
hence the same correspondence and trace; every smaller horizon shows a prefix of that trace. -/
theorem recursive_corresponds_stable {G : Source.Glob s.env} {program : Program G.prog}
    {plan : Source.FailureExecution.RuntimePlan} (hEv : EventPrefixMonotone G program plan)
    (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (F : Source.Fr)
    (root : Traversal.Invocation s.env [] (Source.Out s.env.layout s.before s.after))
    (before : Source.AssumptionV2.State s.env []) (n : Nat) (tgt : TRes (Out C H Δ))
    (corresponds : Corresponds rel m m' emb G F
      (View.ofRecursive ((root.run G program plan n).run before)) tgt)
    (resolved : tgt ≠ .error .diverge) :
    (∀ k, n ≤ k → (root.run G program plan k).run before = (root.run G program plan n).run before ∧
      Corresponds rel m m' emb G F (View.ofRecursive ((root.run G program plan k).run before)) tgt) ∧
    (∀ k, k ≤ n → ((root.run G program plan k).run before).2.2.events <+:
      ((root.run G program plan n).run before).2.2.events) := by
  refine ⟨fun k le => ?_, fun k le => (hEv.le le root).events before⟩
  rcases (hEv.le le root).step before with ⟨timeout, _⟩ | same
  · refine (resolved (corresponds.timedOut_iff.mp ?_)).elim
    rcases actual : (root.run G program plan n).run before with ⟨result, state⟩
    rw [actual] at timeout
    cases timeout
    rfl
  · exact ⟨same.symm, same ▸ corresponds⟩

/-- The legacy root of the closed family is the actual Source execution at the same horizon. -/
theorem recursive_legacy_view (e : SourceExecution s) (n : Nat)
    (path bodyPath modsPath : List Nat) (calls : List Source.Decl) :
    View.ofRecursive (((Traversal.Invocation.items e.frame e.calldataKnown path calls e.nps
        (e.placeholder.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
        (.legacy s.items) e.initial.1).run e.glob (Program.legacy e.glob.prog) e.plan n).run
        (.nil, e.initial.2)) = .ordinary (e.result n) := by
  have forgotten := family_items_legacy_forget e.glob e.frame n e.nps e.placeholder e.plan
    e.calldataKnown path bodyPath modsPath calls s.items e.initial.1 (.nil, e.initial.2)
  simp only [View.ofRecursive, Traversal.Invocation.run, forgotten]
  rfl

end Recursive

end Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge
