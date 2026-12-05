import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.AssumptionV2.EventApproximation.Callbacks

/-! Complete terminal-state correspondence and ordered Source events (eo-state-bridge).
Additive: the frozen `Simulation.Final`, both `Matches` predicates and every
goal are read, never edited. `Corresponds` spells out, constructor by
constructor, what a matched Source and intrinsic run pair agree on; the
equivalences below show it is exactly the existing matching, in both directions.
The closed recursive family's event-prefix monotonicity is the one named
hypothesis `hEv : EventPrefixMonotone`; nothing here proves it. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge

open Solidity.Source (panicData)

/-- A Source terminal view: every ordinary result with its complete state
(success, return, jump, revert, stuck and finite timeout stay distinct), or an
assumption refusal with its complete state. Refusal is no ordinary halt. -/
inductive View (E : Source.Env) (Γ Δ : Source.RCtx) where
  | ordinary (result : Source.ExecutionObservation.Result E Γ Δ)
  | refused (state : Source.Locals E.layout [] × Source.St E)

namespace View
variable {E : Source.Env} {Γ Δ : Source.RCtx}

/-- The complete retained state, also on failure, timeout and refusal. -/
def state : View E Γ Δ → Source.Locals E.layout [] × Source.St E
  | .ordinary result => result.2
  | .refused state => state

/-- The ordered event trace of the retained state. -/
def events (v : View E Γ Δ) : List Roadmap.Event := v.state.2.events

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

/-- The exit scope's outer locals are the empty entry locals again. -/
theorem state_locals (v : View E Γ Δ) : v.state.1 = .nil := by
  cases v.state.1
  rfl

theorem ofSegment_state (r : LoopExhaustionReference.Result E Γ Δ) : (ofSegment r).state = r.2 := by
  rcases r with ⟨result, state⟩
  cases result with
  | ok value => rfl
  | error why => cases why <;> rfl

theorem ofRecursive_state (r : Source.AssumptionV2.Result E [] (Source.Out E.layout Γ Δ)) :
    (ofRecursive r).state = r.2 := by
  rcases r with ⟨result, state⟩
  cases result with
  | ok value => rfl
  | error why => cases why <;> rfl

theorem ofSegment_inject (r : Source.ExecutionObservation.Result E Γ Δ) :
    ofSegment (LoopExhaustionReference.inject r) = .ordinary r := by
  simp only [ofSegment, LoopExhaustionReference.forget_inject]

theorem ofSegment_refused_iff (r : LoopExhaustionReference.Result E Γ Δ) :
    (∃ state, ofSegment r = .refused state) ↔ LoopExhaustionReference.Exhausted r := by
  rw [← LoopExhaustionReference.forget_none_iff_exhausted]
  unfold ofSegment
  cases LoopExhaustionReference.forget r with
  | none => exact Iff.intro (fun _ => rfl) (fun _ => Exists.intro _ rfl)
  | some found => exact Iff.intro (fun h => h.elim (fun _ eq => nomatch eq)) (fun eq => nomatch eq)

theorem ofSegment_ordinary_iff (r : LoopExhaustionReference.Result E Γ Δ)
    (result : Source.ExecutionObservation.Result E Γ Δ) :
    ofSegment r = .ordinary result ↔ LoopExhaustionReference.forget r = some result := by
  unfold ofSegment
  cases LoopExhaustionReference.forget r with
  | none => exact ⟨(fun eq => by cases eq), (fun eq => by cases eq)⟩
  | some found => exact ⟨(fun eq => by cases eq; rfl), (fun eq => by cases eq; rfl)⟩

theorem ofSegment_timedOut_iff (r : LoopExhaustionReference.Result E Γ Δ) :
    (ofSegment r).TimedOut ↔ LoopExhaustionReference.TimedOut r := by
  rcases r with ⟨result, state⟩
  cases result with
  | ok value =>
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | error why =>
    cases why with
    | refused receipt => exact ⟨fun h => h.elim, (fun h => by cases h)⟩
    | source why =>
      exact ⟨(fun h => by cases (h : Except.error why = Except.error Source.Halt.timeout); rfl),
        (fun h => by cases h; rfl)⟩

/-- The view reads only the fuel-independent snapshot of a reference result. -/
theorem ofSegment_eq_of_snapshot {a b : LoopExhaustionReference.Result E Γ Δ}
    (same : LoopExhaustionReference.snapshot a = LoopExhaustionReference.snapshot b) :
    ofSegment a = ofSegment b := by
  rcases a with ⟨ra, sa⟩
  rcases b with ⟨rb, sb⟩
  cases ra with
  | ok va =>
    cases rb with
    | ok vb => cases same; rfl
    | error wb => cases wb <;> cases same
  | error wa =>
    cases wa with
    | source ha =>
      cases rb with
      | ok vb => cases same
      | error wb => cases wb <;> cases same; rfl
    | refused qa =>
      cases rb with
      | ok vb => cases same
      | error wb =>
        cases wb with
        | source hb => cases same
        | refused qb =>
          have states : sa = sb := congrArg Prod.snd same
          cases states
          rfl

end View

section Correspondence
variable {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}

/-- **The complete correspondence of one matched run pair.** Each constructor
names one terminal agreement and the complete observed state it carries:

* `normal`: both complete; the final locals are related through `m'`, and the
  final globals are related by `rel.glob` (the relation is the caller's: storage,
  balances and heap agree exactly as far as it says);
* `returned`: both complete; the entry locals, restored at scope exit, are
  related through the block's context extension, and the globals are related;
* `revert`: the target halts with exactly the Source revert data;
* `panic`: the target panics and the Source data is the panic encoding of `code`
  (the intrinsic halt carries no code, so the code is read on the Source side);
* `timeout`: this finite Source horizon is unresolved and the target diverges;
* `refusal`: the Source assumption is refused and the target is exhausted.

A failed target carries no post-state: its commit is the entry state
(`targetCommitted`). Nothing else corresponds: no stuck Source run, no escaping
jump, and neither refusal nor timeout corresponds to an ordinary target result. -/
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
  | refusal (state) :
      Corresponds rel m m' emb G F (.refused state) (.error .exhausted)

variable {rel : Simulation.StateRelation s.env C} {m : Lowering.V07.ContextMap s.before Γ}
  {m' : Lowering.V07.ContextMap s.after Δ} {emb : Thin Γ Δ} {G : Source.Glob s.env} {F : Source.Fr}

private theorem ofData_ne_exhausted (data : List UInt8) : THalt.ofData data ≠ .exhausted := by
  cases data <;> intro h <;> cases h

private theorem ofData_ne_diverge (data : List UInt8) : THalt.ofData data ≠ .diverge := by
  cases data <;> intro h <;> cases h

/-- The frozen final matching is exactly the correspondence of an ordinary
Source result: nothing is weakened and no input is excluded. -/
theorem final_iff (result : SourceResult s) (tgt : TRes (Out C H Δ)) :
    Simulation.Final rel m m' emb G F result tgt ↔
      Corresponds rel m m' emb G F (.ordinary result) tgt := by
  rcases result with ⟨outcome, state⟩
  constructor
  · intro matched
    cases outcome with
    | ok out =>
      cases out with
      | normal locals =>
        cases tgt with
        | ok o => exact .normal matched.1 matched.2
        | error h => exact matched.elim
      | ret locals =>
        cases tgt with
        | ok o => exact .returned matched.1 matched.2
        | error h => exact matched.elim
      | brk locals => cases tgt <;> exact matched.elim
      | cont locals => cases tgt <;> exact matched.elim
    | error why =>
      cases why with
      | revert data =>
        cases tgt with
        | ok o => exact matched.elim
        | error h =>
          rcases (matched : h = THalt.ofData data ∨ (h = .panic ∧ ∃ c, data = panicData c)) with
            rfl | ⟨rfl, code, rfl⟩
          · exact .revert data state
          · exact .panic code state
      | stuck why => cases tgt <;> exact matched.elim
      | timeout =>
        cases tgt with
        | ok o => exact matched.elim
        | error h => cases h <;> first | exact .timeout state | exact matched.elim
  · intro corresponds
    cases corresponds with
    | normal hLocals hGlob => exact ⟨hLocals, hGlob⟩
    | returned hLocals hGlob => exact ⟨hLocals, hGlob⟩
    | revert data state => exact Or.inl rfl
    | panic code state => exact Or.inr ⟨rfl, code, rfl⟩
    | timeout state => exact True.intro

/-- The lossless-observation matching of `ExecutionObservation.lean`. -/
theorem matches_iff (src : SourceObservation s)
    (tgt : Solidity.ExecutionObservation.Observation C H Δ) :
    Matches rel m m' emb G F src tgt ↔
      Corresponds rel m m' emb G F (.ordinary src.result) tgt.result :=
  final_iff src.result tgt.result

/-- The same matching on the actual run pair, transported by `relation_iff`. -/
theorem matches_run_iff {Γ₀ : Ctx} (p : Blk C Γ₀) (e : SourceExecution s) (t : State C Γ₀)
    (n : Nat) (m : Lowering.V07.ContextMap s.before Γ₀) (m' : Lowering.V07.ContextMap s.after p.1)
    (emb : Thin Γ₀ p.1) :
    Matches rel m m' emb e.glob e.frame (source e n) (target p t) ↔
      Corresponds rel m m' emb e.glob e.frame (.ordinary (e.result n)) (p.2.run t) :=
  (matches_iff _ _).trans
    (relation_iff p e t n (fun result tgt =>
      Corresponds rel m m' emb e.glob e.frame (.ordinary result) tgt))

end Correspondence

/-! ### Both directions: each side's terminal result determines the other's -/
section Directions
variable {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}
  {rel : Simulation.StateRelation s.env C} {m : Lowering.V07.ContextMap s.before Γ}
  {m' : Lowering.V07.ContextMap s.after Δ} {emb : Thin Γ Δ} {G : Source.Glob s.env} {F : Source.Fr}

/-- Target success: the Source completed, normally or by `return`, with the
success value (the locals) and the complete final globals related. -/
theorem corresponds_ok_iff (v : View s.env s.before s.after) (out : Out C H Δ) :
    Corresponds rel m m' emb G F v (.ok out) ↔
      ∃ state, rel.glob G F state.2 out.st.glob ∧
        ((∃ locals, v = .ordinary (.ok (.normal locals), state) ∧
            m'.Related (rel.val out.st.H) locals out.st.env) ∨
          (∃ locals, v = .ordinary (.ok (.ret locals), state) ∧
            (m.wk emb).Related (rel.val out.st.H) locals out.st.env)) := by
  constructor
  · intro corresponds
    cases corresponds with
    | normal hLocals hGlob => exact ⟨_, hGlob, .inl ⟨_, rfl, hLocals⟩⟩
    | returned hLocals hGlob => exact ⟨_, hGlob, .inr ⟨_, rfl, hLocals⟩⟩
  · rintro ⟨state, hGlob, ⟨locals, rfl, hLocals⟩ | ⟨locals, rfl, hLocals⟩⟩
    · exact .normal hLocals hGlob
    · exact .returned hLocals hGlob

/-- Target exhaustion is exactly Source refusal. -/
theorem corresponds_exhausted_iff (v : View s.env s.before s.after) :
    Corresponds rel m m' emb G F v (.error .exhausted : TRes (Out C H Δ)) ↔
      ∃ state, v = .refused state := by
  constructor
  · intro corresponds
    generalize target : (Except.error THalt.exhausted : TRes (Out C H Δ)) = tgt at corresponds
    cases corresponds with
    | normal => cases target
    | returned => cases target
    | revert data state => exact (ofData_ne_exhausted data (Except.error.inj target).symm).elim
    | panic => cases target
    | timeout => cases target
    | refusal state => exact ⟨state, rfl⟩
  · rintro ⟨state, rfl⟩
    exact .refusal state

/-- Target divergence is exactly a finite Source timeout at this horizon. -/
theorem corresponds_diverge_iff (v : View s.env s.before s.after) :
    Corresponds rel m m' emb G F v (.error .diverge : TRes (Out C H Δ)) ↔
      ∃ state, v = .ordinary (.error .timeout, state) := by
  constructor
  · intro corresponds
    generalize target : (Except.error THalt.diverge : TRes (Out C H Δ)) = tgt at corresponds
    cases corresponds with
    | normal => cases target
    | returned => cases target
    | revert data state => exact (ofData_ne_diverge data (Except.error.inj target).symm).elim
    | panic => cases target
    | timeout state => exact ⟨state, rfl⟩
    | refusal => cases target
  · rintro ⟨state, rfl⟩
    exact .timeout state

/-- Target panic: the Source reverted with the encoding of a panic code. -/
theorem corresponds_panic_iff (v : View s.env s.before s.after) :
    Corresponds rel m m' emb G F v (.error .panic : TRes (Out C H Δ)) ↔
      ∃ code state, v = .ordinary (.error (.revert (panicData code)), state) := by
  constructor
  · intro corresponds
    generalize target : (Except.error THalt.panic : TRes (Out C H Δ)) = tgt at corresponds
    cases corresponds with
    | normal => cases target
    | returned => cases target
    | revert data state => cases data <;> cases target
    | panic code state => exact ⟨code, state, rfl⟩
    | timeout => cases target
    | refusal => cases target
  · rintro ⟨code, state, rfl⟩
    exact .panic code state

/-- Target revert without data: the Source reverted with no data. -/
theorem corresponds_revert_iff (v : View s.env s.before s.after) :
    Corresponds rel m m' emb G F v (.error .revert : TRes (Out C H Δ)) ↔
      ∃ state, v = .ordinary (.error (.revert []), state) := by
  constructor
  · intro corresponds
    generalize target : (Except.error THalt.revert : TRes (Out C H Δ)) = tgt at corresponds
    cases corresponds with
    | normal => cases target
    | returned => cases target
    | revert data state =>
      cases data with
      | nil => exact ⟨state, rfl⟩
      | cons byte rest => cases target
    | panic => cases target
    | timeout => cases target
    | refusal => cases target
  · rintro ⟨state, rfl⟩
    exact .revert [] state

/-- Target revert with data: the Source reverted with exactly that data. -/
theorem corresponds_revertWith_iff (v : View s.env s.before s.after) (data : List UInt8) :
    Corresponds rel m m' emb G F v (.error (.revertWith data) : TRes (Out C H Δ)) ↔
      data ≠ [] ∧ ∃ state, v = .ordinary (.error (.revert data), state) := by
  constructor
  · intro corresponds
    generalize target : (Except.error (THalt.revertWith data) : TRes (Out C H Δ)) = tgt
      at corresponds
    cases corresponds with
    | normal => cases target
    | returned => cases target
    | revert found state =>
      cases found with
      | nil => cases target
      | cons byte rest =>
        cases target
        exact ⟨(by intro h; cases h), state, rfl⟩
    | panic => cases target
    | timeout => cases target
    | refusal => cases target
  · rintro ⟨nonempty, state, rfl⟩
    cases data with
    | nil => exact (nonempty rfl).elim
    | cons byte rest => exact .revert (byte :: rest) state

/-- Source normal completion: the target completed with related locals and globals. -/
theorem corresponds_normal_iff (locals : Source.Locals s.env.layout s.after)
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb G F (.ordinary (.ok (.normal locals), state)) tgt ↔
      ∃ out, tgt = .ok out ∧ m'.Related (rel.val out.st.H) locals out.st.env ∧
        rel.glob G F state.2 out.st.glob := by
  constructor
  · intro corresponds
    cases corresponds with
    | normal hLocals hGlob => exact ⟨_, rfl, hLocals, hGlob⟩
  · rintro ⟨out, rfl, hLocals, hGlob⟩
    exact .normal hLocals hGlob

/-- Source `return`: the target completed; the entry locals restored at scope
exit are related through the context extension, and the globals are related. -/
theorem corresponds_returned_iff (locals : Source.Locals s.env.layout s.before)
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb G F (.ordinary (.ok (.ret locals), state)) tgt ↔
      ∃ out, tgt = .ok out ∧ (m.wk emb).Related (rel.val out.st.H) locals out.st.env ∧
        rel.glob G F state.2 out.st.glob := by
  constructor
  · intro corresponds
    cases corresponds with
    | returned hLocals hGlob => exact ⟨_, rfl, hLocals, hGlob⟩
  · rintro ⟨out, rfl, hLocals, hGlob⟩
    exact .returned hLocals hGlob

/-- Source revert: the target halts with that data, or panics when the data
is a panic encoding (whose code is then recovered). -/
theorem corresponds_source_revert_iff (data : Roadmap.Bytes)
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb G F (.ordinary (.error (.revert data), state)) tgt ↔
      tgt = .error (THalt.ofData data) ∨ (tgt = .error .panic ∧ ∃ code, data = panicData code) := by
  constructor
  · generalize view : View.ordinary (Except.error (Source.Halt.revert data), state) = v
    intro corresponds
    cases corresponds with
    | normal => cases view
    | returned => cases view
    | revert found state => cases view; exact .inl rfl
    | panic code state => cases view; exact .inr ⟨rfl, code, rfl⟩
    | timeout => cases view
    | refusal => cases view
  · rintro (rfl | ⟨rfl, code, rfl⟩)
    · exact .revert data state
    · exact .panic code state

/-- A finite Source timeout corresponds to target divergence only. -/
theorem corresponds_source_timeout_iff
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb G F (.ordinary (.error .timeout, state)) tgt ↔
      tgt = .error .diverge := by
  constructor
  · intro corresponds
    cases corresponds with
    | timeout => rfl
  · rintro rfl
    exact .timeout state

/-- A Source refusal corresponds to target exhaustion only. -/
theorem corresponds_source_refused_iff
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb G F (.refused state) tgt ↔ tgt = .error .exhausted := by
  constructor
  · intro corresponds
    cases corresponds with
    | refusal => rfl
  · rintro rfl
    exact .refusal state

/-- A stuck Source run corresponds to nothing. -/
theorem not_corresponds_stuck (why : String)
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    ¬ Corresponds rel m m' emb G F (.ordinary (.error (.stuck why), state)) tgt := by
  intro corresponds
  cases corresponds

/-- An escaping `break` or `continue` corresponds to nothing. -/
theorem not_corresponds_jump (locals : Source.Locals s.env.layout s.before)
    (state : Source.Locals s.env.layout [] × Source.St s.env) (tgt : TRes (Out C H Δ)) :
    ¬ Corresponds rel m m' emb G F (.ordinary (.ok (.brk locals), state)) tgt ∧
    ¬ Corresponds rel m m' emb G F (.ordinary (.ok (.cont locals), state)) tgt := by
  constructor <;> intro corresponds <;> cases corresponds

/-- Finite timeout stays distinct from every terminal result: a corresponding
pair has an unresolved Source horizon exactly when the target diverges. -/
theorem Corresponds.timedOut_iff {v : View s.env s.before s.after} {tgt : TRes (Out C H Δ)}
    (corresponds : Corresponds rel m m' emb G F v tgt) :
    v.TimedOut ↔ tgt = .error .diverge := by
  cases corresponds with
  | normal => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | returned => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | revert data state =>
    exact ⟨(fun h => by cases h), fun h => (ofData_ne_diverge data (Except.error.inj h)).elim⟩
  | panic => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | timeout => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | refusal => exact ⟨fun h => h.elim, (fun h => by cases h)⟩

end Directions

section Annotated
open AnnotationInputProposal (Input Env execute)

variable {C : Contract} {Γ Δ : Ctx} {H : HTy}

/-- The annotated H4176 matching is exactly the correspondence of the actual
annotated result, including refusal against target exhaustion. Both directions;
every annotated input and every runtime input is retained. -/
theorem annotated_matches_iff (spec : AnnotationInputProposal.Specification) (a : Input)
    (rel : Simulation.StateRelation a.erase.env C)
    (m : Lowering.V07.ContextMap a.erase.before Γ) (m' : Lowering.V07.ContextMap a.erase.after Δ)
    (emb : Thin Γ Δ) (e : Env a) (n : Nat) (tgt : TRes (Out C H Δ)) :
    AnnotationInputProposal.Matches spec a rel m m' emb e n tgt ↔
      Corresponds (s := a.erase) rel m m' emb e.glob e.frame (View.ofSegment (execute a e n)) tgt := by
  have refusedView : LoopExhaustionReference.Exhausted (execute a e n) →
      View.ofSegment (execute a e n) = .refused (execute a e n).2 := by
    intro refused
    obtain ⟨state, eq⟩ := (View.ofSegment_refused_iff _).mpr refused
    have := View.ofSegment_state (execute a e n)
    rw [eq] at this
    rw [eq]
    exact congrArg View.refused this
  have ordinaryCase : ∀ tgt : TRes (Out C H Δ), tgt ≠ .error .exhausted →
      ((¬ LoopExhaustionReference.Exhausted (execute a e n) ∧
        ∃ ordinary, LoopExhaustionReference.forget (execute a e n) = some ordinary ∧
          Simulation.Final (s := a.erase) rel m m' emb e.glob e.frame ordinary tgt) ↔
        Corresponds (s := a.erase) rel m m' emb e.glob e.frame
          (View.ofSegment (execute a e n)) tgt) := by
    intro tgt notExhausted
    constructor
    · rintro ⟨_, ordinary, eq, matched⟩
      rw [(View.ofSegment_ordinary_iff _ _).mpr eq]
      exact (final_iff (s := a.erase) ordinary tgt).mp matched
    · intro corresponds
      cases view : View.ofSegment (execute a e n) with
      | refused state =>
        rw [view] at corresponds
        exact (notExhausted
          ((corresponds_source_refused_iff (s := a.erase) state tgt).mp corresponds)).elim
      | ordinary ordinary =>
        rw [view] at corresponds
        have eq := (View.ofSegment_ordinary_iff _ _).mp view
        refine ⟨?_, ordinary, eq, (final_iff (s := a.erase) ordinary tgt).mpr corresponds⟩
        intro refused
        rw [(LoopExhaustionReference.forget_none_iff_exhausted _).mpr refused] at eq
        cases eq
  cases tgt with
  | ok out => exact ordinaryCase _ (by intro h; cases h)
  | error halt =>
    cases halt with
    | exhausted =>
      constructor
      · intro refused
        rw [refusedView refused]
        exact .refusal _
      · intro corresponds
        exact (View.ofSegment_refused_iff _).mp
          ((corresponds_exhausted_iff (s := a.erase) _).mp corresponds)
    | revert => exact ordinaryCase _ (by intro h; cases h)
    | panic => exact ordinaryCase _ (by intro h; cases h)
    | diverge => exact ordinaryCase _ (by intro h; cases h)
    | revertWith data => exact ordinaryCase _ (by intro h; cases h)

/-- Through a literal-true annotation the annotated view is the complete
legacy result one horizon earlier (`true_legacy_result`). -/
theorem true_legacy_view (s : SourceProgram) (label : String) (e : SourceExecution s) (n : Nat) :
    View.ofSegment (execute
      ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true)) e (n + 1)) =
        .ordinary (e.result n) := by
  rw [AnnotationInputProposal.true_legacy_result, View.ofSegment_inject]

/-- `true_legacy_matches_iff`, read as the complete correspondence. -/
theorem true_legacy_corresponds_iff (spec : AnnotationInputProposal.Specification)
    (s : SourceProgram) (label : String) (e : SourceExecution s) (n : Nat)
    (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (tgt : TRes (Out C H Δ)) :
    AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true))
      rel m m' emb e (n + 1) tgt ↔
        Corresponds rel m m' emb e.glob e.frame (.ordinary (e.result n)) tgt :=
  (AnnotationInputProposal.true_legacy_matches_iff spec s label e n rel m m' emb tgt).trans
    (final_iff _ _)

/-- `true_legacy_final_iff`, read as the complete correspondence. -/
theorem true_legacy_ordinary_iff (s : SourceProgram) (label : String)
    (e : SourceExecution s) (n : Nat) (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (tgt : TRes (Out C H Δ)) :
    (∃ ordinary, LoopExhaustionReference.forget (execute
        ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true)) e (n + 1)) =
          some ordinary ∧ Simulation.Final (s := s) rel m m' emb e.glob e.frame ordinary tgt) ↔
      Corresponds rel m m' emb e.glob e.frame (.ordinary (e.result n)) tgt :=
  (AnnotationInputProposal.true_legacy_final_iff s label e n rel m m' emb tgt).trans
    (final_iff _ _)

end Annotated

/-! ### The complete observed final state, with rollback on failure -/
section Committed
variable {s : SourceProgram} {C : Contract} {Γ Δ : Ctx}

/-- The Source state a run commits, by definition: its complete final state on
success, and the entry state otherwise. A failure rolls back to it; a refusal
or an unresolved finite horizon has committed nothing yet (this is no claim
that a timeout rolls back). The failure state itself, with its ordered events,
stays in `View.state`. This definition is not derived from the evaluator's
`rollbackTo`; the controls compare the two on an actual revert. -/
def sourceCommitted (initial : Source.St s.env) : View s.env s.before s.after → Source.St s.env
  | .ordinary (.ok _, state) => state.2
  | .ordinary (.error _, _) => initial
  | .refused _ => initial

/-- The intrinsic state a run commits: the complete final global state on
success; a halt carries no post-state, so the entry state stands. -/
def targetCommitted (t : State C Γ) : TRes (Out C t.H Δ) → State C []
  | .ok out => out.st.glob
  | .error _ => t.glob

theorem sourceCommitted_failure (initial : Source.St s.env) (why : Source.Halt)
    (state : Source.Locals s.env.layout [] × Source.St s.env) :
    sourceCommitted (s := s) initial (.ordinary (.error why, state)) = initial := rfl

theorem targetCommitted_failure (t : State C Γ) (halt : THalt) :
    targetCommitted t (.error halt : TRes (Out C t.H Δ)) = t.glob := rfl

/-- **Observed committed state.** From `rel.glob`-related entry globals, a
corresponding pair commits `rel.glob`-related globals: the final ones on
success (this is `Final`'s own clause), the entry ones otherwise (by the
definition of the two commits: the halted target has no other state). -/
theorem Corresponds.committed {rel : Simulation.StateRelation s.env C}
    {m : Lowering.V07.ContextMap s.before Γ} {m' : Lowering.V07.ContextMap s.after Δ}
    {emb : Thin Γ Δ} {G : Source.Glob s.env} {F : Source.Fr} {initial : Source.St s.env}
    {t : State C Γ} {v : View s.env s.before s.after} {tgt : TRes (Out C t.H Δ)}
    (hInitial : rel.glob G F initial t.glob)
    (corresponds : Corresponds rel m m' emb G F v tgt) :
    rel.glob G F (sourceCommitted initial v) (targetCommitted t tgt) := by
  cases corresponds with
  | normal hLocals hGlob => exact hGlob
  | returned hLocals hGlob => exact hGlob
  | revert => exact hInitial
  | panic => exact hInitial
  | timeout => exact hInitial
  | refusal => exact hInitial

/-- The committed-state bridge at the actual simulation premises and the
lossless observations of one related run pair. -/
theorem matches_committed {rel : Simulation.StateRelation s.env C} (p : Blk C Γ)
    (e : SourceExecution s) (t : State C Γ) (n : Nat)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after p.1)
    (emb : Thin Γ p.1) (hInitial : rel.glob e.glob e.frame e.initial.2 t.glob)
    (matched : Matches rel m m' emb e.glob e.frame (source e n) (target p t)) :
    rel.glob e.glob e.frame (sourceCommitted e.initial.2 (.ordinary (e.result n)))
      (targetCommitted t (p.2.run t)) :=
  ((matches_run_iff p e t n m m' emb).mp matched).committed hInitial

end Committed

/-! ### Ordered events across the actual annotated horizons (unconditional) -/
section AnnotatedHorizons
open AnnotationInputProposal (Input Env execute)

/-- A non-timeout annotated view is the view at every larger horizon. -/
theorem annotated_view_stable (a : Input) (e : Env a) {n k : Nat} (le : n ≤ k)
    (done : ¬ (View.ofSegment (execute a e n)).TimedOut) :
    View.ofSegment (execute a e k) = View.ofSegment (execute a e n) := by
  rcases LoopExhaustionReference.run_below e.glob e.frame n k e.nps e.placeholder a.items
      e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] le with timeout | same
  · exact (done ((View.ofSegment_timedOut_iff _).mpr timeout)).elim
  · exact (View.ofSegment_eq_of_snapshot same).symm

/-- The ordered event trace of every horizon leads that of every larger one,
also at timeout, failure and refusal. -/
theorem annotated_events_prefix (a : Input) (e : Env a) {n k : Nat} (le : n ≤ k) :
    (View.ofSegment (execute a e n)).events <+: (View.ofSegment (execute a e k)).events := by
  simp only [View.events, View.ofSegment_state]
  exact AnnotationInputProposal.execute_events_mono a e n k le

/-- **The terminal correspondence and the Source ordered trace across horizons.**
The intrinsic observation carries no event trace, so the events are the Source's. Once a
matched annotated run is resolved (not a finite timeout), every larger horizon
has the same complete view, hence the same match and the same ordered trace,
and every smaller horizon shows a prefix of that trace. -/
theorem annotated_matches_stable {C : Contract} {Γ Δ : Ctx} {H : HTy}
    (spec : AnnotationInputProposal.Specification) (a : Input)
    (rel : Simulation.StateRelation a.erase.env C)
    (m : Lowering.V07.ContextMap a.erase.before Γ) (m' : Lowering.V07.ContextMap a.erase.after Δ)
    (emb : Thin Γ Δ) (e : Env a) (n : Nat) (tgt : TRes (Out C H Δ))
    (matched : AnnotationInputProposal.Matches spec a rel m m' emb e n tgt)
    (resolved : tgt ≠ .error .diverge) :
    (∀ k, n ≤ k → AnnotationInputProposal.Matches spec a rel m m' emb e k tgt ∧
      (execute a e k).2.2.events = (execute a e n).2.2.events) ∧
    (∀ k, k ≤ n → (execute a e k).2.2.events <+: (execute a e n).2.2.events) := by
  have corresponds := (annotated_matches_iff spec a rel m m' emb e n tgt).mp matched
  have done : ¬ (View.ofSegment (execute a e n)).TimedOut :=
    fun timeout => resolved (corresponds.timedOut_iff.mp timeout)
  refine ⟨fun k le => ?_, fun k le => AnnotationInputProposal.execute_events_mono a e k n le⟩
  have stable := annotated_view_stable a e le done
  refine ⟨(annotated_matches_iff spec a rel m m' emb e k tgt).mpr (stable ▸ corresponds), ?_⟩
  have states := congrArg View.state stable
  rw [View.ofSegment_state, View.ofSegment_state] at states
  rw [states]

end AnnotatedHorizons

/-! ### Ordered events of the closed recursive family, under `hEv` -/
section Recursive
open Source.AssumptionV2

variable {E : Source.Env}

/-- **`hEv`: closed-family ordered event-prefix monotonicity.** For each actual
`Traversal.Invocation` of the closed recursive family, one more unit of horizon
is an `EventApprox`: events only grow, a timeout may reveal more events, and
every other result (success, failure, refusal with its receipt) is retained
with its entire state. Stated once, as `FamilyEventApprox` of consecutive
horizons; supplied by the parent (e2b-source-recursive-event-prefix). -/
def EventPrefixMonotone (G : Source.Glob E) (program : Program G.prog)
    (plan : Source.FailureExecution.RuntimePlan) : Prop :=
  ∀ n, FamilyEventApprox (family G program plan n) (family G program plan (n + 1))

variable {G : Source.Glob E} {program : Program G.prog}
  {plan : Source.FailureExecution.RuntimePlan} {Γ : Source.RCtx} {α : Type}

private theorem eventApprox_trans {first middle later : AM E Γ α}
    (h : EventApprox first middle) (h' : EventApprox middle later) : EventApprox first later := by
  refine ⟨h.growsFirst, h'.growsLater, fun before => ?_⟩
  rcases h.step before with ⟨timeout, tracePrefix⟩ | same
  · exact .inl ⟨timeout, tracePrefix.trans (h'.events before)⟩
  · rw [same]
    exact h'.step before

/-- `hEv` at one actual invocation and one horizon step. -/
theorem EventPrefixMonotone.step (hEv : EventPrefixMonotone G program plan) (n : Nat)
    (invocation : Traversal.Invocation E Γ α) :
    EventApprox (invocation.run G program plan n) (invocation.run G program plan (n + 1)) :=
  FamilyEventApprox.run G program plan (hEv n) invocation

/-- `hEv` across any two actual horizons of one invocation. -/
theorem EventPrefixMonotone.le (hEv : EventPrefixMonotone G program plan) {n k : Nat}
    (le : n ≤ k) (invocation : Traversal.Invocation E Γ α) :
    EventApprox (invocation.run G program plan n) (invocation.run G program plan k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact EventApprox.refl (hEv.step n invocation).growsFirst
  | succ d ih => exact eventApprox_trans ih (hEv.step (n + d) invocation)

/-- The ordered event trace of every actual invocation only extends with the horizon. -/
theorem EventPrefixMonotone.events (hEv : EventPrefixMonotone G program plan) {n k : Nat}
    (le : n ≤ k) (invocation : Traversal.Invocation E Γ α) (before : Source.AssumptionV2.State E Γ) :
    ((invocation.run G program plan n).run before).2.2.events <+:
      ((invocation.run G program plan k).run before).2.2.events :=
  (hEv.le le invocation).events before

/-- Every result that is not a finite timeout (success, ordinary failure, and
refusal with its exact receipt) is retained with its entire state. -/
theorem EventPrefixMonotone.stable (hEv : EventPrefixMonotone G program plan) {n k : Nat}
    (le : n ≤ k) (invocation : Traversal.Invocation E Γ α) (before : Source.AssumptionV2.State E Γ)
    (done : ((invocation.run G program plan n).run before).1 ≠ .error (.source .timeout)) :
    (invocation.run G program plan k).run before = (invocation.run G program plan n).run before := by
  rcases (hEv.le le invocation).step before with ⟨timeout, _⟩ | same
  · exact (done timeout).elim
  · exact same.symm

/-- Actual events at every horizon, with the entire result when it is not a
finite timeout. Timeout state stays in the result itself; nothing is filtered. -/
noncomputable def recursivePrefix (r : Result E Γ α) :
    Roadmap.Prefix Roadmap.Event (Result E Γ α) := by
  classical
  exact ⟨r.2.2.events, if r.1 = .error (.source .timeout) then none else some r⟩

theorem recursivePrefix_events (r : Result E Γ α) : (recursivePrefix r).events = r.2.2.events := rfl

theorem recursivePrefix_none_iff (r : Result E Γ α) :
    (recursivePrefix r).final = none ↔ r.1 = .error (.source .timeout) := by
  classical
  simp only [recursivePrefix]
  split <;> simp_all

theorem recursivePrefix_final_iff (r final : Result E Γ α) :
    (recursivePrefix r).final = some final ↔ r.1 ≠ .error (.source .timeout) ∧ r = final := by
  classical
  simp only [recursivePrefix]
  split <;> simp_all

/-- **Consistency across actual horizons.** Under `hEv`, each actual invocation
of the closed family yields consistent prefixes: ordered events extend and a
complete terminal result, once reached, is the result of every larger horizon. -/
theorem EventPrefixMonotone.consistent (hEv : EventPrefixMonotone G program plan)
    (invocation : Traversal.Invocation E Γ α) (before : Source.AssumptionV2.State E Γ) :
    Roadmap.Prefixes.Consistent (fun n =>
      recursivePrefix ((invocation.run G program plan n).run before)) := by
  intro n k le
  refine ⟨hEv.events le invocation before, ?_⟩
  classical
  by_cases timeout : ((invocation.run G program plan n).run before).1 = .error (.source .timeout)
  · exact .inl ((recursivePrefix_none_iff _).mpr timeout)
  · exact .inr (congrArg recursivePrefix (hEv.stable le invocation before timeout))

end Recursive

section RecursiveBridge
open Source.AssumptionV2

variable {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}

/-- **The terminal correspondence and the Source ordered trace of the closed
recursive family.** The events are the Source's (the target observes none).
Under `hEv`, once the actual root invocation corresponds to the target at a
resolved horizon, every larger horizon has the same complete result, hence the
same correspondence and ordered trace, and every smaller horizon shows a prefix. -/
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
  have done : ((root.run G program plan n).run before).1 ≠ .error (.source .timeout) := by
    intro timeout
    apply resolved
    apply corresponds.timedOut_iff.mp
    rcases actual : (root.run G program plan n).run before with ⟨result, state⟩
    rw [actual] at timeout
    cases timeout
    rfl
  refine ⟨fun k le => ?_, fun k le => hEv.events le root before⟩
  have stable := hEv.stable le root before done
  exact ⟨stable, stable ▸ corresponds⟩

/-- The legacy root of the closed family is the actual Source execution: its
view is the complete ordinary result at the same horizon, for every runtime
input and structural path. -/
theorem recursive_legacy_view (e : SourceExecution s) (n : Nat)
    (path bodyPath modsPath : List Nat) (calls : List Source.Decl) :
    View.ofRecursive (((Traversal.Invocation.items e.frame e.calldataKnown path calls e.nps
        (e.placeholder.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
        (.legacy s.items) e.initial.1).run e.glob (Program.legacy e.glob.prog) e.plan n).run
        (.nil, e.initial.2)) = .ordinary (e.result n) := by
  have forgotten := family_items_legacy_forget e.glob e.frame n e.nps e.placeholder e.plan
    e.calldataKnown path bodyPath modsPath calls s.items e.initial.1 (.nil, e.initial.2)
  unfold View.ofRecursive
  simp only [Traversal.Invocation.run]
  rw [forgotten]
  rfl

/-- On the legacy root, the recursive correspondence is the frozen final
matching of the actual Source execution: the bridge adds and removes nothing. -/
theorem recursive_legacy_corresponds_iff (e : SourceExecution s) (n : Nat)
    (path bodyPath modsPath : List Nat) (calls : List Source.Decl)
    (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (tgt : TRes (Out C H Δ)) :
    Corresponds rel m m' emb e.glob e.frame
      (View.ofRecursive (((Traversal.Invocation.items e.frame e.calldataKnown path calls e.nps
        (e.placeholder.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
        (.legacy s.items) e.initial.1).run e.glob (Program.legacy e.glob.prog) e.plan n).run
        (.nil, e.initial.2))) tgt ↔
      Simulation.Final rel m m' emb e.glob e.frame (e.result n) tgt := by
  rw [recursive_legacy_view, final_iff]

end RecursiveBridge

end Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge
