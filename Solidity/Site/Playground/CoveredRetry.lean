import Solidity.Site.PlaygroundDraft

/-! # Coverage and retry anchoring of the playground runtime

Plan step `pg-playground-covered-retry`, part of `Solidity.Goals.playground`
(H9363). For every request on which `DirectRuntime.checkWithGoals` succeeds:

* `checkWithGoals_covered`: `PlaygroundDraft.Covered rows goals`, every row the
  page shows as proved or wrong is answered by a captured goal (same function,
  same source identity, same verdict);
* `checkWithGoals_retryAnchored`: every retry capture has its first evaluation
  (`Origin`) in the same run, built from the same request and declaration, with
  a contract that differs at most in the function's body (`RetryShape`).

`PlaygroundDraft.RetrySound` is not proved here. Beyond the anchoring it needs
(a) the retry capture's verdict to be true of its own obligation, which is the
`Sound` conjunct (step `pg-playground-sound`), and (b) the annotated and the
`unrollLoops` obligations of the same declaration to agree on `Holds`, which goes
through the executable elaborator and loop lowering (`lowerLoops`, whose
correctness goal `Solidity.Goals.lowerLoopsCorrect` is still `Unstated`).
`checkWithGoals_retrySound_of` states exactly that reduction.

The runtime's plan, trace and row builder are private to
`Solidity.Tools.DirectRuntime`; `rt%` and `rt_unfold` read them by name without
changing them. The proof is a plan invariant (`PlanGood`) threaded through the
`Array.foldr` that builds the plan; result objects are only ever the shapes of
`Shaped`, so their fields are computed by `rfl`. -/

namespace Solidity.Site.Playground.CoveredRetryProof

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

/-- The private declaration `n` of `Solidity.Tools.DirectRuntime`, which this
proof reads without changing it. -/
def runtimePrivate (n : Lean.Name) : Lean.Name :=
  Lean.Name.num (`_private ++ `Solidity.Tools.DirectRuntime) 0 ++ (`Solidity.Tools.DirectRuntime ++ n)

open Elab Term Tactic Meta in
/-- `rt% n` is the private runtime declaration `n`. -/
scoped elab "rt% " id:ident : term => mkConstWithFreshMVarLevels (runtimePrivate id.getId)

open Elab Tactic Meta in
/-- `rt_unfold n at h` delta-expands the private runtime declaration `n` in `h`. -/
scoped elab "rt_unfold " id:ident " at " h:ident : tactic => withMainContext do
  let n := runtimePrivate id.getId
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← fvar.getType)
  let ty' ← deltaExpand ty (· == n)
  liftMetaTactic1 fun g => g.replaceLocalDeclDefEq fvar ty'

/-! ## Result shapes -/

/-- The objects a verification result can be: a status and a reason, and
possibly a counterexample. -/
def Shaped (r : Json) : Prop :=
  (∃ s x, r = Json.mkObj [("status", s), ("reason", x)]) ∨
  ∃ s x w, r = Json.mkObj [("status", s), ("reason", x), ("counterexample", w)]

theorem shaped_two (s x : Json) : Shaped (Json.mkObj [("status", s), ("reason", x)]) :=
  .inl ⟨s, x, rfl⟩

theorem directResult_shaped {C : Contract} (φ : Fml C []) : Shaped (directResult C φ) := by
  unfold directResult
  split
  · exact shaped_two _ _
  · split
    · exact shaped_two _ _
    · split
      · exact shaped_two _ _
      · split
        · exact .inr ⟨_, _, _, rfl⟩
        · exact shaped_two _ _

theorem compiledResult_shaped {C : Contract} (φ : Fml C []) :
    Shaped ((rt% compiledResult) C φ) := by
  show Shaped (if _ then _ else _)
  split
  · exact shaped_two _ _
  · exact directResult_shaped φ

/-- The form of a finished row: the result (its counterexample's arguments
possibly annotated) with the function, identity, reading and tag fields set. -/
theorem finishRow_form {n : Json} {name : String} {sp : Bool} {result row : Json}
    (h : (rt% finishRow) n name sp result = .ok row) :
    ∃ base v tag, field n "id" = .ok v ∧
      (base = result ∨ ∃ t, base = result.setObjVal! "counterexample" t) ∧
      row = ((((base.setObjVal! "function" (toJson name)).setObjVal! "sourceId" v).setObjVal!
        "verification" (toJson "direct")).setObjVal! "reading" (toJson "solc")).setObjVal! "tag" tag := by
  rt_unfold finishRow at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i v hv
    cases h
    refine ⟨_, v, _, hv, ?_, rfl⟩
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩

/-- A finished row keeps its result's status. -/
theorem finishRow_status {n : Json} {name : String} {sp : Bool} {result row : Json}
    (hs : Shaped result) (h : (rt% finishRow) n name sp result = .ok row) :
    row.getObjValAs? String "status" = result.getObjValAs? String "status" := by
  obtain ⟨base, v, tag, -, hb, rfl⟩ := finishRow_form h
  rcases hs with ⟨s, x, rfl⟩ | ⟨s, x, w, rfl⟩ <;> rcases hb with rfl | ⟨t, rfl⟩ <;> rfl

/-- A finished row names its function and carries the declaration's identity. -/
theorem finishRow_identity {n : Json} {name : String} {sp : Bool} {result row : Json} {i : Int}
    (hs : Shaped result) (hi : J.id? n = some i) (h : (rt% finishRow) n name sp result = .ok row) :
    row.getObjValAs? String "function" = .ok name ∧ row.getObjValAs? Int "sourceId" = .ok i := by
  obtain ⟨base, v, tag, hv, hb, rfl⟩ := finishRow_form h
  have hid : (fromJson? v : Except String Int) = .ok i := by
    simp only [field] at hv
    simp only [J.id?, Json.getObjValAs?, Json.getObjValD, hv] at hi
    cases hf : (fromJson? v : Except String Int) <;> simp_all [Except.toOption]
  rcases hs with ⟨s, x, rfl⟩ | ⟨s, x, w, rfl⟩ <;> rcases hb with rfl | ⟨t, rfl⟩ <;>
    exact ⟨rfl, hid⟩

/-! ## Plan invariants -/

/-- The runtime's private request plan. -/
abbrev Plan : Type := rt% RequestPlan

/-- The trace of a plan. -/
abbrev traceOf (p : Plan) : Except String Json × Array RequestGoalCapture := (rt% RequestPlan.trace) p

/-- Every decided row so far is answered by a capture so far. -/
def RowsCovered (rows : Array Json) (pre : List RequestGoalCapture) : Prop :=
  ∀ row ∈ rows.toList, shownOf row ≠ .unknown → ∃ g ∈ pre, Answers g row

/-- A retry capture and its first evaluation come from the same request and
declaration, and their contracts differ at most in the function's body. -/
def RetryShape (g g0 : RequestGoalCapture) : Prop :=
  g.request = g0.request ∧ g.source = g0.source ∧ g.member = g0.member ∧
  g.specified = g0.specified ∧ g.box = g0.box ∧
  ∃ name d b, g0.contract.funs = [(name, d)] ∧ g.contract.funs = [(name, { d with body := b })] ∧
    { g.contract with funs := g0.contract.funs } = g0.contract

/-- A retry capture has its first evaluation among `l`. -/
def Anchored (g : RequestGoalCapture) (l : List RequestGoalCapture) : Prop :=
  g.retry = true → ∃ g0 ∈ l, Origin g g0 ∧ RetryShape g g0

/-- After the captures `pre`, a plan's successful trace covers its rows, and
every retry capture of its trace is anchored. -/
def PlanGood (pre : List RequestGoalCapture) (p : Plan) : Prop :=
  (∀ out goals, traceOf p = (.ok out, goals) →
    ∀ row ∈ rowsOf out, shownOf row ≠ .unknown → ∃ g ∈ pre ++ goals.toList, Answers g row) ∧
  ∀ g ∈ (traceOf p).2.toList, Anchored g (pre ++ (traceOf p).2.toList)

/-- A continuation is good after any covered rows. -/
def KGood (k : Array Json → Plan) : Prop :=
  ∀ rows pre, RowsCovered rows pre → PlanGood pre (k rows)

theorem rowsCovered_mono {rows : Array Json} {pre : List RequestGoalCapture}
    (h : RowsCovered rows pre) (l : List RequestGoalCapture) : RowsCovered rows (pre ++ l) :=
  fun row hr hu => let ⟨g, hg, ha⟩ := h row hr hu; ⟨g, List.mem_append_left _ hg, ha⟩

theorem rowsCovered_push {rows : Array Json} {pre : List RequestGoalCapture} {row : Json}
    (h : RowsCovered rows pre) (hr : shownOf row ≠ .unknown → ∃ g ∈ pre, Answers g row) :
    RowsCovered (rows.push row) pre := by
  intro r hm hu
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h r hm hu
  · exact hr hu

theorem anchored_mono {g : RequestGoalCapture} {l : List RequestGoalCapture}
    (h : Anchored g l) (l' : List RequestGoalCapture) (hl : ∀ x ∈ l, x ∈ l') : Anchored g l' :=
  fun hr => let ⟨g0, hm, ho⟩ := h hr; ⟨g0, hl g0 hm, ho⟩

theorem planGood_done_error (pre : List RequestGoalCapture) (e : String) :
    PlanGood pre ((rt% RequestPlan.done) (.error e)) :=
  ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- `g` with its actual result `r`, as the trace records it. -/
def withResult (g : RequestGoalCapture) (r : Json) : RequestGoalCapture :=
  (rt% RequestGoalCapture.mk) g.request g.source g.member g.sourceId g.functionName g.specified
    g.box g.retry g.contract g.formula g.priorResult (some r)

/-- A plan that captures `g` first and then continues as `p`. -/
theorem planGood_cons {pre : List RequestGoalCapture} {g : RequestGoalCapture} {p : Plan}
    {t : Except String Json × Array RequestGoalCapture}
    (ht : t = ((traceOf p).1, #[g] ++ (traceOf p).2))
    (hg : Anchored g pre) (hp : PlanGood (pre ++ [g]) p) :
    (∀ out goals, t = (.ok out, goals) →
      ∀ row ∈ rowsOf out, shownOf row ≠ .unknown → ∃ g ∈ pre ++ goals.toList, Answers g row) ∧
    ∀ x ∈ t.2.toList, Anchored x (pre ++ t.2.toList) := by
  subst ht
  obtain ⟨hc, ha⟩ := hp
  constructor
  · intro out goals h row hr hu
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨x, hx, hax⟩ := hc out _ (Prod.ext h1 rfl) row hr hu
    exact ⟨x, by simpa using hx, hax⟩
  · intro x hx
    have hsub : ∀ y ∈ pre ++ [g] ++ (traceOf p).2.toList,
        y ∈ pre ++ (#[g] ++ (traceOf p).2).toList := by intro y hy; simpa using hy
    simp only [Array.toList_append, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact anchored_mono hg _ (fun y hy => by simp [hy])
    · exact anchored_mono (ha x hx) _ hsub

theorem planGood_listing {pre : List RequestGoalCapture} {g : RequestGoalCapture}
    {k : Unit → Plan} (hg : g.retry = false) (hk : PlanGood (pre ++ [g]) (k ())) :
    PlanGood pre ((rt% RequestPlan.listing) g k) :=
  planGood_cons rfl (fun h => absurd (hg.symm.trans h) (by decide)) hk

theorem planGood_verify {pre : List RequestGoalCapture} {g : RequestGoalCapture}
    {k : Json → Plan} (hg : Anchored g pre)
    (hk : ∀ r, Shaped r → PlanGood (pre ++ [withResult g r]) (k r)) :
    PlanGood pre ((rt% RequestPlan.verify) g k) :=
  planGood_cons rfl hg (hk _ (compiledResult_shaped _))

theorem kGood_finish : KGood fun rows =>
    (rt% RequestPlan.done) (if rows.isEmpty = true then .error "no selected functions"
      else .ok (Json.arr rows)) := by
  intro rows pre h
  constructor
  · intro out goals ht row hr hu
    have ht' : (if rows.isEmpty = true then (.error "no selected functions" : Except String Json)
        else .ok (Json.arr rows), (#[] : Array RequestGoalCapture)) = (.ok out, goals) := ht
    split at ht'
    · cases ht'
    · simp only [Prod.mk.injEq, Except.ok.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      obtain ⟨g, hg, ha⟩ := h row hr hu
      exact ⟨g, by simpa using hg, ha⟩
  · intro x hx
    cases hx

theorem kGood_foldr {nodes : Array Json} {step : Json → (Array Json → Plan) → Array Json → Plan}
    {finish : Array Json → Plan} (P : Json → Prop) (hP : ∀ n ∈ nodes, P n)
    (hs : ∀ n, P n → ∀ next, KGood next → KGood (step n next)) (hf : KGood finish) :
    KGood (nodes.foldr step finish) := by
  rw [← Array.foldr_toList]
  have hP' : ∀ n ∈ nodes.toList, P n := fun n h => hP n (Array.mem_def.mpr h)
  generalize nodes.toList = l at hP'
  induction l with
  | nil => exact hf
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact hs a (hP' a (List.mem_cons_self ..)) _ (ih fun n h => hP' n (List.mem_cons_of_mem _ h))

/-- A loop that never stops early and succeeds has run its body successfully
on every element. -/
theorem forIn_all {β : Type} {xs : Array Json} {init : β} {f : Json → β → Except String (ForInStep β)}
    {P : Json → Prop} {out : β} (hf : ∀ x b r, f x b = .ok r → P x ∧ ∃ b', r = .yield b')
    (h : forIn xs init f = .ok out) : ∀ x ∈ xs, P x := by
  rw [← Array.forIn_toList] at h
  intro x hx
  replace hx := Array.mem_def.mp hx
  generalize xs.toList = l at h hx
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.forIn_cons] at h
    cases hfa : f a init with
    | error e => rw [hfa] at h; cases h
    | ok r =>
      obtain ⟨hp, b', rfl⟩ := hf a init _ hfa
      rw [hfa] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih h hx

/-- The identity scan of `requestPlan`: every function definition has an identity. -/
def HasId (n : Json) : Prop := J.kind n = "FunctionDefinition" → ∃ i, J.id? n = some i

theorem planGood_requestPlan {request : Json} {plan : Plan}
    (hp : (rt% requestPlan) request = .ok plan) : PlanGood [] plan := by
  rt_unfold requestPlan at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  repeat' split at hp
  all_goals try (cases hp; done)
  all_goals
    rename_i hfor _ _ hnodes _
    cases hnodes
    cases hp
    have hid := forIn_all (P := HasId) (fun x b r h => by
      split at h
      · split at h
        · rename_i id hid
          split at h
          · split at h
            · cases h
            · cases h; exact ⟨fun _ => ⟨id, hid⟩, _, rfl⟩
          · cases h
        · cases h
      · rename_i hk
        cases h
        exact ⟨fun hk' => absurd (by simp [hk']) hk, _, rfl⟩) hfor
    refine kGood_foldr HasId hid ?_ kGood_finish #[] [] (fun _ h => by cases h)
    intro n hn next hnext rows pre hrows
    simp only [Id.run]
    split
    · exact planGood_done_error _ _
    · exact hnext rows pre hrows
    · rename_i name clauses hsel
      have hkind : J.kind n = "FunctionDefinition" := by
        split at hsel
        · cases hsel
        · rename_i v hv
          split at hsel
          · rename_i hfd
            simp only [node, str, Json.getObjValAs?] at hv
            simp only [J.kind, J.str?, Json.getObjValAs?, hv, Except.toOption, Option.getD]
            simpa using hfd
          · cases hsel
      obtain ⟨i, hi⟩ := hn hkind
      split
      · split
        · exact planGood_done_error _ _
        · rename_i row hrow
          refine hnext _ _ (rowsCovered_push hrows fun hu => absurd ?_ hu)
          simp only [shownOf, finishRow_status (shaped_two _ _) hrow]
          rfl
      · split
        · split
          · exact planGood_done_error _ _
          · rename_i row hrow
            refine hnext _ _ (rowsCovered_push hrows fun hu => absurd ?_ hu)
            simp only [shownOf, finishRow_status (shaped_two _ _) hrow]
            rfl
        · rename_i d goal hinit
          split at hinit
          · cases hinit
          · split at hinit
            · cases hinit
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl⟩ := hinit
              first
              | (apply planGood_listing rfl
                 split
                 · exact planGood_done_error _ _
                 · rename_i row hrow
                   refine hnext _ _ (rowsCovered_push (rowsCovered_mono hrows _) fun hu => absurd ?_ hu)
                   simp only [shownOf, finishRow_status (shaped_two _ _) hrow]
                   rfl)
              | (apply planGood_verify (fun h => Bool.noConfusion h)
                 intro r hr
                 split
                 · split
                   · split
                     · exact planGood_done_error _ _
                     · rename_i row hrow
                       refine hnext _ _ (rowsCovered_push (rowsCovered_mono hrows _) fun hu => absurd ?_ hu)
                       simp only [shownOf, finishRow_status (shaped_two _ _) hrow]
                       rfl
                   · rename_i retried hret
                     split at hret
                     · cases hret
                     · cases hret
                       refine planGood_verify (fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
                         ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, _, _, _, rfl, rfl, rfl⟩⟩) ?_
                       intro r2 hr2
                       split
                       · exact planGood_done_error _ _
                       · rename_i row hrow
                         obtain ⟨hf, hs⟩ := finishRow_identity hr2 hi hrow
                         refine hnext _ _ (rowsCovered_push (rowsCovered_mono (rowsCovered_mono hrows _) _) fun _ =>
                           ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩)
                         refine ⟨hf, ?_, r2, rfl, ?_⟩
                         · rw [hs, hi]; rfl
                         · simp only [shownOf, finishRow_status hr2 hrow]
                 · split
                   · exact planGood_done_error _ _
                   · rename_i row hrow
                     obtain ⟨hf, hs⟩ := finishRow_identity hr hi hrow
                     refine hnext _ _ (rowsCovered_push (rowsCovered_mono hrows _) fun _ =>
                       ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩)
                     refine ⟨hf, ?_, r, rfl, ?_⟩
                     · rw [hs, hi]; rfl
                     · simp only [shownOf, finishRow_status hr hrow])

/-! ## The run -/

theorem checkWithGoals_trace {request rows : Json} {goals : Array RequestGoalCapture}
    (h : checkWithGoals request = .ok (rows, goals)) :
    ∃ plan, (rt% requestPlan) request = .ok plan ∧ traceOf plan = (.ok rows, goals) := by
  unfold checkWithGoals at h
  cases hp : (rt% requestPlan) request with
  | error e => rw [hp] at h; cases h
  | ok plan =>
    rw [hp] at h
    refine ⟨plan, rfl, ?_⟩
    have h' : ((traceOf plan).1.map fun result => (result, (traceOf plan).2)) = .ok (rows, goals) := h
    revert h'
    cases traceOf plan with
    | mk result gs =>
      cases result with
      | error e => intro h'; cases h'
      | ok out =>
        intro h'
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        rfl

/-- **Coverage.** Every row the page shows as proved or wrong is answered by a
captured goal of the same function and source identity with the same verdict. -/
theorem checkWithGoals_covered (request rows : Json) (goals : Array RequestGoalCapture)
    (h : checkWithGoals request = .ok (rows, goals)) : Covered rows goals := by
  obtain ⟨plan, hp, ht⟩ := checkWithGoals_trace h
  intro row hr hu
  obtain ⟨g, hg, ha⟩ := (planGood_requestPlan hp).1 rows goals ht row hr hu
  exact ⟨g, by simpa using hg, ha⟩

/-- **Retry anchoring.** Every retry capture of a successful run has its first
evaluation (`Origin`) in the same run, built from the same request and
declaration, with a contract that differs at most in the function's body. -/
theorem checkWithGoals_retryAnchored (request rows : Json) (goals : Array RequestGoalCapture)
    (h : checkWithGoals request = .ok (rows, goals)) :
    ∀ g ∈ goals.toList, g.retry = true → ∃ g0 ∈ goals.toList, Origin g g0 ∧ RetryShape g g0 := by
  obtain ⟨plan, hp, ht⟩ := checkWithGoals_trace h
  have ha := (planGood_requestPlan hp).2
  rw [ht] at ha
  intro g hg hr
  simpa using ha g hg hr

/-- What remains of `RetrySound` once the run is anchored: a decided retry
verdict transfers to the first evaluation when the retry capture is backed
(`Sound`, plan step `pg-playground-sound`) and the annotated and loop-unrolled
obligations of the same declaration agree on `Holds`. Neither premise is
proved here; see `docs/module-map/tools.d/pg-playground-covered-retry.md`. -/
theorem checkWithGoals_retrySound_of (request rows : Json) (goals : Array RequestGoalCapture)
    (h : checkWithGoals request = .ok (rows, goals)) (hs : Sound goals)
    (hagree : ∀ g ∈ goals.toList, ∀ g0 ∈ goals.toList, g.retry = true → Origin g g0 → RetryShape g g0 →
      (Holds g.formula ↔ Holds g0.formula)) :
    RetrySound goals := by
  intro g hg hr r hres hd
  obtain ⟨g0, hg0, ho, hsh⟩ := checkWithGoals_retryAnchored request rows goals h g hg hr
  refine ⟨g0, hg0, ho, ?_⟩
  have hc := hs g hg r hres
  have he := hagree g hg g0 hg0 hr ho hsh
  revert hc
  cases shownOf r with
  | proved => exact he.mp
  | wrong => exact fun hn h0 => hn (he.mpr h0)
  | unknown => exact fun _ => trivial

end Solidity.Site.Playground.CoveredRetryProof

