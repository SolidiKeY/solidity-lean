import Solidity.Site.Playground.CoveredRetry

/-! # Retry obligations of the playground runtime: what the run fixes

Plan step `pg-playground-retry-agree`, part of `Solidity.Goals.playground`
(H9363), the `RetrySound` conjunct. `CoveredRetry.lean` reduces `RetrySound` to
premise (b): a retry capture's obligation and its first evaluation's agree on
`PlaygroundDraft.Holds`. This module removes the run from that premise.

* `unrollLoops_eq_map`, `hasAnnotatedLoop_eq_any`: the total
  `DirectRuntime.unrollLoops` and `hasAnnotatedLoop` (H10038) satisfy the
  defining equations of the `partial def`s they replace;
  `hasAnnotatedLoop_unrollLoops`: no annotation is left after `unrollLoops`.
* `checkWithGoals_built`: every capture of a successful run is `Built`: its
  contract is the decoded contract with the decoded declaration as its only
  function (the body through `unrollLoops` for a retry), and its formula is the
  runtime's obligation builder on that contract.
* `checkWithGoals_retrySound_of_obligationsAgree`: `RetrySound` from
  `ObligationsAgree`, a statement about the obligation builder alone (one
  decoded declaration, its body against `unrollLoops` of its body).

`ObligationsAgree` itself is not proved, and with it `RetrySound` stays an open
gap (H10080). The builder runs kernel-opaque
`partial def`s on the two bodies, so their results cannot be related:

* `Solidity.elabStmtP` (`Syntax/Elab/Stmt.lean`), on the plain path through
  `elabProgAtS.go` and on the specified path through `specObligation`'s
  `elabStmtsP` (with the partial `elabCallRet`). Its defining equation exists
  only under the open goal `Solidity.Goals.elabKernelTotal`;
* `Solidity.Frontend.hasLoopReturn` (`Frontend/Import.lean`), on the plain path
  through `lowerBodyLoops`; no equation of it exists.

Two more facts a later proof has to meet: `lowerLoop` lowers an unannotated
`while` with an effectful condition differently from an annotated one, and
`elabProgAtS.go` seeds fresh names from `RawStmt.namesList`, which reads
annotation expressions. So the two programs are not equal up to annotations
alone. `obligationsAgree_of_fixed` is the part that needs none of this: a body
`unrollLoops` leaves unchanged. -/

namespace Solidity.Site.Playground.RetryAgreeProof

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared
open Solidity.Site.Playground.CoveredRetryProof

/-! ## `unrollLoops` -/

/-- The defining equation of the `partial def` that `unrollLoops` replaces:
each statement's blocks unrolled, then a loop's annotation cleared. -/
theorem unrollLoops_eq_map (ss : List RawStmt) :
    unrollLoops ss = ss.map fun s => match s.mapBlocks unrollLoops with
      | .whileLoop _ c b => .whileLoop {} c b
      | .forLoop _ i c u b => .forLoop {} i c u b
      | .doWhile _ b c => .doWhile {} b c
      | .loop _ c b => .loop {} c b
      | s => s := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [unrollLoops, List.map_cons, ← ih]
    congr 1
    cases s <;> rfl

/-- The defining equation of the `partial def` that `hasAnnotatedLoop` replaces
(`loopAnnotated` is its inline `annotated`). -/
theorem hasAnnotatedLoop_eq_any (ss : List RawStmt) :
    hasAnnotatedLoop ss = ss.any fun s => loopAnnotated s || s.blocks.any hasAnnotatedLoop := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [hasAnnotatedLoop, List.any_cons, ← ih]
    congr 1
    cases s <;> simp [hasAnnotatedStmt, loopAnnotated, RawStmt.blocks, Bool.or_assoc]

mutual

theorem hasAnnotatedStmt_unrollStmt (s : RawStmt) : hasAnnotatedStmt (unrollStmt s) = false := by
  cases s <;> simp [unrollStmt, hasAnnotatedStmt, loopAnnotated, hasAnnotatedLoop_unrollLoops]

/-- After `unrollLoops` no loop is annotated, at any depth: `unrollLoops` erases
every annotation `hasAnnotatedLoop` reads. -/
theorem hasAnnotatedLoop_unrollLoops (ss : List RawStmt) :
    hasAnnotatedLoop (unrollLoops ss) = false := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp [unrollLoops, hasAnnotatedLoop, hasAnnotatedStmt_unrollStmt s, hasAnnotatedLoop_unrollLoops ss]

end

/-! ## What a capture is built from -/

/-- The runtime's obligation builder (its private `buildObligation`, unfolded):
the shared builder with the producer callbacks `DirectRuntime` uses. -/
abbrev build (C : Contract) (name : String) (specified box : Bool) : Except String (Fml C []) :=
  obligation lowerBodyLoops (fun C Γ => Problem.callPre C Γ false [] false [] true)
    C name specified box

/-- A contract with an obligation of it. -/
abbrev Obl : Type := (C : Contract) × Fml C []

/-- `Holds` of a packed obligation. -/
def Obl.Holds (o : Obl) : Prop := PlaygroundDraft.Holds o.2

/-- The declaration a capture verifies: the decoded one, its body through
`unrollLoops` for a retry. -/
def declFor (retry : Bool) (d : FunDecl) : FunDecl :=
  if retry then { d with body := unrollLoops d.body } else d

/-- A capture is built from its own retained source and member: the decoded
contract with the decoded declaration (`declFor`) as its only function, and the
builder's obligation on that contract. -/
def Built (g : RequestGoalCapture) : Prop :=
  ∃ base x d φ, contract executableReader g.source = .ok base ∧
    function executableReader g.member g.source.compress = .ok (x, d) ∧
    build { base with funs := [(g.functionName, declFor g.retry d)] } g.functionName
      g.specified g.box = .ok φ ∧
    (⟨g.contract, g.formula⟩ : Obl) = ⟨_, φ⟩

/-- A built capture's contract has exactly its own function. -/
theorem Built.funs {g : RequestGoalCapture} (h : Built g) :
    ∃ d, g.contract.funs = [(g.functionName, d)] := by
  obtain ⟨base, x, d, φ, -, -, -, he⟩ := h
  exact ⟨_, congrArg (fun o : Obl => o.1.funs) he⟩

/-- Premise (b) without the run: for one decoded contract and declaration, the
builder's obligation on the body through `unrollLoops` and on the body as
written agree on `Holds`. -/
def ObligationsAgree : Prop :=
  ∀ (source member : Json) (base : Contract) (x name : String) (d : FunDecl) (specified box : Bool)
    (φ : Fml { base with funs := [(name, d)] } [])
    (φ' : Fml { base with funs := [(name, { d with body := unrollLoops d.body })] } []),
    contract executableReader source = .ok base →
    function executableReader member source.compress = .ok (x, d) →
    build { base with funs := [(name, d)] } name specified box = .ok φ →
    build { base with funs := [(name, { d with body := unrollLoops d.body })] } name specified box
      = .ok φ' →
    (Holds φ' ↔ Holds φ)

/-- The two obligations of one declaration whose body `unrollLoops` leaves
unchanged (no loop annotation at any depth) are the same obligation. -/
theorem obligationsAgree_of_fixed {base : Contract} {name : String} {d : FunDecl}
    {specified box : Bool} (hd : unrollLoops d.body = d.body)
    {φ : Fml { base with funs := [(name, d)] } []}
    {φ' : Fml { base with funs := [(name, { d with body := unrollLoops d.body })] } []}
    (h : build { base with funs := [(name, d)] } name specified box = .ok φ)
    (h' : build { base with funs := [(name, { d with body := unrollLoops d.body })] } name
      specified box = .ok φ') :
    Holds φ' ↔ Holds φ := by
  have hO : (⟨_, φ'⟩ : Obl) = ⟨_, φ⟩ := by
    revert φ' h'
    rw [hd]
    intro φ' h'
    cases h.symm.trans h'
    rfl
  exact iff_of_eq (congrArg Obl.Holds hO)

/-- `ObligationsAgree` at a retry's and a first evaluation's capture data. -/
theorem agree_of_data (hA : ObligationsAgree) {source member : Json} {base : Contract}
    {x n n0 : String} {d : FunDecl} {r r0 sp sp0 bx bx0 : Bool}
    (hb : contract executableReader source = .ok base)
    (hf : function executableReader member source.compress = .ok (x, d))
    (hr : r = true) (hr0 : r0 = false) (hn : n0 = n) (hsp : sp = sp0) (hbx : bx = bx0)
    {φ : Fml { base with funs := [(n, declFor r d)] } []}
    {φ0 : Fml { base with funs := [(n0, declFor r0 d)] } []}
    (hφ : build { base with funs := [(n, declFor r d)] } n sp bx = .ok φ)
    (hφ0 : build { base with funs := [(n0, declFor r0 d)] } n0 sp0 bx0 = .ok φ0) :
    Obl.Holds ⟨_, φ⟩ ↔ Obl.Holds ⟨_, φ0⟩ := by
  subst hr hr0 hn hsp hbx
  exact hA source member base x _ d _ _ φ0 φ hb hf hφ0 hφ

/-- A retry capture and its first evaluation, both built, agree on `Holds`
when the builder's two obligations do. -/
theorem agree_of_built (hA : ObligationsAgree) {g g0 : RequestGoalCapture} (hg : Built g)
    (hg0 : Built g0) (hr : g.retry = true) (ho : Origin g g0) (hs : RetryShape g g0) :
    Holds g.formula ↔ Holds g0.formula := by
  obtain ⟨base, x, d, φ, hb, hf, hφ, he⟩ := hg
  obtain ⟨base0, x0, d0, φ0, hb0, hf0, hφ0, he0⟩ := hg0
  obtain ⟨hr0, hn, -, -⟩ := ho
  obtain ⟨-, hsrc, hmem, hsp, hbx, -⟩ := hs
  rw [hsrc] at hb hf
  rw [hmem] at hf
  cases hb.symm.trans hb0
  cases hf.symm.trans hf0
  show Obl.Holds ⟨g.contract, g.formula⟩ ↔ Obl.Holds ⟨g0.contract, g0.formula⟩
  rw [he, he0]
  exact agree_of_data hA hb0 hf0 hr hr0 hn hsp hbx hφ hφ0

/-! ## Every capture of a run is built -/

/-- Every capture of a plan's trace is built. -/
structure PlanBuilt (p : Plan) : Prop where
  all : ∀ g ∈ (traceOf p).2.toList, Built g

/-- A continuation whose plans are built. -/
def KBuilt (k : Array Json → Plan) : Prop := ∀ rows, PlanBuilt (k rows)

theorem planBuilt_done (r : Except String Json) : PlanBuilt ((rt% RequestPlan.done) r) :=
  ⟨fun _ h => by cases h⟩

theorem planBuilt_cons {g : RequestGoalCapture} {p : Plan}
    {t : Except String Json × Array RequestGoalCapture}
    (ht : t = ((traceOf p).1, #[g] ++ (traceOf p).2)) (hg : Built g) (hp : PlanBuilt p) :
    ∀ x ∈ t.2.toList, Built x := by
  subst ht
  intro x hx
  simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | hx
  · exact hg
  · exact hp.all x hx

theorem planBuilt_listing {g : RequestGoalCapture} {k : Unit → Plan} (hg : Built g)
    (hk : PlanBuilt (k ())) : PlanBuilt ((rt% RequestPlan.listing) g k) :=
  ⟨planBuilt_cons rfl hg hk⟩

theorem planBuilt_verify {g : RequestGoalCapture} {k : Json → Plan} (hg : Built g)
    (hk : ∀ r, PlanBuilt (k r)) : PlanBuilt ((rt% RequestPlan.verify) g k) :=
  ⟨planBuilt_cons (g := withResult g _) rfl hg (hk _)⟩

theorem kBuilt_foldr {nodes : Array Json} {step : Json → (Array Json → Plan) → Array Json → Plan}
    {finish : Array Json → Plan} (hs : ∀ n next, KBuilt next → KBuilt (step n next))
    (hf : KBuilt finish) : KBuilt (nodes.foldr step finish) := by
  rw [← Array.foldr_toList]
  induction nodes.toList with
  | nil => exact hf
  | cons a l ih => exact hs a _ ih

/-- Pushing a finished row keeps the plan built: a row is no capture. -/
theorem planBuilt_push {next : Array Json → Plan} (hnext : KBuilt next) {rows : Array Json}
    {n : Json} {name : String} {sp : Bool} {result : Json} :
    PlanBuilt (match (rt% finishRow) n name sp result with
      | .error reason => (rt% RequestPlan.done) (.error reason)
      | .ok result => next (rows.push result)) := by
  split
  · exact planBuilt_done _
  · exact hnext _

/-- A first evaluation's capture, as `requestPlan` constructs it, is built. -/
theorem built_first {request source n : Json} {id : Int} {name x : String} {sp bx : Bool}
    {base : Contract} {d : FunDecl} {φ : Fml { base with funs := [(name, d)] } []}
    {prior result : Option Json} (hb : contract executableReader source = .ok base)
    (hf : function executableReader n source.compress = .ok (x, d))
    (hφ : (rt% buildObligation) { base with funs := [(name, d)] } name sp bx = .ok φ) :
    Built ((rt% RequestGoalCapture.mk) request source n id name sp bx false
      { base with funs := [(name, d)] } φ prior result) :=
  ⟨base, x, d, φ, hb, hf, hφ, rfl⟩

/-- A retry's capture, as `requestPlan` constructs it, is built. -/
theorem built_retry {request source n : Json} {id : Int} {name x : String} {sp bx : Bool}
    {base : Contract} {d : FunDecl}
    {φ : Fml { base with funs := [(name, { d with body := unrollLoops d.body })] } []}
    {prior result : Option Json} (hb : contract executableReader source = .ok base)
    (hf : function executableReader n source.compress = .ok (x, d))
    (hφ : (rt% buildObligation)
      { base with funs := [(name, { d with body := unrollLoops d.body })] } name sp bx = .ok φ) :
    Built ((rt% RequestGoalCapture.mk) request source n id name sp bx true
      { base with funs := [(name, { d with body := unrollLoops d.body })] } φ prior result) :=
  ⟨base, x, d, φ, hb, hf, hφ, rfl⟩

theorem planBuilt_requestPlan {request : Json} {plan : Plan}
    (hp : (rt% requestPlan) request = .ok plan) : PlanBuilt plan := by
  rt_unfold requestPlan at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  repeat' split at hp
  all_goals try (cases hp; done)
  all_goals
    rename_i hfor _ _ hnodes _
    cases hnodes
    cases hp
    refine kBuilt_foldr ?_ (fun _ => planBuilt_done _) #[]
    intro n next hnext rows
    simp only [Id.run]
    split
    · exact planBuilt_done _
    · exact hnext rows
    · rename_i name clauses hsel
      split
      · exact planBuilt_push (rows := rows) hnext
      · split
        · exact planBuilt_push (rows := rows) hnext
        · rename_i d goal hinit
          have hbase := ‹contract executableReader _ = Except.ok _›
          split at hinit
          · cases hinit
          · rename_i _ vd hfun
            obtain ⟨x, d'⟩ := vd
            split at hinit
            · cases hinit
            · rename_i _ φ hbuild
              simp only [Except.ok.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl⟩ := hinit
              first
              | exact planBuilt_listing (built_first hbase hfun hbuild) (planBuilt_push (rows := rows) hnext)
              | (apply planBuilt_verify (built_first hbase hfun hbuild)
                 intro r
                 split
                 · split
                   · exact planBuilt_push (rows := rows) hnext
                   · rename_i retried hret
                     split at hret
                     · cases hret
                     · rename_i _ φ' hbuild'
                       cases hret
                       exact planBuilt_verify (built_retry hbase hfun hbuild')
                         (fun _ => planBuilt_push (rows := rows) hnext)
                 · exact planBuilt_push (rows := rows) hnext)

/-! ## The run -/

/-- **Captures are built.** Every capture of a successful run is the builder's
obligation on the decoded contract with the decoded declaration as its only
function, its body through `unrollLoops` for a retry. -/
theorem checkWithGoals_built (request rows : Json) (goals : Array RequestGoalCapture)
    (h : checkWithGoals request = .ok (rows, goals)) : ∀ g ∈ goals.toList, Built g := by
  obtain ⟨plan, hp, ht⟩ := checkWithGoals_trace h
  have hb := (planBuilt_requestPlan hp).all
  rw [ht] at hb
  exact hb

/-- Premise (b) of `checkWithGoals_retrySound_of_agree` from `ObligationsAgree`:
each retry capture's obligation and its anchored first evaluation's agree on
`Holds` when the builder's two obligations of one declaration do. -/
theorem checkWithGoals_agree_of_obligationsAgree (request rows : Json)
    (goals : Array RequestGoalCapture) (h : checkWithGoals request = .ok (rows, goals))
    (hA : ObligationsAgree) :
    ∀ g ∈ goals.toList, ∀ g0 ∈ goals.toList, g.retry = true → Origin g g0 → RetryShape g g0 →
      (Holds g.formula ↔ Holds g0.formula) := fun g hg g0 hg0 hr ho hs =>
  agree_of_built hA (checkWithGoals_built request rows goals h g hg)
    (checkWithGoals_built request rows goals h g0 hg0) hr ho hs

/-- `RetrySound` of every successful run, from `ObligationsAgree` alone: the
run, its anchoring and `Sound` are discharged. `ObligationsAgree` stays open
(see the module comment); this is not yet `checkWithGoals_retrySound`. -/
theorem checkWithGoals_retrySound_of_obligationsAgree (request rows : Json)
    (goals : Array RequestGoalCapture) (h : checkWithGoals request = .ok (rows, goals))
    (hA : ObligationsAgree) : RetrySound goals :=
  checkWithGoals_retrySound_of_agree request rows goals h
    (checkWithGoals_agree_of_obligationsAgree request rows goals h hA)

end Solidity.Site.Playground.RetryAgreeProof
