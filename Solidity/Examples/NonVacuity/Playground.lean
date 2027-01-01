import Solidity.Examples.Site.Playground.CoveredRetry
import Solidity.Examples.Site.Playground.Refuses
import Solidity.Examples.Site.Playground.Witnessed

/-! # Non-vacuity of the playground goal on concrete requests

The conjuncts of `Solidity.Goals.playground` on requests of `Examples/Site`: the
refuted `wrong`, the retried loop `count`, a constructor and a refused interface.

**Proved outright**, the kernel evaluating the runtime's checker on the quoted
formulas and the captures built from them: `wrong`'s row is refuted, with a
counterexample whose one argument is `1` (`wrong_witnessed`), and its formula fails
(`wrong_sound`); `count` is first `pending`, then proved by its retry
(`count_pending`, `count_verdict`); `Sound` and `RetrySound` (`count_sound`);
`Sound` and `Witnessed` fail on changed data (`sound_refutable`,
`witnessed_refutable`); the constructor's request gives one `unsupported` row.

**Proved from premises**: that a run returns exactly these rows and captures
(`wrong_run`, `count_run`), if the function decoder and the obligation builder
answer as stated (`Decodes`, `Builds`: they call `partial` definitions, opaque to
the kernel) and, for `wrong`, the NatSpec reader too (a string computation).

**Only run, not proved**: the `#guard`s of the last section check those premises
and the quoted requests and runs in compiled code. -/

namespace Solidity.Examples.NonVacuity.Playground

open Lean Solidity Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared
open Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft Solidity.Site.Playground
open Solidity.Site.Playground.CoveredRetryProof Solidity.Site.Playground.SoundProof
open Solidity.Site.Playground.RefusesProof (getAs_none)
open Solidity.Examples.Site.PlaygroundDraft (countRequest provedRow provedRow_shown)
open Solidity.Examples.Site.Playground.Witnessed (wrongRequest)
open Solidity.Examples.Site.Playground.Refuses

/-! ## Quoting a parsed request and its captured formulas -/

section Quoting
open Elab Term Tactic Meta

/-- A JSON value as a term (the parser is opaque to the kernel). -/
partial def quoteJson : Json → TermElabM Lean.Term
  | .null => `(Json.null)
  | .bool b => `(Json.bool $(quote b))
  | .num n => do
    let m := quote n.mantissa.natAbs
    `(Json.num ⟨$(← if n.mantissa < 0 then `(-$m) else pure m), $(quote n.exponent)⟩)
  | .str s => `(Json.str $(quote s))
  | .arr xs => do `(Json.arr #[$(← xs.mapM quoteJson),*])
  | .obj kvs => do
    let fields ← kvs.toArray.mapM fun (k, v) => do `(($(quote k), $(← quoteJson v)))
    `(Json.mkObj [$fields,*])

/-- The value of one of the two quoted requests. -/
def requestOf (r : Ident) : TermElabM Json := do
  let n ← realizeGlobalConstNoOverloadWithInfo r
  let known := [(``wrongRequest, wrongRequest), (``countRequest, countRequest)]
  ofExcept ((known.lookup n).getD (.error "not a quoted request"))

/-- `parsed% r`: the JSON value `r` parses to. -/
elab "parsed% " r:ident : term => do elabTerm (← quoteJson (← requestOf r)) (mkConst ``Json)

/-- `captured% r i C`: the `i`th formula captured by the run on `r`, over `C`. -/
elab "captured% " r:ident i:num C:ident : term => do
  let (_, goals) ← ofExcept (checkWithGoals (← requestOf r))
  let some g := goals[i.getNat]? | throwError "no such capture"
  return Fml.quote (← elabTerm C none) g.formula

/-- Unfold in the goal the private constant `n` of the module `m`. -/
elab "delta_private " m:ident n:ident : tactic => withMainContext do
  let n := mkPrivateNameCore m.getId.eraseMacroScopes n.getId.eraseMacroScopes
  let ty ← deltaExpand (← instantiateMVars (← (← getMainGoal).getType)) (· == n)
  liftMetaTactic1 (·.replaceTargetDefEq ty)

end Quoting

/-! ## The runtime on a request with one entry -/

/-- What the runtime reads of a request without selectors whose contract has the
one entry `member`: proved below for each request. -/
structure Single (request source member : Json) (base : Contract) (name : String) (id : Int)
    (clauses : List KeyClause) : Prop where
  hsource : field request "contract" = .ok source
  hbase : contract executableReader source = .ok base
  noFunction : (request.getObjVal? "function").isOk = false
  noId : (request.getObjVal? "sourceId").isOk = false
  noListing : (request.getObjVal? "listing").isOk = false
  hlisting : (request.getObjValAs? Bool "listing").toOption.getD false = false
  hnodes : arr source "nodes" = .ok #[member]
  hnode : node member = .ok "FunctionDefinition"
  hkind : J.kind member = "FunctionDefinition"
  hid : J.id? member = some id
  hpos : id > 0
  hname : str member "name" = .ok name
  hvisibility : str member "visibility" = .ok "public"
  noSkip : clauses.any (·.kind == "skip") = false

abbrev specified (clauses : List KeyClause) : Bool :=
  clauses.any fun c => c.kind == "requires" || c.kind == "ensures"
abbrev boxed (clauses : List KeyClause) : Bool := clauses.any (·.kind == "box")

/-- The builder's answer for the function `name` declared by `d`. -/
abbrev Builds (C : Contract) (name : String) (clauses : List KeyClause) (φ : Fml C []) : Prop :=
  (rt% buildObligation) C name (specified clauses) (boxed clauses) = .ok φ

/-- The function decoder's answer, which the kernel cannot compute. -/
abbrev Decodes (source member : Json) (name : String) (d : FunDecl) : Prop :=
  function executableReader member source.compress = .ok (name, d)

/-- The runtime's capture, evaluated (`prior`: the evaluation it retries). -/
abbrev capture (request source member : Json) (name : String) (id : Int)
    (clauses : List KeyClause) (C : Contract) (φ : Fml C []) (prior : Option Json) :
    RequestGoalCapture :=
  (rt% RequestGoalCapture.mk) request source member id name (specified clauses) (boxed clauses)
    prior.isSome C φ prior (some ((rt% compiledResult) C φ))

/-- The row the runtime makes of a result; `null` if it makes none. -/
def rowOf (member : Json) (name : String) (specified : Bool) (result : Json) : Json :=
  ((rt% finishRow) member name specified result).toOption.getD .null

theorem eq_ok_getD {x : Except String Json} (h : x.isOk = true) :
    x = .ok (x.toOption.getD .null) := by
  cases x <;> first | rfl | cases h

theorem trace_verify (g : RequestGoalCapture) (k : Json → Plan) :
    (rt% successfulTrace) (traceOf ((rt% RequestPlan.verify) g k)) =
      ((rt% successfulTrace) (traceOf (k ((rt% compiledResult) g.contract g.formula)))).map
        fun r => (r.1, #[withResult g ((rt% compiledResult) g.contract g.formula)] ++ r.2) := by
  show _ = Except.map _ (Except.map _ (traceOf (k _)).1)
  show Except.map _ (traceOf (k _)).1 = _
  cases (traceOf (k ((rt% compiledResult) g.contract g.formula))).1 <;> rfl

section Run

variable {request source member : Json} {base : Contract} {name : String} {id : Int}
  {clauses : List KeyClause} {d : FunDecl}

/-- Unfold the plan of a `Single` request, with the decoder's answers `hs`. -/
local macro "single_plan " h:ident " with " hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (
  have hf := (getAs_none ($h).noFunction).1
  have hi := (getAs_none ($h).noId).2
  unfold checkWithGoals
  delta_private Solidity.Tools.DirectRuntime Solidity.Tools.DirectRuntime.requestPlan
  simp only [($h).hsource, ($h).hbase, ($h).noFunction, ($h).noId, ($h).noListing, ($h).hnodes,
    ($h).hnode, ($h).hid, ($h).hpos, ($h).hname, ($h).hvisibility, ($h).noSkip,
    ($h).hkind, ($h).hlisting, hf, hi, $hs,*, bind, Except.bind, pure, Except.pure,
    List.forIn_toArray, List.forIn_cons,
    List.forIn_nil, List.foldr_toArray', List.foldr_cons, List.foldr_nil, Bool.false_and,
    Bool.false_eq_true, if_false, if_true, BEq.rfl, List.contains_nil, Option.isSome_none,
    Bool.true_or, Id.run, Option.getD_some]))

/-- Whether the runtime retries `d` after the result `r`. -/
abbrev retries (r : Json) (d : FunDecl) : Bool :=
  (r.getObjValAs? String "status").toOption == some "pending" && hasAnnotatedLoop d.body

variable {φ : Fml { base with funs := [(name, d)] } []}
  {φ' : Fml { base with funs := [(name, { d with body := unrollLoops d.body })] } []} {row : Json}
  (h : Single request source member base name id clauses)
  (hc : keyClauses (docText member) = .ok clauses)
  (hd : Decodes source member name d) (hb : Builds _ name clauses φ)
include h hc

/-- An entry the function decoder refuses gives an `unsupported` row and no capture. -/
theorem run_unsupported {reason : String}
    (he : function executableReader member source.compress = .error reason)
    (hr : (rt% finishRow) member name ((rt% rowTag) base (specified clauses))
      (Json.mkObj [("status", toJson "unsupported"), ("reason", toJson reason)]) = .ok row) :
    checkWithGoals request = .ok (Json.arr #[row], #[]) := by
  single_plan h with hc, he, hr; rfl

include hd hb

/-- A first evaluation that is not retried is the run's only capture. -/
theorem run_first (hs : retries ((rt% compiledResult) _ φ) d = false)
    (hr : (rt% finishRow) member name ((rt% rowTag) base (specified clauses))
      ((rt% compiledResult) _ φ) = .ok row) :
    checkWithGoals request =
      .ok (Json.arr #[row], #[capture request source member name id clauses _ φ none]) := by
  single_plan h with hc, hd, hb
  refine (trace_verify _ _).trans ?_
  simp only [hs, hr]; rfl

/-- A pending first evaluation with an annotated loop is captured, then its retry. -/
theorem run_retry (hb' : Builds _ name clauses φ')
    (hs : retries ((rt% compiledResult) _ φ) d = true)
    (hr : (rt% finishRow) member name ((rt% rowTag) base (specified clauses))
      ((rt% compiledResult) _ φ') = .ok row) :
    checkWithGoals request = .ok (Json.arr #[row],
      #[capture request source member name id clauses _ φ none,
        capture request source member name id clauses _ φ'
          (some ((rt% compiledResult) _ φ))]) := by
  single_plan h with hc, hd, hb
  refine (trace_verify _ _).trans ?_
  simp only [hs, if_true, hb']
  refine (congrArg _ (trace_verify _ _)).trans ?_
  simp only [hr]; rfl

end Run

/-! ## The predicates on such captures and rows -/

theorem backed_capture (request source member : Json) (name : String) (id : Int)
    (clauses : List KeyClause) {C : Contract} (φ : Fml C []) (prior : Option Json)
    (ho : C.evalOrder = {}) :
    Backed (capture request source member name id clauses C φ prior) := by
  intro r hr; cases hr; exact compiledResult_claims C φ ho

theorem retrySound_pair {g0 g : RequestGoalCapture} {r : Json} (ho : Origin g g0)
    (hres : g.result = some r) (hc : Claims (shownOf r) g0.formula) : RetrySound #[g0, g] := by
  intro x hx hr r' hres' _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact absurd (ho.1.symm.trans hr) (by decide)
  · cases List.mem_singleton.mp hx; cases hres.symm.trans hres'
    exact ⟨g0, List.mem_cons_self .., ho, hc⟩

theorem statusOf_of_refuted {row : Json}
    (h : (row.getObjValAs? String "status").toOption = some "refuted") :
    statusOf row = .refuted (row.getObjVal? "counterexample").toOption := by
  simp only [statusOf, RefusesProof.toOption_some h]; rfl

theorem witnessed_one {row c : Json} (h : statusOf row = .refuted (some c)) :
    Witnessed (Json.arr #[row]) := fun x hx c' hc => by
  cases List.mem_singleton.mp hx; cases h.symm.trans hc; rfl

/-! ## Reading the requests -/

theorem split_empty : "".splitOn "\n" = [""] := by
  unfold String.splitOn
  rw [if_neg (by decide), String.splitOnAux]; simp +decide only

theorem tagWord_empty : tagWord? "" = none := by
  have : ("".dropWhile fun c => c == ' ' || c == '\t') = "" := by
    simp only [String.dropWhile, String.toSubstring, Substring.dropWhile, Substring.toString]
    rw [Substring.takeWhileAux]; rfl
  simp only [tagWord?, this]; rfl

theorem keyClauses_empty : keyClauses "" = .ok [] := by
  unfold keyClauses
  simp only [split_empty, List.forIn_cons, List.forIn_nil, tagWord_empty]; rfl

theorem invariants_empty {j : Json} (h : docText j = "") : contractInvariants j = .ok [] := by
  unfold contractInvariants contractClauses
  simp only [h, split_empty, List.forIn_cons, List.forIn_nil, tagWord_empty]; rfl

/-- A contract without NatSpec, storage or structs is read as the empty one. -/
local macro "read_contract " j:ident : tactic => `(tactic| (
  unfold contract
  delta_private Solidity.Frontend.ExecutableAst.Shared.Translate
    Solidity.Frontend.ExecutableAst.Shared.decodeContract
  simp only [invariants_empty (show docText $j = "" from rfl)]
  rfl))

/-- The parts of a request the statements below name. -/
def sourceOf (request : Json) : Json := (request.getObjVal? "contract").toOption.getD .null
def memberOf (source : Json) : Json := ((arr source "nodes").toOption.getD #[])[0]!

def empty : Contract := { vars := [] }
def wrongJson : Json := parsed% wrongRequest
def wrongSource : Json := sourceOf wrongJson
def wrongMember : Json := memberOf wrongSource
def countJson : Json := parsed% countRequest
def countSource : Json := sourceOf countJson
def countMember : Json := memberOf countSource

/-- `wrong`'s one clause, `ensures \result == 0`. -/
def wrongClauses : List KeyClause := [{ kind := "ensures", text := "\\result == 0" }]

/-- The fields of `Single` are read off the request. -/
local macro "read_single " j:ident : tactic => `(tactic| exact
  ⟨rfl, by read_contract $j, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl,
    by decide⟩)

theorem wrong_single : Single wrongJson wrongSource wrongMember empty "wrong" 9 wrongClauses := by
  read_single wrongSource
theorem count_single : Single countJson countSource countMember empty "count" 25 [] := by
  read_single countSource
theorem ctor_single : Single ctorRequest withCtor ctor empty "" 7 [] := by read_single withCtor

/-! ## The captured goals -/

def wrongDecl : FunDecl :=
  { params := [("value", .prim .uint)], rets := [("result", .prim .uint)],
    body := [.ret (some (.name "value"))], spec := { ensures := [.binop .eqB .result (.num 0)] } }
def wrongContract : Contract := { vars := [], funs := [("wrong", wrongDecl)] }
def wrongFormula : Fml wrongContract [] := captured% wrongRequest 0 wrongContract

/-- `uint r; while (r < 3) r++; assert(r == 3);`, the loop annotated. -/
def countDecl : FunDecl :=
  let r : RawExpr := .name "r"
  { params := [], rets := [("r", .prim .uint)]
    body := [
      .whileLoop { dec := some (.binop .sub (.num 3) r), qinv := [.expr (.binop .le r (.num 3)),
          .all .uint "q" (.imp (.binop .lt (.name "q") r) (.binop .lt (.name "q") (.num 3)))] }
        (.binop .lt r (.num 3)) [.block [.incDec .postInc r]],
      .assert (.binop .eqB r (.num 3))] }
def countContract : Contract := { vars := [], funs := [("count", countDecl)] }
def countFormula : Fml countContract [] := captured% countRequest 0 countContract
/-- The retry's contract: the loop's annotation is cleared. -/
def retryContract : Contract :=
  { vars := [], funs := [("count", { countDecl with body := unrollLoops countDecl.body })] }
def retryFormula : Fml retryContract [] := captured% countRequest 1 retryContract

def wrongResult : Json := (rt% compiledResult) wrongContract wrongFormula
def countResult : Json := (rt% compiledResult) countContract countFormula
def retryResult : Json := (rt% compiledResult) retryContract retryFormula
def wrongRow : Json := rowOf wrongMember "wrong" true wrongResult
def countRow : Json := rowOf countMember "count" false retryResult

def wrongGoal : RequestGoalCapture :=
  capture wrongJson wrongSource wrongMember "wrong" 9 wrongClauses wrongContract wrongFormula none
def countGoal : RequestGoalCapture :=
  capture countJson countSource countMember "count" 25 [] countContract countFormula none
def retryGoal : RequestGoalCapture :=
  capture countJson countSource countMember "count" 25 [] retryContract retryFormula
    (some countResult)

/-- The value of a counterexample's one argument. -/
def argument (witness : Json) : Option String :=
  match (witness.getObjValAs? (Array Json) "arguments").toOption with
  | some #[a] => (a.getObjValAs? String "value").toOption
  | _ => none

/-- `wrong` is shown as wrong, its row carrying the argument `value = 1`. -/
theorem wrong_verdict : ((rt% finishRow) wrongMember "wrong" true wrongResult).isOk = true ∧
    shownOf wrongResult = .wrong ∧ shownOf wrongRow = .wrong ∧
    (wrongRow.getObjValAs? String "status").toOption = some "refuted" ∧
    (wrongRow.getObjVal? "counterexample").toOption.bind argument = some "1" := by decide +kernel

/-- The retry of `count` is shown as proved. -/
theorem count_verdict : ((rt% finishRow) countMember "count" false retryResult).isOk = true ∧
    shownOf retryResult = .proved ∧ shownOf countRow = .proved := by decide +kernel

theorem count_valid : Fml.Valid countFormula := by sol_auto

/-- The checker does not decide the annotated `count`. The random counterexample
search, opaque to the kernel, finds nothing since the formula is valid. -/
theorem count_pending : countResult = Json.mkObj [("status", toJson "pending"),
    ("reason", toJson "checker did not decide")] := by
  have hc : Fml.callsBack false countFormula = false := by decide +kernel
  have hr : (((Seq.run .all (fun {_} H φ => (rt% arithmeticLeaf) H φ) Seq.refuteLanded 1024 .nil
      countFormula 1024).map (·.1)).any List.isEmpty) = false := by decide +kernel
  have hs : (((SpecProposal.residue 128 .all .nil countFormula).any List.isEmpty)) = false := by
    decide +kernel
  have ha : Tools.directArithmetic countFormula = false := by decide +kernel
  have hw : Tools.directSourceWitness countContract countFormula = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun _ h => directSourceWitness_refutes h count_valid
  unfold countResult
  delta_private Solidity.Tools.DirectRuntime Solidity.Tools.DirectRuntime.compiledResult
  refine (if_neg (by simpa [hc] using hr)).trans ?_
  unfold directResult; rw [if_neg (by simp [hc])]; split
  · rename_i h; simp [h] at hs
  · rw [if_neg (by simp [ha]), hw]

/-! ## (1)–(3): the runs, their captures and verdicts -/

/-- The page's run on `wrong`: one captured goal, which covers the one row. -/
theorem wrong_run (hc : keyClauses (docText wrongMember) = .ok wrongClauses)
    (hd : Decodes wrongSource wrongMember "wrong" wrongDecl)
    (hb : Builds wrongContract "wrong" wrongClauses wrongFormula) :
    checkWithGoals wrongJson = .ok (Json.arr #[wrongRow], #[wrongGoal]) ∧
      Covered (Json.arr #[wrongRow]) #[wrongGoal] ∧ shownOf wrongRow ≠ .unknown := by
  have h := run_first (d := wrongDecl) wrong_single hc hd hb (Bool.and_false _)
    (eq_ok_getD wrong_verdict.1)
  exact ⟨h, checkWithGoals_covered _ _ _ h, by rw [wrong_verdict.2.2.1]; decide⟩

/-- The page's run on `count`: the first evaluation and its retry are captured,
the row is the retry's. -/
theorem count_run (hd : Decodes countSource countMember "count" countDecl)
    (hb : Builds countContract "count" [] countFormula)
    (hb' : Builds retryContract "count" [] retryFormula) :
    checkWithGoals countJson = .ok (Json.arr #[countRow], #[countGoal, retryGoal]) :=
  run_retry (d := countDecl) count_single keyClauses_empty hd hb hb'
    ((congrArg (retries · countDecl) count_pending).trans rfl) (eq_ok_getD count_verdict.1)

theorem fails_of_wrong {C : Contract} {φ : Fml C []} (ho : C.evalOrder = {})
    (h : shownOf ((rt% compiledResult) C φ) = .wrong) : ¬ Holds φ := by
  have := compiledResult_claims C φ ho
  rwa [h] at this

/-- `Sound` of `wrong`'s capture says that the refuted formula fails. -/
theorem wrong_sound : Sound #[wrongGoal] ∧ wrongGoal.result.map shownOf = some .wrong ∧
    ¬ Holds wrongFormula :=
  ⟨fun _ hg => List.mem_singleton.mp hg ▸ backed_capture _ _ _ _ _ _ _ _ rfl,
    congrArg some wrong_verdict.2.1, fails_of_wrong rfl wrong_verdict.2.1⟩

/-- `count`'s captures satisfy `Sound` and `RetrySound`, each about a proved
verdict of the retry, whose first evaluation is `count`'s pending one. -/
theorem count_sound : Sound #[countGoal, retryGoal] ∧ RetrySound #[countGoal, retryGoal] ∧
    retryGoal.retry = true ∧ retryGoal.result.map shownOf = some .proved ∧
    Origin retryGoal countGoal := by
  have ho : Origin retryGoal countGoal := ⟨rfl, rfl, rfl, rfl⟩
  have hv : Holds countFormula := holds_of_valid rfl (by decide +kernel) count_valid
  refine ⟨fun g hg => ?_, retrySound_pair (r := retryResult) ho rfl
    (by rw [count_verdict.2.1]; exact hv), rfl, congrArg some count_verdict.2.1, ho⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · exact backed_capture _ _ _ _ _ _ _ _ rfl
  · exact List.mem_singleton.mp hg ▸ backed_capture _ _ _ _ _ _ _ _ rfl

/-- The premise of `Witnessed` holds of `wrong`'s row, with its counterexample. -/
theorem wrong_witnessed : Witnessed (Json.arr #[wrongRow]) ∧
    ∃ c, statusOf wrongRow = .refuted (some c) ∧ argument c = some "1" := by
  obtain ⟨-, -, -, hs, hw⟩ := wrong_verdict
  obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp hw
  have he := (statusOf_of_refuted hs).trans (congrArg _ hc)
  exact ⟨witnessed_one he, c, he, ha⟩

/-! ## (4): refusals -/

def ctorRow : Json := rowOf ctor "" false
  (Json.mkObj [("status", toJson "unsupported"), ("reason", toJson "constructor or modifiers")])

/-- The constructor's request succeeds, with one `unsupported` row and no
capture. No premise: the decoder refuses before any opaque reader runs. -/
theorem ctor_run : checkWithGoals ctorRequest = .ok (Json.arr #[ctorRow], #[]) ∧
    (ctorRow.getObjValAs? String "status").toOption = some "unsupported" :=
  ⟨run_unsupported ctor_single keyClauses_empty rfl (eq_ok_getD rfl), rfl⟩

/-- So `Refuses` has a case: a successful run, a non-admitted entry, its rejecting row. -/
theorem ctor_refused_row : ∃ rows, Solidity.Tools.DirectRuntime.check ctorRequest = .ok rows ∧
    ctor ∈ entries withCtor ∧ ¬ Admitted withCtor ctor ∧
    ∃ row ∈ rowsOf rows, row.getObjVal? "sourceId" = ctor.getObjVal? "id" ∧ Rejects row := by
  have h : Solidity.Tools.DirectRuntime.check ctorRequest = .ok (Json.arr #[ctorRow]) := by
    rw [← checkWithGoals_forget, ctor_run.1]; rfl
  obtain ⟨⟨row, hr, hi⟩, hj⟩ := ctor_refused h
  exact ⟨_, h, ctor_entry ▸ List.mem_singleton.mpr rfl, ctor_not_admitted, row, hr, hi,
    hj row hr hi⟩

/-- The interface is refused as a whole, by the landed `interface_refused`; and
`Refuses`, which speaks of the runtime itself, holds of every request. -/
example : (∃ r, Solidity.Tools.DirectRuntime.check interfaceRequest = .error r) ∧
    ∀ request, Refuses request := ⟨interface_refused, RefusesProof.refuses_all⟩

/-! ## (5): `Sound` and `Witnessed` can fail -/

/-- `wrong`'s capture with its verdict changed to proved is not sound. -/
theorem sound_refutable : ¬ Sound #[withResult wrongGoal provedRow] := fun h => by
  have := h _ (List.mem_singleton.mpr rfl) provedRow rfl
  rw [provedRow_shown] at this; exact wrong_sound.2.2 this

/-- `wrong`'s row without its counterexample. -/
def erasedRow : Json := match wrongRow with
  | .obj kvs => .obj (kvs.erase "counterexample")
  | j => j

/-- It is not witnessed. -/
theorem witnessed_refutable : ¬ Witnessed (Json.arr #[erasedRow]) := fun h => by
  have hs : (erasedRow.getObjValAs? String "status").toOption = some "refuted" ∧
      (erasedRow.getObjVal? "counterexample").toOption.isSome = false := by decide +kernel
  have := h _ (List.mem_singleton.mpr rfl) _ (statusOf_of_refuted hs.1)
  exact Bool.noConfusion (hs.2.symm.trans this)

/-! ## Only run: the premises and the runs

Compiled code, not proofs. Declarations are compared as printed, formulas as quoted. -/

def decodes (source member : Json) (name : String) (d : FunDecl) : Bool :=
  (function executableReader member source.compress).toOption.any fun (n, d') =>
    n == name && reprStr d' == reprStr d

def builds (C : Contract) (name : String) (clauses : List KeyClause) (φ : Fml C []) : Bool :=
  ((rt% buildObligation) C name (specified clauses) (boxed clauses)).toOption.any fun ψ =>
    Fml.quote (mkConst `C) ψ == Fml.quote (mkConst `C) φ

#guard wrongRequest.toOption == some wrongJson
#guard countRequest.toOption == some countJson
#guard decodes wrongSource wrongMember "wrong" wrongDecl
#guard (keyClauses (docText wrongMember)).toOption.map (·.map fun c => (c.kind, c.text,
  c.lexicalNames)) == some [("ensures", "\\result == 0", [])]
#guard builds wrongContract "wrong" wrongClauses wrongFormula
#guard decodes countSource countMember "count" countDecl
#guard builds countContract "count" [] countFormula
#guard builds retryContract "count" [] retryFormula

/-- A run's rows, and each capture's `retry` flag and result. -/
def ran (request : Json) : Option (Json × List (Bool × Option Json)) :=
  (checkWithGoals request).toOption.map fun (rows, goals) =>
    (rows, goals.toList.map fun g => (g.retry, g.result))

#guard ran wrongJson == some (Json.arr #[wrongRow], [(false, some wrongResult)])
#guard ran countJson ==
  some (Json.arr #[countRow], [(false, some countResult), (true, some retryResult)])

/-- info: 'Solidity.Examples.NonVacuity.Playground.wrong_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrong_run
/-- info: 'Solidity.Examples.NonVacuity.Playground.count_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_run
/-- info: 'Solidity.Examples.NonVacuity.Playground.count_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_sound
/-- info: 'Solidity.Examples.NonVacuity.Playground.wrong_witnessed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrong_witnessed
/-- info: 'Solidity.Examples.NonVacuity.Playground.ctor_refused_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ctor_refused_row
/-- info: 'Solidity.Examples.NonVacuity.Playground.sound_refutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sound_refutable
/-- info: 'Solidity.Examples.NonVacuity.Playground.witnessed_refutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms witnessed_refutable

end Solidity.Examples.NonVacuity.Playground
