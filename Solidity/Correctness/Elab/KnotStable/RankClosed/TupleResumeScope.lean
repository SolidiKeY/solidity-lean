import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequestSites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleClosed

/-!
A counterexample to the universal scope comparison of resumed slice tuples.
The V2 relation records a callback in a failing prefix, then runs the resumed
producer from the original reader, state and memo. The wrapper is extensionally
equal to the resumed producer for every knot. The extra request is a
certificate site and the production constructor guard forbids it at this reader.

`ResumeScopedV2` records a comparison on one chosen certificate.
`ResumeDecreaseV2` requires the scope and potential comparisons on that
same certificate, and `resumeDecrease_iff_v2` connects it to the existing
input for either slice tuple arm. `resumed_scope` constructs one certificate
of the resumed producer at an arbitrary callback knot and proves equal scope
rank at every site it lists.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TupleResumeScope

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtTraceExistence
open StatementRequestSites (ResumeScoped Resumed SliceTuple scopePart)
open StatementClosed (Lower)
open StatementSliceTuplesGeneralOrder (ResumeDecrease resumed)

variable [FreshNames]

omit [FreshNames] in
private theorem caughtPrefix {C : Contract} {β : Type}
    (k : DecodeKnot C) (F : DecodeKnot C → ElabM β) (i : Call) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) {sites}
    (trace : DecodeTraceV2 C k F sc st memo sites) :
    DecodeReachedV2 k F sc st memo ⟨i, sc, st, memo⟩ := by
  let G : DecodeKnot C → Call.Res C i → ElabM β :=
    fun _ _ => throw "discarded prefix"
  let discarded (K : DecodeKnot C) : ElabM β := K i >>= G K
  have call : DecodeTraceV2 C k (fun K => K i) sc st memo [⟨i, sc, st, memo⟩] :=
    .ofV1 (.call i sc st memo)
  have prefixTrace : ∃ err, DecodeTraceV2 C k discarded sc st memo [⟨i, sc, st, memo⟩] ∧
      discarded k sc st memo = .error err := by
    cases run : k i sc st memo with
    | error err => exact ⟨err, .bindError (G := G) call run, by
        change Except.bind (k i sc st memo) (fun _ => .error "discarded prefix") = _
        rw [run] <;> rfl⟩
    | ok out =>
      rcases out with ⟨⟨v, next⟩, nm⟩
      have suffix : DecodeTraceV2 C k (fun K => G K v) sc next nm [] :=
        .ofV1 (.constant _ sc next nm)
      refine ⟨"discarded prefix", ?_, ?_⟩
      · simpa only [List.append_nil] using DecodeTraceV2.bindOk (G := G) call run suffix
      · change Except.bind (k i sc st memo) (fun _ => .error "discarded prefix") = _
        rw [run] <;> rfl
  obtain ⟨err, traced, failed⟩ := prefixTrace
  have extra := DecodeTraceV2.catchError (H := fun K _ => F K) traced failed trace
  have eq : (fun K => tryCatch (discarded K) (fun _ => F K)) = F := by
    funext K r state m
    change Except.tryCatch (Except.bind (K i r state m) (fun _ => .error "discarded prefix"))
      (fun _ => F K r state m) = _
    cases K i r state m <;> rfl
  rw [eq] at extra
  exact ⟨_, extra, by simp⟩

private def entry : ElabScope := { top := false, funs := [] }
private def view : RawExpr := .call "#sliceDesc" [.name "data", .num 0, .num 0]
private def request : Call := .callRet "constructor" [] none 256 true true false false

/-- At the descriptor witness, both tuple forms admit the constructor request
in a V2 certificate, for any targets, tail arguments, and callback knot. -/
theorem resumed_at_constructor {C : Contract} (k : DecodeKnot C)
    {s tuple rest} (form : SliceTuple s tuple view rest) :
    Resumed C k request entry s entry := by
  let opened : SliceView × List RawStmt := (⟨"data", .num 0, .num 0⟩, [])
  let m : CallMemo := {}
  obtain ⟨sites, trace⟩ := knotF_stmt_trace_exists_v2 C k
    (resumed tuple rest opened.1) entry ([], 1) m
  refine ⟨⟨tuple, view, rest, ([], 0), m, opened, ([], 1), m, [], ([], 1), m,
    ([], 1), m, form, rfl, rfl, caughtPrefix k _ request entry ([], 1) m trace⟩, ?_⟩
  change ¬ WellFoundedRelation.rel (1, entry.unframedCount C, 0)
    (0, entry.unframedCount C, 0)
  intro h
  rcases Prod.lex_def.mp h with h | ⟨h, _⟩
  · exact Nat.not_lt_zero _ h
  · cases h

/-- At the same reader with `top = false`, the constructor flag raises the
first scope component from zero to one. The V2 relation admits this witness
after successful opening and prelude, for either tuple form. -/
theorem not_resumeScoped {C : Contract} (k : DecodeKnot C) : ¬ ResumeScoped C k := by
  intro comparison
  have eq := comparison _ _ _ _ (resumed_at_constructor k (.decl [] view [.tuple []]))
  have impossible := congrArg Prod.fst eq
  cases impossible

/-- At the sites of one chosen ABI continuation certificate, the scope part
strictly decreases or equals the scope part at the original statement reader. -/
structure ResumeScopedV2 (C : Contract) (k : DecodeKnot C) (s t : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (sites : List DecodeSite) : Prop where
  trace : DecodeTraceV2 C k (fun K => knotF C K (.stmt t)) sc st memo sites
  scope : ∀ site ∈ sites,
    WellFoundedRelation.rel (scopePart C site.entry site.scope) (scopePart C (.stmt s) sc) ∨
      scopePart C site.entry site.scope = scopePart C (.stmt s) sc

section Potential
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- After the original opening and prelude runs succeed, use one chosen
certificate for both comparisons. The potential is needed at equal scope
parts, using the reader recorded at each site. -/
def ResumeDecreaseV2 (C : Contract) (p : Call → ElabScope → α)
    (tuple : RawExpr → RawStmt) (view : RawExpr) (rest : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  let k := knotWith (ElabV3.weightedRank C p) C
  let s := tuple (.call "#sliceDecode" (view :: rest))
  ∀ opened mid mm, sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) →
    ∀ P next nm, (callBodyRec C k).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm) →
      ∃ sites, ResumeScopedV2 C k s (resumed tuple rest opened.1) sc next nm sites ∧
        ∀ site ∈ sites, scopePart C site.entry site.scope = scopePart C (.stmt s) sc →
          Lower p site.entry site.scope s sc

/-- The selected scope and potential comparisons give exactly the existing
resume input. This applies to arbitrary declaration and assignment targets
and uses the actual ABI continuation for each run. -/
theorem resumeDecrease_iff_v2 {C : Contract} {p : Call → ElabScope → α}
    {tuple : RawExpr → RawStmt} {view : RawExpr} {rest : List RawExpr}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo} :
    ResumeDecrease C p tuple view rest sc st memo ↔
      ResumeDecreaseV2 C p tuple view rest sc st memo := by
  constructor
  · intro h opened mid mm opening P next nm prelude
    obtain ⟨sites, trace, lower⟩ := h opened mid mm opening P next nm prelude
    refine ⟨sites, ⟨trace, fun site mem => ?_⟩, ?_⟩
    · have low := lower site mem
      change Prod.Lex _ _ (scopePart C site.entry site.scope, _)
        (scopePart C (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc, _) at low
      exact (Prod.lex_def.mp low).imp id And.left
    · intro ⟨i, reader, state, memo'⟩ mem same
      exact (StatementRequestSites.under_iff (st := state) (memo := memo') same).mp
        (lower _ mem)
  · intro h opened mid mm opening P next nm prelude
    obtain ⟨sites, scopedTrace, potential⟩ := h opened mid mm opening P next nm prelude
    refine ⟨sites, scopedTrace.trace, fun ⟨i, reader, state, memo'⟩ mem => ?_⟩
    rcases scopedTrace.scope _ mem with drop | same
    · exact .left _ _ drop
    · exact (StatementRequestSites.under_iff (st := state) (memo := memo') same).mpr
        (potential _ mem same)

end Potential

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.resumed_at_constructor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resumed_at_constructor

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.not_resumeScoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_resumeScoped

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.resumeDecrease_iff_v2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resumeDecrease_iff_v2


/-! ## Producer-selected scope comparison -/
section SelectedScope
open Semantics ElabV2 ElabAgree StmtTraceExistence StmtDecreases
open StatementRequestSites (SliceTuple scopePart)
open StatementSliceTuplesGeneralOrder (resumed)
open StatementTupleEntry (Targets BeforeAbi AfterAbi abiSelector abiPayload noSelfRead)
open scoped StatementTupleEntry ElabAgree.StmtDecreases

variable {C : Contract} {k : DecodeKnot C}

private def scopeCost (C : Contract) (sc : ElabScope) (i : Call) (reader : ElabScope) : Nat :=
  if scopePart C i reader = sc.callRank C then 0 else 1

omit [FreshNames] in
private theorem stmt_scope_cost (sc : ElabScope) (s : RawStmt) :
    scopeCost C sc (.stmt s) sc < 1 := by
  simp [scopeCost, scopePart, ElabV3.weightedRank]

private theorem tupleCall_scope (ts : List (Option RawExpr)) (f : String) (args : List RawExpr)
    (direct : Bool) (sc st memo) :
    Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct) sc st memo := by
  have dispatch (h ty : String) (actual : List RawExpr) :
      StatementTupleDispatch.DispatchBounds C (scopeCost C sc) 1 sc ts h ty actual :=
    ⟨fun _ _ _ s _ => stmt_scope_cost sc s, fun _ _ _ => stmt_scope_cost sc _⟩
  classical
  by_cases value : ∃ h rest ty, f = callValueName ∧ args = h :: rest ∧ fnTyOfExpr C st.1 h = some ty
  · obtain ⟨h, rest, ty, rfl, rfl, typed⟩ := value
    exact StatementTupleDispatch.callValue sc ts h rest ty direct st memo typed
      (stmt_scope_cost sc _) (dispatch _ _ _)
  have miss : StatementTupleDispatch.Miss C st.1 f args := fun h rest name shape =>
    Option.eq_none_iff_forall_ne_some.mpr fun ty typed => value ⟨h, rest, ty, name, shape, typed⟩
  by_cases named : sc.funs.all (·.1 != f) = true ∧ ∃ ty, fnTyOf? C st.1 f = some ty
  · obtain ⟨undeclared, ty, typed⟩ := named
    exact StatementTupleDispatch.named sc ts f args ty direct st memo miss undeclared typed (dispatch _ _ _)
  have fall : StatementTupleTail.FallThrough C sc st.1 f args :=
    ⟨fun name h rest shape => miss h rest (eq_of_beq name) shape, fun undeclared =>
      Option.eq_none_iff_forall_ne_some.mpr fun ty typed => named ⟨undeclared, ty, typed⟩⟩
  refine StatementTupleTail.callOrdinary ts f args direct sc st memo fall fun _ => ⟨?_, ?_, ?_⟩
  · intro st' memo'
    apply StatementTupleTail.preparation_of_requests (R := fun _ _ => True) f args sc st' memo'
    · intro e r state m out next nm run
      trivial
    · intro e mem i req
      clear mem
      induction req with
      | operand _ _ ih => exact ih
      | generated => exact stmt_scope_cost sc _
      | _ => simp [scopeCost, scopePart, ElabV3.weightedRank, show WellFoundedRelation.rel (0 : Nat) 1 from Nat.zero_lt_one]
    · intro _ _ T y x
      exact stmt_scope_cost sc _
  · intros
    simp [scopeCost, scopePart, ElabV3.weightedRank, show WellFoundedRelation.rel (0 : Nat) 1 from Nat.zero_lt_one]
  · intros
    exact stmt_scope_cost sc _

private theorem tupleFallback_scope (ts : List (Option RawExpr)) (rhs : RawExpr)
    (direct : Bool) (sc st memo) (fallback : StatementTupleFallback.IsFallback rhs) :
    Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  change Below C k _ (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts rhs direct) sc st memo
  unfold elabTupleWith
  tuple_checks
  cases rhs <;> first | exact fallback.elim | exact .const _ _ _ _

private theorem tupleTail_scope (ts : List (Option RawExpr)) (rhs : RawExpr)
    (direct : Bool) (sc st memo) :
    Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  cases rhs with
  | call f args => exact tupleCall_scope ts f args direct sc st memo
  | ternary c a b =>
    exact StatementTupleTail.ternary ts c a b direct sc st memo (stmt_scope_cost sc _)
  | tuple es =>
    exact tuple_literal ts es direct sc st memo fun s _ _ _ => stmt_scope_cost sc s
  | _ => exact tupleFallback_scope ts _ direct sc st memo trivial

private theorem tupleFinal_scope (targets : Targets) (rhs : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => (callBodyRec C K).elabStmt1 (targets.stmt rhs)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases targets with
  | assign ls =>
    exact tupleTail_scope ls rhs false sc st memo
  | decl vs =>
    change Below C k _ (fun K => elabStmt1With C (callBodyRec C K) (.tupleDecl vs rhs)) sc st memo
    unfold elabStmt1With
    dsimp only
    refine .bind (.const (noSelfRead vs rhs) _ _ _) fun ⟨⟩ checked cm check => ?_
    refine .bind (stmts_below _ sc checked cm fun t _ _ _ => stmt_scope_cost sc t) fun _ next nm _ => ?_
    exact .bind (tupleTail_scope (Targets.decl vs).places rhs true sc next nm) fun _ _ _ _ => .const _ _ _ _

private theorem tupleAbi_scope (targets : Targets) (rhs : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    ∀ (ts : Targets) r d tys, BeforeAbi C sc st.1 (targets.stmt rhs) ts r →
      abiSelector (ts.stmt r) = some (d, tys) → sc.funs.all (·.1 != "abi.decode") = true →
      ∀ x mid mm, freshCapture "mv" sc st memo = .ok ((x, mid), mm) →
      ∀ rest reached rm, ts.abiRest C d tys (toString x) sc mid mm = .ok ((rest, reached), rm) →
      Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
        (fun K => (callBodyRec C K).elabStmtsP (abiPayload d (toString x) rest)) sc reached rm := by
  intro ts r d tys _ _ _ x mid mm _ rest reached rm _
  exact stmts_below _ sc reached rm fun t _ _ _ => stmt_scope_cost sc t

private theorem tupleDecl_scope (vs : List (Option (RawTy × String))) (rhs : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : ∀ view rest, rhs ≠ .call "#sliceDecode" (view :: rest)) :
    Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => knotF C K (.stmt (.tupleDecl vs rhs))) sc st memo := by
  have abi := tupleAbi_scope (C := C) (k := k) (.decl vs) rhs sc st memo
  have final (ts : Targets) (r : RawExpr) (_ : True)
      (_ : AfterAbi C sc st.1 (.tupleDecl vs rhs) (ts.stmt r)) :=
    tupleFinal_scope (C := C) (k := k) ts r sc st memo
  tuple_entry (Targets.decl vs) by ordinary abi final

private theorem tupleAssign_scope (ls : List (Option RawExpr)) (rhs : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : ∀ view rest, rhs ≠ .call "#sliceDecode" (view :: rest)) :
    Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => knotF C K (.stmt (.tupleAssign ls rhs))) sc st memo := by
  have abi := tupleAbi_scope (C := C) (k := k) (.assign ls) rhs sc st memo
  have final (ts : Targets) (r : RawExpr) (_ : True)
      (_ : AfterAbi C sc st.1 (.tupleAssign ls rhs) (ts.stmt r)) :=
    tupleFinal_scope (C := C) (k := k) ts r sc st memo
  tuple_entry (Targets.assign ls) by ordinary abi final

/-- The selected production trace for either resumed tuple form has the same
scope part at every recorded request, so strict potential comparison remains
at every selected site. Instantiate `st` and `memo` with the successful prelude
output. The construction takes an arbitrary callback knot. -/
theorem resumed_scope {s tuple view rest} (form : SliceTuple s tuple view rest) (opened : SliceView)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, ResumeScopedV2 C k s (resumed tuple rest opened) sc st memo sites ∧
      ∀ site ∈ sites, scopePart C site.entry site.scope = scopePart C (.stmt s) sc := by
  have low : Below C k (StatementTupleTail.Low (scopeCost C sc) 1)
      (fun K => knotF C K (.stmt (resumed tuple rest opened))) sc st memo := by
    cases form with
    | decl vs =>
      exact tupleDecl_scope vs _ sc st memo (by intro view rest h; simp at h)
    | assign ls =>
      exact tupleAssign_scope ls _ sc st memo (by intro view rest h; simp at h)
  obtain ⟨sites, trace, covered⟩ := low
  suffices same : ∀ site ∈ sites, scopePart C site.entry site.scope = scopePart C (.stmt s) sc from
    ⟨sites, ⟨trace, fun site mem => .inr (same site mem)⟩, same⟩
  intro site mem
  have bound := covered site mem
  change (if scopePart C site.entry site.scope = sc.callRank C then 0 else 1) < 1 at bound
  split at bound
  · assumption
  · omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.resumed_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resumed_scope

end SelectedScope

end Solidity.ElabKnotLaws.RankClosed.TupleResumeScope
