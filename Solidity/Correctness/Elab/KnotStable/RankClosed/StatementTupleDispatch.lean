import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple

/-! Decrease certificates for the two internal function-value routes of
`elabTupleWith`. The rank comparisons refer to the declarations and dispatch
tree that production hands to the knot, in the reader it actually uses.
`et3r-rank-closed-stmt` supplies these comparisons at the reserved rank. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleDispatch
open Semantics ElabV2 ElabAgree StmtDecreases

variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  {p : Call → ElabScope → α} {parent : α} {k : DecodeKnot C}

/-- The internal signature and arity checks of tuple dispatch. -/
structure Signature (C : Contract) (ty : String) (ts : List (Option RawExpr))
    (args : List RawExpr) (ps rs : List String) : Prop where
  parts : fnParts? ty = some (ps, rs, false)
  arguments : ps.length = args.length
  returns : rs.length = ts.length
  paramsModelled : (ps.find? fun c =>
    (fnRefElem? C c).isNone && (fnRefStruct? C c).isNone && (fnCompTy? C c).isNone) = none
  returnsModelled : (rs.find? fun c => (fnCompTy? C c).isNone && !fnMemRet C c) = none

/-- The single statement emitted after the captures. Each successful
candidate contributes one direct tuple assignment under its tag test.
The ordinary statement arm handles the resulting branches. -/
abbrev tree (ts : List (Option RawExpr)) (tag : RawExpr) (actuals : List RawExpr)
    (cands : List (String × Nat)) (failure : RawStmt) : RawStmt :=
  cands.foldr (fun (g, t) rest =>
    .ite (.binop .eqB tag (.num t)) [.tupleAssign ts (.call g actuals)] [rest]) failure

/-- The failure leaf selected at the dispatch reader. With no candidates it
is itself the statement request. -/
abbrev failure (sc : ElabScope) : RawStmt :=
  if sc.selfFrame || sc.retainFailureData then
    CallArm.panicRevert else .revert

/-- Comparisons for the reached dispatch block. Successful scan and capture
outputs retain the declaration and reachability guards, candidate ordering,
and the actual capture schedule. -/
structure DispatchBounds (C : Contract) (p : Call → ElabScope → α) (parent : α)
    (sc : ElabScope) (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr) :
    Prop where
  captures : ∀ {ps rs cands pre tag actuals}, Signature C ty ts args ps rs →
    ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
    ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) →
    ∀ s ∈ pre, WellFoundedRelation.rel (p (.stmt s) sc) parent
  fold : ∀ {ps rs cands pre tag actuals}, Signature C ty ts args ps rs →
    ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
    ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) →
    WellFoundedRelation.rel (p (.stmt (tree ts tag actuals cands (failure sc))) sc) parent

attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnMemRet
  fnInternal FunDecl.sigTy? fnReachable fnTaken dispatchCaptures fnTyOfExpr fnTyOf?

private theorem dispatch_below (sc : ElabScope) (ts : List (Option RawExpr))
    (h ty : String) (args : List RawExpr) (st memo)
    (bounds : DispatchBounds C p parent sc ts h ty args) :
    Below C k (fun site => WellFoundedRelation.rel (p site.entry site.scope) parent)
      (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts h ty args) sc st memo := by
  unfold fnTupleDispatchWith
  cases parts : fnParts? ty with
  | none => exact .const _ _ _ _
  | some sig =>
    rcases sig with ⟨ps, rs, external⟩
    cases external
    case true => exact .const _ _ _ _
    case false =>
      dsimp only
      refine .ite (fun arguments => .known rfl ?_) fun _ => .refused _ _ _ _ _
      refine .ite (fun returns => .known rfl ?_) fun _ => .refused _ _ _ _ _
      cases paramsModelled : ps.find? (fun c =>
          (fnRefElem? C c).isNone && (fnRefStruct? C c).isNone && (fnCompTy? C c).isNone) with
      | some c => exact .refused _ _ _ _ _
      | none =>
        simp only [pure_bind]
        cases returnsModelled : rs.find? (fun c =>
            (fnCompTy? C c).isNone && !fnMemRet C c) with
        | some c => exact .refused _ _ _ _ _
        | none =>
          dsimp only
          refine .known (v := sc) rfl ?_
          refine Below.bind (.const _ _ _ _) fun cands scanSt scanMemo scanned => ?_
          have scanOut : ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands := by
            refine ⟨st, memo, scanSt, scanMemo, ?_⟩
            unfold internalDispatchCandidates
            simp only [pure_bind]
            change Except.bind _ _ = _
            rw [scanned]
            rfl
          refine Below.bind (.const (dispatchCaptures C (.name h) ty ps args) _ _ _)
            fun (pre, tag, actuals) _ _ captured => ?_
          have signature : Signature C ty ts args ps rs :=
            ⟨parts, eq_of_beq arguments, eq_of_beq returns, paramsModelled, returnsModelled⟩
          refine .known (v := sc) rfl ?_
          refine .known (v := sc) rfl ?_
          refine stmts_below (pre ++ [tree ts tag actuals cands (failure sc)]) sc _ _
            fun s member _ _ => ?_
          have captureOut : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) :=
            ⟨_, _, _, _, captured⟩
          rcases List.mem_append.mp member with capturedStmt | root
          · exact bounds.captures signature scanOut captureOut s capturedStmt
          · cases List.mem_singleton.mp root
            exact bounds.fold signature scanOut captureOut

private theorem keeps_synth (C : Contract) (e : RawExpr) : Keeps (synthM C e) := by
  refine keeps_bind ?_ fun _ => keeps_bind ?_ fun _ => keeps_pure _
  · intro _ _ _ _ _ _ run
    cases run
    rfl
  · intro _ _ _ _ _ _ run
    exact (lift_ok run).2

/-- Target checks may refuse and otherwise preserve the incoming state read
by the two type lookups. -/
local macro "call_checks" : tactic => `(tactic|
  (refine .bind (.const _ _ _ _) fun counts _ _ run => ?_
   have same := keeps_loop _ (fun _ _ => by
     repeat' first
       | exact keeps_pure _
       | exact keeps_throw _
       | exact keeps_synth _ _
       | (refine keeps_loop _ (fun _ _ => ?_) _ _)
       | (refine keeps_bind ?_ fun _ => ?_)
       | (dsimp only)
       | split) _ _ _ _ _ _ _ _ run
   cases same
   obtain ⟨_, _⟩ := counts
   refine .ite (fun _ => .refused _ _ _ _ _) fun _ => .known rfl ?_
   refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
   dsimp only))

/-- A reached `callValueName` call first requests the fresh callee
declaration. Dispatch starts only after that request returns successfully. -/
theorem callValue (sc : ElabScope) (ts : List (Option RawExpr)) (h : RawExpr) (rest : List RawExpr)
    (ty : String) (direct : Bool) (st : ECtx × Nat) (memo : CallMemo)
    (typed : fnTyOfExpr C st.1 h = some ty)
    (callee : WellFoundedRelation.rel
      (p (.stmt (.decl (.named ty) (CallArm.seName st.2) (some h))) sc) parent)
    (dispatch : DispatchBounds C p parent sc ts (CallArm.seName st.2) ty rest) :
    Below C k (fun site => WellFoundedRelation.rel (p site.entry site.scope) parent)
      (fun K => (callBodyRec C K).elabTuple ts (.call callValueName (h :: rest)) direct) sc st memo := by
  change Below C k _ (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K)
    ts (.call callValueName (h :: rest)) direct) sc st memo
  unfold elabTupleWith
  call_checks
  simp only [beq_self_eq_true, if_true]
  refine .known rfl ?_
  simp only [typed]
  refine .known rfl ?_
  refine .bind (stmts_below _ sc _ _ fun s member _ _ => ?_) fun _ _ _ _ => ?_
  · cases List.mem_singleton.mp member
    exact callee
  · exact .bind (dispatch_below _ _ _ _ _ _ _ dispatch) fun _ _ _ _ => .const _ _ _ _

/-- The earlier expression-callee route misses when its name, head argument,
or callee type fails to match. The reserved name can still reach the named
function-value route after such a miss. -/
abbrev Miss (C : Contract) (Γ : ECtx) (f : String) (args : List RawExpr) : Prop :=
  ∀ h rest, f = callValueName → args = h :: rest → fnTyOfExpr C Γ h = none

/-- A reached named function value requests the dispatch block after the
earlier route misses and the declaration and type guards succeed. -/
theorem named (sc : ElabScope) (ts : List (Option RawExpr)) (f : String) (args : List RawExpr)
    (ty : String) (direct : Bool) (st : ECtx × Nat) (memo : CallMemo)
    (miss : Miss C st.1 f args) (undeclared : sc.funs.all (·.1 != f) = true)
    (typed : fnTyOf? C st.1 f = some ty)
    (dispatch : DispatchBounds C p parent sc ts f ty args) :
    Below C k (fun site => WellFoundedRelation.rel (p site.entry site.scope) parent)
      (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct) sc st memo := by
  change Below C k _ (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K)
    ts (.call f args) direct) sc st memo
  unfold elabTupleWith
  call_checks
  by_cases reserved : f = callValueName
  case' pos =>
    subst f
    simp only [beq_self_eq_true, if_true]
    cases args <;> first
      | (rename_i h rest; refine .known rfl ?_; simp only [miss h rest rfl rfl])
      | skip
  case' neg => simp only [beq_iff_eq, if_neg reserved]
  all_goals
    simp only [pure_bind]
    refine .known (v := sc) rfl ?_
    simp only [undeclared, ↓reduceIte]
    refine .known rfl ?_
    simp only [typed, bind_pure]
    exact dispatch_below _ _ _ _ _ _ _ dispatch

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDispatch.callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleDispatch.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named

end Solidity.ElabKnotLaws.RankClosed.StatementTupleDispatch
