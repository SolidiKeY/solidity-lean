import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-! `(l, m) = f(a);` and `(l, m) = c ? v : w;`: a declared callee's results are bound and
written to the targets; a function value is dispatched by a chain of tests on its tag. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open ElabKnotLaws.CallArm (scan_step out_forIn_prefix shape_captures Capture)

/-- The tests of a tuple dispatch, one per candidate. -/
def tupleChain (tag : RawExpr) (ts : List (Option RawExpr)) (as : List RawExpr) (fail : RawStmt)
    (cands : List (String × Nat)) : RawStmt :=
  cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t)) [.tupleAssign ts (.call g as)] [rest]) fail

/-- What the dispatch of the function value `h` at `rest` writes, its captures bounded at
every type and name. -/
structure TupleDispatch (C : Contract) (sc : ElabScope) (ts : List (Option RawExpr)) (h : String)
    (rest : List RawExpr) (P : RawStmt → Prop) : Prop where
  capture : ∀ T y e s, (e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e)] → P s
  tree : ∀ z fail (ys : List String) cands, ys.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
        P (tupleChain (.name z) ts (ys.map .name) fail cands)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The tuple arm, at a record that prepares a call's arguments as the statement's does. -/
theorem tuple_shape (C : Contract) : ∃ rb : DecodeKnot C → ElabRec C,
    (∀ K ts rhs direct, (callBodyRec C K).elabTuple ts rhs direct = elabTupleWith C (rb K) (ElabRefine.prodOf K) ts rhs direct) ∧
      ∀ K, (rb K).hoistCallArgs = (callBodyRec C K).hoistCallArgs :=
  ⟨_, fun _ _ _ _ => rfl, fun _ => rfl⟩

section Dispatch
attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnInternal
  FunDecl.sigTy? fnReachable fnTaken fnMemRet dispatchCaptures

/-- A tuple dispatch requests its captures and its test chain. -/
theorem tuple_dispatch (ts : List (Option RawExpr)) (h ty : String) (rest : List RawExpr) (sc st memo)
    (own : TupleDispatch C sc ts h rest fun s => ∀ st memo, B ⟨.stmt s, sc, st, memo⟩) :
    Below C k B (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts h ty rest) sc st memo := by
  unfold fnTupleDispatchWith
  split
  case h_2 => exact .const _ _ _ _
  rename_i ps rs _
  refine .ite (fun arity => .known rfl ?_) fun _ => .refused _ _ _ _ _
  refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
  dsimp only
  split
  · exact .refused _ _ _ _ _
  refine .known rfl ?_
  split
  · exact .refused _ _ _ _ _
  refine .known rfl (.bind (.const _ _ _ _) fun sc' _ _ here => ?_)
  cases here
  refine .bind (.const _ _ _ _) fun cands _ _ scan => ?_
  have found : cands.length ≤ C.funs.length ∧ ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true := by
    have := out_forIn_prefix (sc := sc) (seen := [])
      (fun (seen : List ((Name × FunDecl) × Nat)) cs => cs.length ≤ seen.length ∧
        ∀ c ∈ cs, sc.funs.any (·.1 == c.1) = true) ?_
      ⟨Nat.le_refl _, by simp⟩ ⟨_, _, _, _, scan⟩
    · simpa using this
    · rintro seen ⟨⟨g, d⟩, i⟩ cs r - hi hstep
      exact scan_step hi hstep
  clear scan
  refine .bind (.const _ _ _ _) fun cap _ _ run => ?_
  have shape := dispatchCaptures_shape C sc (.name h) ty ps rest cap ⟨_, _, _, _, run⟩
  obtain ⟨names, len, _⟩ := shape.bounds
  obtain ⟨captures, _⟩ := shape_captures shape (fun e => e ∈ rest ∨ ∃ z, e = .name z) (.inr ⟨_, rfl⟩)
    (fun _ => .inl) fun z => .inr ⟨z, rfl⟩
  have named : ∃ z, cap.2.1 = .name z := by
    obtain ⟨_, _, _, tag, _⟩ := shape
    unfold DispatchTag at tag
    split at tag
    · obtain ⟨z, _, eq⟩ := tag
      exact ⟨z, eq⟩
    · exact ⟨h, tag.2⟩
  obtain ⟨z, tag⟩ := named
  obtain ⟨ys, actuals⟩ := names_of names
  rw [tag, actuals]
  have count : ys.length = rest.length := by
    have arity : ps.length = rest.length := by simpa using arity
    rw [actuals] at len
    simpa [arity] using len
  clear run shape names len
  refine .bind (.const _ _ _ _) fun self _ _ _ => .bind (.const _ _ _ _) fun keep _ _ _ => ?_
  refine stmts_below _ sc _ _ fun s m st memo => ?_
  rcases List.mem_append.mp m with m | m
  · obtain ⟨e, T, y, from_, form⟩ := captures s m
    exact own.capture T y e s from_ (by rcases form with h | h | h <;> simp [h]) st memo
  · cases List.mem_singleton.mp m
    refine own.tree z _ ys cands count found.1 found.2 ?_ st memo
    split <;> simp
end Dispatch

/-- What `(l, m) = f(args);` requests after its arguments: the results and their writes,
or the capture, at every type and name, and the dispatch of a function value. -/
structure TupleCallBelow (C : Contract) (sc : ElabScope) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (V : List RawExpr → Prop) (P : Call → Prop) : Prop where
  result : ∀ as, V as → P (.callRet f as none 256 true false false false)
  write : ∀ t x, some t ∈ ts → P (.stmt (.assign t (.name x)))
  callee : ∀ h rest, f = callValueName → args = h :: rest → ∀ ty y,
    P (.stmt (.decl (.named ty) y (some h))) ∧ TupleDispatch C sc ts y rest fun s => P (.stmt s)
  local_ : sc.funs.all (·.1 != f) = true → TupleDispatch C sc ts f args fun s => P (.stmt s)

/-- Every write is to a target, of a result. -/
theorem writes_of {ts : List (Option RawExpr)} {rs : List (Var × LocalTy)} {b : Prop} [Decidable b] {s : RawStmt}
    (m : s ∈ (if b then (ts.zip rs).reverse else ts.zip rs).filterMap fun x =>
      x.1.map fun t => .assign t (.name (toString x.2.1))) : ∃ t x, some t ∈ ts ∧ s = .assign t (.name x) := by
  obtain ⟨⟨t, r⟩, m, eq⟩ := List.mem_filterMap.mp m
  obtain ⟨t, there, same⟩ := Option.map_eq_some_iff.mp eq
  cases there
  refine ⟨t, _, (List.of_mem_zip (l₂ := rs) (b := r) ?_).1, same.symm⟩
  split at m
  · exact List.mem_reverse.mp m
  · exact m

/-- A declared callee: the arguments, the results and their writes. -/
local macro "call_rest " own:ident prepare:ident left:ident : tactic => `(tactic|
  (refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
   refine .bind ($prepare _ _) fun v _ _ run => ?_
   refine .bind (.call (.callRet _ v.2 none 256 true false false false) _ _ _
     (($own).result _ ($left _ _ _ _ _ _ run) _ _)) fun _ _ _ _ => ?_
   refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
   refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
   refine .bind (stmts_below _ _ _ _ fun s m st memo => ?_) fun _ _ _ _ => .const _ _ _ _
   obtain ⟨t, x, target, same⟩ := writes_of m
   rw [same]
   exact ($own).write t x target st memo))

/-- A name that is no function value: the arguments, the results and their writes. -/
local macro "call_tail " own:ident prepare:ident left:ident : tactic => `(tactic|
  (refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
   cases here
   refine .ite (fun free => ?_) fun _ => .known rfl ?_
   · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
     dsimp only
     split
     · exact .bind (tuple_dispatch _ _ _ _ _ _ _ (($own).local_ free)) fun _ _ _ _ => .const _ _ _ _
     · refine .known rfl ?_
       call_rest $own $prepare $left
   · call_rest $own $prepare $left))

/-- A tuple bound to a call. -/
theorem tuple_call (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) (direct : Bool) (sc st memo)
    (V : List RawExpr → Prop) (prepare : ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo)
    (left : Obs ((callBodyRec C k).hoistCallArgs f args) fun v => V v.2)
    (own : TupleCallBelow C sc ts f args V fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct) sc st memo := by
  obtain ⟨rb, shape, same⟩ := tuple_shape C
  refine .transfer (fun K => by rw [shape]) ?_
  unfold elabTupleWith
  tuple_checks
  simp only [same]
  refine .ite (fun reserved => ?_) fun _ => .known rfl ?_
  · cases args with
    | nil => refine .known rfl ?_; call_tail own prepare left
    | cons h rest =>
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      dsimp only
      split
      · rename_i ty _
        refine .bind (.const _ _ _ _) fun y _ _ _ => ?_
        have value := own.callee h rest (by simpa using reserved) rfl ty (toString y)
        refine .bind (stmts_below _ sc _ _ fun s m => List.mem_singleton.mp m ▸ value.1) fun _ _ _ _ => ?_
        exact .bind (tuple_dispatch ts _ ty rest _ _ _ value.2) fun _ _ _ _ => .const _ _ _ _
      · refine .known rfl ?_; call_tail own prepare left
  · call_tail own prepare left

/-- A tuple bound to a conditional value. -/
theorem tuple_ternary (ts : List (Option RawExpr)) (c a b : RawExpr) (direct : Bool) (sc st memo)
    (own : ∀ st memo, B ⟨.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]), sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabTuple ts (.ternary c a b) direct) sc st memo := by
  obtain ⟨rb, shape, _⟩ := tuple_shape C
  refine .transfer (fun K => by rw [shape]) ?_
  unfold elabTupleWith
  tuple_checks
  exact stmts_below _ sc _ _ fun s m => List.mem_singleton.mp m ▸ own

end Solidity.ElabAgree.StmtDecreases
