import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-! Exact return-containing for-loop finishing equations supporting
`Solidity.Goals.lowerLoopsCorrect`. The body contract is the only execution premise.
Allocation is the landed ordered selection, first for updates and then conditions. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate

/-- The bare guard keeps the last test as its base, without a trailing `true`. -/
def updateGuard (names : List String) : RawExpr :=
  match (names.map fun x => RawExpr.unop .not (.name x)).reverse with
  | g :: rest => RawExpr.andAll rest.reverse g
  | [] => .bool true

/-- Explicit emitted syntax after both ordered guard traversals. Continue is reset
from the body's flags; declarations and invariant heads use the final flags. -/
def output (spec : RawLoopSpec) (c : RawExpr) (init upd body : List RawStmt)
    (exits : List Abrupt) (outer bodyFlags final : LoopFlags) (xs ys : List String) :
    RawStmt × List Abrupt :=
  let before := init ++ final.brk.toList.map (fun x => RawStmt.declBool x false)
  let heads := (if exits.contains .brk then final.brk.toList else []) ++ final.ret.toList
  let iter := bodyFlags.cnt.toList.map (fun x => RawStmt.declBool x false) ++ body ++
    [.ite (updateGuard xs) upd []]
  let w := RawStmt.loop (exitSpec spec heads (exits.contains .brk))
    (RawExpr.andAll (ys.map fun x => RawExpr.unop .not (.name x)) c) iter
  if !outer.inLoop then
    (.block (before ++ [.declBool (final.ret.getD "") false, w,
      .ite (.name (final.ret.getD "")) [.ret none] []]), [])
  else
    (if before.isEmpty then w else .block (before ++ [w]), [.ret])

/-- Every return-containing abrupt list, including mixed break/continue and
repeated kinds, finishes with the exact two ordered guard runs. Missing flags
are allocated and aliases reused; outer flags, locals and memo are explicit. -/
theorem finish [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (nonempty : upd.isEmpty = false)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (ab : List Abrupt) (hasReturn : Abrupt.ret ∈ ab)
    (fl : LoopFlags) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), fl), st), memo')) :
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      let exits := ab.filter (· != .cnt)
      let (xs, next, n) := orderedNames exits fl st.2
      let (ys, final, m) := orderedNames exits next n
      .ok (((output spec c init upd body exits outer fl final xs ys,
        { outer with ret := if !outer.inLoop then outer.ret else final.ret }),
        (st.1, m)), memo') := by
  let exits := ab.filter (· != .cnt)
  have returns : exits.contains .ret = true := by
    simp only [exits, List.contains_iff_mem, List.mem_filter]
    exact ⟨hasReturn, rfl⟩
  have retMem : Abrupt.ret ∈ exits := List.contains_iff_mem.mp returns
  have exitsNonempty : exits.isEmpty = false := by
    cases h : exits with
    | nil => simp only [h, List.contains_nil, Bool.false_eq_true] at returns
    | cons k ks => rfl
  rcases first : orderedNames exits fl st.2 with ⟨xs, next, n⟩
  rcases second : orderedNames exits next n with ⟨ys, final, m⟩
  have bare := notAny_ordered_bare exits fl sc st.1 st.2 memo'
  have guard := notAny_ordered_condition exits next c sc st.1 n memo'
  simp only [first] at bare
  simp only [second] at guard
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  simp only [show ab.filter (· != .cnt) = exits from rfl, first, second]
  cases hc : fl.cnt <;>
    simp only [Bool.false_eq_true, ↓reduceIte, nonempty, exitsNonempty, List.contains_eq_mem,
      decide_eq_true_eq, retMem, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.append_assoc, List.cons_append, List.nil_append, Bool.not_not,
      Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff, reduceCtorEq, and_false,
      false_and, List.map_append, bind_pure_comp, map_pure, pure_bind, List.cons_ne_self,
      StateT.run_bind, StateT.run_get, hc, ReaderT.run_bind] <;>
    simp only [bare, bind, Except.bind] <;>
    simp only [guard] <;>
    by_cases breaks : Abrupt.brk ∈ exits <;>
    cases hb : final.brk <;> cases ho : outer.inLoop <;>
    simp only [breaks, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, Option.toList_none, List.map_nil,
      List.nil_append, decide_true, Bool.or_true, output, ho, Bool.not_false, hb,
      List.append_nil, exitSpec, List.contains_eq_mem, hc, updateGuard, Bool.true_eq_false,
      retMem, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      Option.toList_some, List.map_cons, List.cons_append, List.append_assoc,
      List.append_eq_nil_iff, List.cons_ne_self, and_false, decide_false, Bool.or_false] <;>
    first | rfl | (cases hi : init.isEmpty <;>
      simp only [List.contains_eq_mem, Bool.not_true, Bool.and_false, Bool.not_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, hb,
      Option.toList_none, List.map_nil, List.append_nil, hi, Bool.and_self] <;> rfl)

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate
