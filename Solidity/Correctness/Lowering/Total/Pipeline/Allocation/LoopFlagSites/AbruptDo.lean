import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-! Exact abrupt do-loop finishing equations supporting `Solidity.Goals.lowerLoopsCorrect`.
The contract is the body's run, not the desired loop exit. Allocation and ordered
flag reads use the landed transition laws; the quiet do-loop theorem is unchanged. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo

/-- The emitted do-loop syntax, after the ordered exit-flag reads. The continue
reset uses the post-body flags, before any guard allocations. -/
def output (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (exits : List Abrupt) (outer beforeGuard final : LoopFlags) (first : String)
    (names : List String) : RawStmt × List Abrupt :=
  let returns := exits.contains .ret && !outer.inLoop
  let heads := [first] ++ (if exits.contains .brk then final.brk.toList else []) ++
    (if exits.contains .ret then final.ret.toList else [])
  let pre := [RawStmt.declBool first true] ++
    final.brk.toList.map (fun x => RawStmt.declBool x false) ++
    (if returns then [RawStmt.declBool (final.ret.getD "") false] else [])
  let iter := [RawStmt.setBool first false] ++
    beforeGuard.cnt.toList.map (fun x => RawStmt.declBool x false) ++ body
  let cond := RawExpr.andAll (names.map fun x => .unop .not (.name x))
    (.binop .or (.name first) c)
  let w := RawStmt.loop (exitSpec spec heads (exits.contains .brk)) cond iter
  (.block (pre ++ [w] ++
    (if returns then [RawStmt.ite (.name (final.ret.getD "")) [.ret none] []] else [])),
    if returns then [] else if exits.contains .ret then [.ret] else [])

/-- Every abrupt combination, in its actual order (including duplicates), at
outermost and nested do-loops. Missing exit flags are allocated after `first`;
held flags retain their spellings. All body effects on locals and memo survive. -/
theorem run [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (ab : List Abrupt) (fl : LoopFlags)
    (locals' : ECtx) (n : Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), fl), (locals', n)), memo')) :
    ((((LowerKernel.loopFinish spec c [] [] true bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      let exits := ab.filter (· != .cnt)
      let (names, final, m) := orderedNames exits fl (n + 1)
      .ok (((output spec c body exits outer fl final (FreshNames.name "first" n) names,
        { outer with ret := if !outer.inLoop then outer.ret else final.ret }),
        (locals', m)), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  dsimp only
  generalize he : ab.filter (· != .cnt) = exits
  cases exits with
  | nil =>
    rcases fl with ⟨b, k, r, i⟩
    cases b <;> cases k <;> rfl
  | cons e es =>
    rcases allocation : orderedNames (e :: es) fl (n + 1) with ⟨names, final, m⟩
    have guard := notAny_ordered_condition (e :: es) fl
      (.binop .or (.name (FreshNames.name "first" n)) c) sc locals' (n + 1) memo'
    simp only [allocation] at guard ⊢
    simp only [ite_true]
    rw [run_bind_ok _ _ fl fl sc _ (locals', n + 1) memo' memo' (Var.fresh "first" n) rfl]
    simp only [pure_bind]
    rw [run_bind_ok _ _ fl fl sc _ _ memo' memo' fl rfl]
    rcases fl with ⟨b, k, r, i⟩
    cases k <;> simp only [pure_bind, List.isEmpty_nil, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte]
    all_goals
      simp only [StateT.run, ReaderT.run, bind, StateT.bind, ReaderT.bind] at guard ⊢
      simp only [toString, guard]
      dsimp only [Except.bind]
      have getFinal : (get : LowerM LoopFlags) final sc (locals', m) memo' =
          .ok (((final, final), (locals', m)), memo') := rfl
      rw [getFinal]
      dsimp only [Except.bind]
      cases hb : (e :: es).contains Abrupt.brk <;>
        cases hr : (e :: es).contains Abrupt.ret <;>
        cases bo : final.brk <;> cases oi : outer.inLoop <;>
        simp only [hb, hr, bo, oi, output, exitSpec, Bool.false_and, Bool.true_and,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The actual doWhile producer uses precisely this finishing kernel, with
empty initializer and update lists, including effectful conditions. -/
theorem lowerLoop_do [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (body : List RawStmt) (c : RawExpr) :
    lowerLoop rs (.doWhile spec body c) =
      LowerKernel.loopFinish spec c [] [] true (lowerList rs body) := by
  rw [LowerKernel.fixed.2.2]
  rfl

/-- The exact producer run consumes only the existing recursive body's contract.
There is no exit-equation or held-flag assumption. -/
theorem lowerLoop_run [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (input : List RawStmt) (c : RawExpr) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (ab : List Abrupt) (fl : LoopFlags)
    (locals' : ECtx) (n : Nat) (memo' : CallMemo)
    (runs : ((((lowerList rs input).run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), fl), (locals', n)), memo')) :
    ((((lowerLoop rs (.doWhile spec input c)).run outer).run sc).run
      (locals, counter)).run memo =
      let exits := ab.filter (· != .cnt)
      let (names, final, m) := orderedNames exits fl (n + 1)
      .ok (((output spec c body exits outer fl final (FreshNames.name "first" n) names,
        { outer with ret := if !outer.inLoop then outer.ret else final.ret }),
        (locals', m)), memo') := by
  rw [lowerLoop_do]
  exact run spec c _ outer sc locals counter memo body ab fl locals' n memo' runs

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo
