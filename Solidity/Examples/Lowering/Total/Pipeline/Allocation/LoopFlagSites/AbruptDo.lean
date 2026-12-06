import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo

/-! Actual raw `lowerLoops` controls for abrupt do-loops. These are compiler-run
identities, not source/EVM semantic equivalence claims. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- `do { break; } while (c)`: break is allocated before first; its guard is
outside the first-iteration disjunction, and no abrupt kind escapes. -/
theorem break_run (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((lowerLoops none [.doWhile {} [.brk] c]).run sc).run (locals, 7)).run memo =
      .ok (([.block [RawStmt.declBool "first8" true, RawStmt.declBool "brk7" false,
        .loop {} (.binop .and (.unop .not (.name "brk7")) (.binop .or (.name "first8") c))
          [RawStmt.setBool "first8" false, RawStmt.setBool "brk7" true]]],
        (locals, 9)), memo) := by
  have nil : lowerList none [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  rw [lowerList.eq_def none [.brk]]
  dsimp only
  rw [lowerStmt.eq_def none .brk]
  simp only [nil]
  rfl

/-- `do { continue; } while (c)`: continue is reset inside every iteration,
following the first reset, and does not guard the condition. -/
theorem continue_run (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((lowerLoops none [.doWhile {} [.cont] c]).run sc).run (locals, 7)).run memo =
      .ok (([.block [RawStmt.declBool "first8" true,
        .loop {} (.binop .or (.name "first8") c)
          [RawStmt.setBool "first8" false, RawStmt.declBool "cnt7" false,
            RawStmt.setBool "cnt7" true]]], (locals, 9)), memo) := by
  have nil : lowerList none [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  rw [lowerList.eq_def none [.cont]]
  dsimp only
  rw [lowerStmt.eq_def none .cont]
  simp only [nil]
  rfl

/-- `do { return; } while (c)`: an outermost loop declares the return flag,
short-circuits the next condition, and re-raises return after the loop. -/
theorem return_run (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((lowerLoops (some []) [.doWhile {} [.ret none] c]).run sc).run (locals, 7)).run memo =
      .ok (([.block [RawStmt.declBool "first8" true, RawStmt.declBool "ret7" false,
        .loop {} (.binop .and (.unop .not (.name "ret7")) (.binop .or (.name "first8") c))
          [RawStmt.setBool "first8" false, .block [RawStmt.setBool "ret7" true]],
        .ite (.name "ret7") [.ret none] []]], (locals, 9)), memo) := by
  have nil : lowerList (some []) [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  rw [lowerList.eq_def (some []) [(.ret none)]]
  dsimp only
  rw [lowerStmt.eq_def (some []) (.ret none)]
  simp only [nil]
  rfl

/-- Two nested `do` loops share the fresh return flag. The inner loop propagates
return; only the outer loop declares and re-raises it. First captures follow the
post-body counters, inner before outer. -/
theorem nested_return_run (c d : RawExpr) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) :
    (((lowerLoops (some []) [.doWhile {} [.doWhile {} [.ret none] d] c]).run sc).run
      (locals, 7)).run memo =
      .ok (([.block [RawStmt.declBool "first9" true, RawStmt.declBool "ret7" false,
        .loop {} (.binop .and (.unop .not (.name "ret7")) (.binop .or (.name "first9") c))
          [RawStmt.setBool "first9" false,
            .block [RawStmt.declBool "first8" true,
              .loop {} (.binop .and (.unop .not (.name "ret7"))
                (.binop .or (.name "first8") d))
                [RawStmt.setBool "first8" false, .block [RawStmt.setBool "ret7" true]]]],
        .ite (.name "ret7") [.ret none] []]], (locals, 10)), memo) := by
  have nil : lowerList (some []) [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  rw [lowerList.eq_def (some []) [.doWhile {} [.ret none] d]]
  dsimp only
  rw [lowerStmt.eq_def (some []) (.doWhile {} [.ret none] d)]
  dsimp only
  rw [lowerLoop.eq_def (some []) (.doWhile {} [.ret none] d)]
  dsimp only
  rw [lowerList.eq_def (some []) [.ret none]]
  dsimp only
  rw [lowerStmt.eq_def (some []) (.ret none)]
  simp only [nil]
  rfl

/-- `do { if (a) break; else if (b) continue; else return; } while (c)`:
all three actual jump sites share the same finishing step. -/
theorem combined_run (a b c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((lowerLoops (some [])
      [.doWhile {} [.ite a [.brk] [.ite b [.cont] [.ret none]]] c]).run sc).run
      (locals, 7)).run memo =
      .ok (([.block [RawStmt.declBool "first10" true, RawStmt.declBool "brk7" false,
        RawStmt.declBool "ret9" false,
        .loop {} (.binop .and (.unop .not (.name "brk7"))
          (.binop .and (.unop .not (.name "ret9")) (.binop .or (.name "first10") c)))
          [RawStmt.setBool "first10" false, RawStmt.declBool "cnt8" false,
            .ite a [RawStmt.setBool "brk7" true]
              [.ite b [RawStmt.setBool "cnt8" true] [.block [RawStmt.setBool "ret9" true]]]],
        .ite (.name "ret9") [.ret none] []]], (locals, 11)), memo) := by
  have nil : lowerList (some []) [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  rw [lowerList.eq_def (some []) [.ite a [.brk] [.ite b [.cont] [.ret none]]]]
  dsimp only
  rw [lowerStmt.eq_def (some []) (.ite a [.brk] [.ite b [.cont] [.ret none]])]
  dsimp only
  rw [lowerList.eq_def (some []) [.ite b [.cont] [.ret none]]]
  dsimp only
  rw [lowerStmt.eq_def (some []) (.ite b [.cont] [.ret none])]
  dsimp only
  rw [lowerList.eq_def (some []) [.brk], lowerList.eq_def (some []) [.cont],
    lowerList.eq_def (some []) [.ret none]]
  dsimp only
  rw [lowerStmt.eq_def (some []) .brk, lowerStmt.eq_def (some []) .cont,
    lowerStmt.eq_def (some []) (.ret none)]
  simp only [nil]
  rfl

/-- A body contract with all three kinds, missing break and return slots, and a
repeated return: allocate first at 9, then ret10, then brk11; reuse ret10 on its
second read. Invariant heads remain first/break/return, unlike guard order. -/
theorem fresh_combination (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] true (do
      set ({ cnt := some "continue-alias", inLoop := true } : LoopFlags)
      pure (body, [.ret, .cnt, .brk, .ret]))).run
        { brk := some "outer-break", cnt := some "outer-continue", inLoop := true }).run
      sc).run (locals, 9)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "first9" true, RawStmt.declBool "brk11" false,
          .loop (exitSpec spec ["first9", "brk11", "ret10"] true)
            (.binop .and (.unop .not (.name "ret10"))
              (.binop .and (.unop .not (.name "brk11"))
                (.binop .and (.unop .not (.name "ret10")) (.binop .or (.name "first9") c))))
            ([RawStmt.setBool "first9" false, RawStmt.declBool "continue-alias" false] ++ body)],
          [Abrupt.ret]),
        { brk := some "outer-break", cnt := some "outer-continue", ret := some "ret10",
          inLoop := true }), (locals, 12)), memo) := by
  rw [Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo.run
    spec c _ _ sc locals 9 memo body [.ret, .cnt, .brk, .ret]
    { cnt := some "continue-alias", inLoop := true } locals 9 memo rfl]
  rfl

/-- Held, noncanonical aliases are reused at outermost exit. All incoming outer
flags are restored, despite the body using different flags for all three kinds. -/
theorem reused_combination (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] true (do
      set ({ brk := some "brk007", cnt := some "cnt006", ret := some "ret005",
             inLoop := true } : LoopFlags)
      pure (body, [.brk, .cnt, .ret]))).run
        { brk := some "outer-break", cnt := some "outer-continue", ret := some "outer-return" }).run
      sc).run (locals, 9)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "first9" true, RawStmt.declBool "brk007" false,
          RawStmt.declBool "ret005" false,
          .loop (exitSpec spec ["first9", "brk007", "ret005"] true)
            (.binop .and (.unop .not (.name "brk007"))
              (.binop .and (.unop .not (.name "ret005")) (.binop .or (.name "first9") c)))
            ([RawStmt.setBool "first9" false, RawStmt.declBool "cnt006" false] ++ body),
          .ite (.name "ret005") [.ret none] []], []),
        { brk := some "outer-break", cnt := some "outer-continue", ret := some "outer-return" }),
        (locals, 10)), memo) := by
  rw [Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo.run
    spec c _ _ sc locals 9 memo body [.brk, .cnt, .ret]
    { brk := some "brk007", cnt := some "cnt006", ret := some "ret005", inLoop := true }
    locals 9 memo rfl]
  rfl

/-- The landed quiet result remains available unchanged beside the abrupt family. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] true (pure ([], []))).run {}).run sc).run
      (locals, 9)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "first9" true,
        .loop (exitSpec spec ["first9"] false) (.binop .or (.name "first9") c)
          [RawStmt.setBool "first9" false]], []), ({} : LoopFlags)), (locals, 10)), memo) :=
  loop_exit_do_quiet spec c [] _ {} sc locals 9 memo [] none true locals 9 memo rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites.AbruptDo
