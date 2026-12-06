import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Actual for-loop lowering allocates a return flag and suppresses the nonempty
update on return. The condition reads the same flag before the source condition. -/
theorem actual_return_update (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((lowerLoops (some [])
      [.forLoop {} [] (some (.name "condition")) [.setBool "updated" true] [.ret none]]).run
      sc).run (locals, 0)).run memo =
    .ok (([.block [.declBool "ret0" false,
      .loop {} (.binop .and (.unop .not (.name "ret0")) (.name "condition"))
        [.block [.setBool "ret0" true],
         .ite (.unop .not (.name "ret0")) [.setBool "updated" true] []],
      .ite (.name "ret0") [.ret none] []]], (locals, 1)), memo) := by
  simp only [lowerLoops, lowerList.eq_def, lowerStmt.eq_def, ↓reduceIte, lowerLoop.eq_def,
    Option.getD_some, Bool.false_and, List.isEmpty_nil, Bool.and_true, Option.isNone_none,
    Bool.false_eq_true, bind_pure_comp, pure_bind, List.nil_append, bind_pure,
    List.isEmpty_iff, map_pure, ite_self, bind_assoc, StateT.run'_eq, StateT.run_bind,
    map_bind, Functor.map_map, ReaderT.run_bind, ReaderT.run_map, StateT.run_map]
  rfl


/-- Allocation follows branches (break, return, continue), but both guards read
break then return. Continue is reset and does not suppress the update. -/
theorem actual_mixed_update (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((lowerLoops (some [])
      [.forLoop { inv := [.name "invariant"] } [.setBool "initialized" true]
        (some (.name "condition")) [.setBool "updated" true]
        [.ite (.name "break") [.brk]
          [.ite (.name "return") [.ret none] [.cont]]]]).run
      sc).run (locals, 0)).run memo =
    .ok (([.block [.setBool "initialized" true, .declBool "brk0" false, .declBool "ret1" false,
      .loop { inv := [.name "invariant",
          .binop .or (.name "brk0") (.unop .not (.name "brk0")),
          .binop .or (.name "ret1") (.unop .not (.name "ret1"))], brk := true }
        (.binop .and (.unop .not (.name "brk0"))
          (.binop .and (.unop .not (.name "ret1")) (.name "condition")))
        [.declBool "cnt2" false,
         .ite (.name "break") [.setBool "brk0" true]
           [.ite (.name "return") [.block [.setBool "ret1" true]]
             [.setBool "cnt2" true]],
         .ite (.binop .and (.unop .not (.name "brk0"))
           (.unop .not (.name "ret1"))) [.setBool "updated" true] []],
      .ite (.name "ret1") [.ret none] []]], (locals, 3)), memo) := by
  simp only [lowerLoops, lowerList.eq_def, lowerStmt.eq_def, ↓reduceIte, lowerLoop.eq_def,
    Option.getD_some, Bool.false_and, List.isEmpty_cons, Bool.and_self, List.isEmpty_nil,
    Bool.and_true, Option.isNone_none, Bool.false_eq_true, bind_pure_comp, pure_bind,
    bind_pure, List.isEmpty_iff, map_pure, ite_self, bind_assoc, List.nil_append, map_bind,
    StateT.run'_eq, StateT.run_bind, Functor.map_map, ReaderT.run_bind, ReaderT.run_map,
    StateT.run_map]
  rfl

/-- The nested loop reuses the first branch's return flag. Only the outer
loop declares it and emits a return; both nonempty updates read that flag. -/
theorem actual_nested_reuse_update (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) :
    (((lowerLoops (some [])
      [.forLoop {} [] (some (.name "outer")) [.setBool "outerUpdated" true]
        [.ite (.name "pick") [.ret none]
          [.forLoop {} [] (some (.name "inner")) [.setBool "innerUpdated" true]
            [.ret none]]]]).run sc).run (locals, 0)).run memo =
    .ok (([.block [.declBool "ret0" false,
      .loop {} (.binop .and (.unop .not (.name "ret0")) (.name "outer"))
        [.ite (.name "pick") [.block [.setBool "ret0" true]]
          [.loop {} (.binop .and (.unop .not (.name "ret0")) (.name "inner"))
            [.block [.setBool "ret0" true],
             .ite (.unop .not (.name "ret0")) [.setBool "innerUpdated" true] []]],
         .ite (.unop .not (.name "ret0")) [.setBool "outerUpdated" true] []],
      .ite (.name "ret0") [.ret none] []]], (locals, 1)), memo) := by
  simp only [lowerLoops, lowerList.eq_def, lowerStmt.eq_def, ↓reduceIte, lowerLoop.eq_def,
    Option.getD_some, Bool.false_and, List.isEmpty_nil, Bool.and_true, Option.isNone_none,
    Bool.false_eq_true, bind_pure_comp, pure_bind, List.nil_append, bind_pure,
    List.isEmpty_iff, map_pure, ite_self, bind_assoc, map_bind, StateT.run'_eq,
    StateT.run_bind, Functor.map_map, ReaderT.run_bind, ReaderT.run_map, StateT.run_map]
  rfl


/-- The finishing theorem itself handles allocation misses, duplicate visits,
noncanonical continue reuse, and arbitrary outer flags. The return-first guard
order differs from the break-first invariant-head order. -/
theorem fresh_finishing (spec : RawLoopSpec) (c : RawExpr) (init body : List RawStmt)
    (outer : LoopFlags) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c init [.setBool "updated" true] false
      (do set ({ cnt := some "continue-alias", inLoop := true } : LoopFlags)
          pure (body, [.ret, .cnt, .brk, .ret]))).run outer).run sc).run
      (locals, 7)).run memo =
    .ok (((Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate.output
      spec c init [.setBool "updated" true] body [.ret, .brk, .ret] outer
      { cnt := some "continue-alias", inLoop := true }
      { brk := some "brk8", cnt := some "continue-alias", ret := some "ret7", inLoop := true }
      ["ret7", "brk8", "ret7"] ["ret7", "brk8", "ret7"],
      { outer with ret := if !outer.inLoop then outer.ret else some "ret7" }),
      (locals, 9)), memo) := by
  have h := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate.finish
    spec c init [.setBool "updated" true] rfl
    (do set ({ cnt := some "continue-alias", inLoop := true } : LoopFlags)
        pure (body, [.ret, .cnt, .brk, .ret])) outer sc locals 7 memo
    body [.ret, .cnt, .brk, .ret] List.mem_cons_self
    { cnt := some "continue-alias", inLoop := true } (locals, 7) memo rfl
  simpa only [bind_pure_comp, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne, ne_eq, reduceCtorEq,
    not_false_eq_true, List.filter_cons_of_pos, bne_self_eq_false, Bool.false_eq_true,
    List.filter_cons_of_neg, List.filter_nil, orderedNames, selectStep, selected, base,
    install, Nat.reduceAdd] using h

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites.ReturnUpdate
