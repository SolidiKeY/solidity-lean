import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Correctness.Lowering.Sim.Coverage.BooleanStmtInference
import Solidity.Correctness.Lowering.Sim.Coverage.ProductionV2
import Solidity.Correctness.Lowering.Total.Versions.Marked
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! A successful-pipeline allocation collision: the executable probe is backed
by `pipeline_run` under the authorized kernel hypothesis. The frozen stage-1
boundary cannot discharge allocation for this run; no v2 binding is chosen. -/
namespace Solidity.Examples.Lowering.Total.BoundaryV2

open Solidity.Correctness.Lowering.Total

def caller : ECtx := [("first00", .val .bool)]
def contract : Contract := { vars := [] }
def scope : ElabScope := { funs := [] }
def input : List RawStmt := [.doWhile {} [] (.bool false)]

/-- Exact lowering, intrinsic elaboration and placement, retaining the counter
at both phase boundaries. Errors from any phase are returned unchanged. -/
def probe : Except String (Nat × Nat) := do
  let ((raw, st), memo) ← (((lowerLoops none input).run scope).run (caller, 0)).run {}
  let ((parts, after), _) ← (((elabStmtsP contract raw).run scope).run st).run memo
  let ctx := ECtx.toNCtx caller
  let _ ← SProg.chain ctx.names ctx.ctx parts
  pure (st.2, after.2)

/-- info: Except.ok (1, 1) -/
#guard_msgs in
#eval probe

def lowered : List RawStmt :=
  [.block [RawStmt.declBool "first0" true,
    .loop {} (.binop .or (.name "first0") (.bool false))
      [RawStmt.setBool "first0" false]]]

/-- The generated first-iteration flag is allocated at zero while the
caller binding remains in the incoming scope. This receipt is kernel checked. -/
theorem lowering_run :
    (((lowerLoops none input).run scope).run (caller, 0)).run {} =
      .ok ((lowered, (caller, 1)), {}) := by
  have nil : lowerList none [] = pure ([], []) := by
    rw [lowerList.eq_def]
  unfold lowerLoops input
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  simp only [nil]
  rfl

example : (inferInstance : FreshNames).parse "first00" = some ("first", 0) := by
  decide +kernel

example : checkFresh contract caller "first0" = .ok () := rfl

example : ¬ SafeSpellings (inferInstance : FreshNames) ["first00"] [("first", 0)] := by
  intro h
  have bad := h.2.2 ("first", 0) (by simp) "first00" (by simp)
  exact bad (by decide +kernel)

private theorem bool_decl_type : elabDeclTy contract (.named "bool") =
    .ok (.prim .bool, 256) := by
  unfold elabDeclTy
  dsimp only
  rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk,
    Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.bytesTy?_mk,
    Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.fnTy?_mk]
  dsimp only
  rw [elabTy]
  rfl

private theorem bool_checked (ctx : NCtx) : check contract ctx .bool (.bool true) =
    .ok (.simple (.bool true)) :=
  Solidity.Correctness.Lowering.Sim.Coverage.BooleanReceipt.check_bool contract ctx true

private theorem bool_rows : bytesRowsOf contract (.named "bool") = .ok [] := by
  unfold bytesRowsOf
  dsimp only
  rw [Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.fnTy?_mk,
    Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.bytesTy?_mk]
  rfl

def flagProgram : SProg contract :=
  [.of (ECtx.toNCtx caller)
    (.declLocal .bool (Var.ofName "first0") (some (.simple (.bool true))))]

/-- Under the authorized kernel equation hypothesis, the actual declaration
producer accepts the flag beside the aliased caller. The complete pipeline
receipt below composes this step with the generated loop. -/
theorem flag_run (hk : Solidity.Goals.elabKernelTotal) :
    (((elabStmtP contract (RawStmt.declBool "first0" true)).run
      { funs := [], top := false }).run (caller, 1)).run {} =
      .ok ((flagProgram, (("first0", .val .bool) :: caller, 1)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  rw [hp]
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM, Option.mapM, fnPure_other]
  conv => lhs; whnf
  simp only [bytesStmt, RawStmt.mapExprsM, Option.mapM, bytesPure_other]
  conv => lhs; whnf
  simp only [RawStmt.exprs, Option.toList, List.map_cons, List.map_nil,
    List.forIn_cons, List.forIn_nil, Bool.false_eq_true, if_false, narrowWholeUse?_other]
  conv => lhs; whnf
  simp only [narrowPure_other]
  conv => lhs; whnf
  rw [(hk.1 contract).1.2.2.2.1]
  unfold elabStmt1With
  dsimp only
  rw [bool_decl_type]
  dsimp only [ElabM.lift, StateT.lift, ReaderT.run, StateT.run, Bind.bind,
    ReaderT.bind, StateT.bind, Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
  simp only [Option.mapM, checkIn, bool_checked, bool_rows]
  conv => lhs; whnf
  rfl

open Solidity.Correctness.Lowering.Sim.Coverage.BooleanReceipt

def flagLocals : ECtx := ("first0", .val .bool) :: caller

def setFlagProgram : SProg contract :=
  [.of (ECtx.toNCtx flagLocals) (.assignLocal .here (.simple (.bool false)))]

private theorem synth_flag : synth contract (ECtx.toNCtx flagLocals) (.name "first0") =
    .ok (.val .bool (.simple (.local .here))) := by
  rw [synth]
  rfl

private theorem narrow_flag (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    narrowPost contract (.name "first0") (.bool false) sc (flagLocals, k) memo =
      .ok (([], (flagLocals, k)), memo) := rfl

/-- The loop's actual flag write also succeeds in the aliased intrinsic context. -/
theorem set_flag_run (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (RawStmt.setBool "first0" false)
      { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((setFlagProgram, (flagLocals, 1)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  have ha : (elabRec contract ()).hoistAssign (.name "first0") (.bool false) =
      pure ([], .assign (.name "first0") (.bool false)) :=
    kernel_hoist_assign_bool hk contract "first0" false
  rw [hp]
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM, fnPure_other]
  conv => lhs; whnf
  simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
  conv => lhs; whnf
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, if_false, narrowWholeUse?_other, narrowWholeUse?_name]
  conv => lhs; whnf
  simp only [narrowPure_other]
  conv => lhs; whnf
  rw [(hk.1 contract).1.2.2.2.2.1]
  unfold hoistStmtWith
  dsimp only
  rw [ha]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [nctx_run]
  conv => lhs; whnf
  dsimp only
  rw [(hk.1 contract).1.2.2.2.1]
  unfold elabStmt1With
  dsimp only
  conv => lhs; whnf
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [narrow_flag]
  dsimp only
  unfold synthM
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [nctx_run]
  dsimp only
  rw [synth_flag]
  dsimp only [ElabM.lift, StateT.lift, Bind.bind, ReaderT.bind, StateT.bind,
    Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
  simp only [checkIn, check_bool]
  rfl

def condition : RawExpr := .binop .or (.name "first0") (.bool false)
def conditionValue : Val contract [.val .bool, .val .bool] .bool :=
  .binop .or rfl rfl (.simple (.local .here)) (.simple (.bool false))

private theorem condition_not_constant : condition.constRat? = none := by
  unfold condition
  rw [RawExpr.constRat?, RawExpr.constRat?]
  all_goals first | rfl | simp

private theorem flag_not_literal : (RawExpr.name "first0").isLit = false := by
  rw [RawExpr.isLit]
  all_goals first | rfl | simp

private theorem check_flag : check contract (ECtx.toNCtx flagLocals) .bool (.name "first0") =
    .ok (.simple (.local .here)) := by
  rw [check, checkVia, synth_flag]
  all_goals first | rfl | simp

private theorem check_condition : check contract (ECtx.toNCtx flagLocals)
    .bool condition = .ok conditionValue := by
  have hc := condition_not_constant
  dsimp only [condition] at hc
  unfold condition
  rw [check, hc]
  simp only [flag_not_literal, Bool.false_and, Bool.false_eq_true, if_false]
  rw [checkVia, synth, hc]
  simp only [flag_not_literal, Bool.false_eq_true, if_false]
  rw [synth_flag]
  dsimp only
  conv => lhs; whnf
  simp only [synth_bool]
  conv => lhs; whnf
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, TExpr.toVal?, BinOp.accepts, BinOp.ret]
  rw [check_flag, check_bool]
  rfl
  all_goals simp

private theorem bool_any (f : RawExpr → Bool) :
    RawExpr.any f (.bool false) = f (.bool false) := by
  rw [RawExpr.any]
  all_goals first | rfl | simp

private theorem condition_hoist (hk : Solidity.Goals.elabKernelTotal) :
    hoist contract condition { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((([], condition), (flagLocals, 1)), {}) := by
  have hh : hoist contract = hoistWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.2.2.2
  have hf : condition.foldConst = pure condition := by
    unfold RawExpr.foldConst
    rw [condition_not_constant]
  have hp : ((RawExpr.bool false).hasCall || (RawExpr.bool false).hasIncDec ||
      hasNarrow contract flagLocals (.bool false) ||
      powerDataNeeded contract { funs := [], top := false } flagLocals (.bool false)) = false := by
    simp only [RawExpr.hasCall, RawExpr.hasIncDec, hasNarrow, powerDataNeeded, bool_any]
    rfl
  rw [hh]
  unfold hoistWith
  rw [hf]
  conv => lhs; whnf
  rw [hp]
  rfl

/-- Loop-condition processing succeeds without allocating a prelude. -/
theorem condition_run (hk : Solidity.Goals.elabKernelTotal) :
    loopExpr contract (ECtx.toNCtx flagLocals) .bool condition "condition"
      { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((conditionValue, (flagLocals, 1)), {}) := by
  unfold loopExpr loopExprWith
  conv => lhs; whnf
  rw [condition_hoist hk]
  conv => lhs; whnf
  rw [check_condition]
  rfl

open Solidity.Correctness.Lowering.Sim

def bodyBlock : Blk contract [.val .bool, .val .bool] :=
  ⟨_, .cons (.assignLocal .here (.simple (.bool false))) .nil⟩

theorem body_placed : SProg.chain (ECtx.toNCtx flagLocals).names
    (ECtx.toNCtx flagLocals).ctx setFlagProgram = .ok bodyBlock := rfl

theorem body_run (hk : Solidity.Goals.elabKernelTotal) :
    elabScope contract (ECtx.toNCtx flagLocals) [RawStmt.setBool "first0" false]
      { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((bodyBlock, (flagLocals, 1)), {}) := by
  apply CoverageBranch.actual_scope (C := contract)
    (sc := { funs := [], top := false }) (Γ := ECtx.toNCtx flagLocals)
    (entry := flagLocals) (k := 1)
    (CoverageBranch.Children.cons (set_flag_run hk)
      (CoverageBranch.Children.nil (flagLocals, 1) ({} : CallMemo)))
  exact body_placed

def loopProgram : SProg contract :=
  [.of (ECtx.toNCtx flagLocals) (.loop .auto conditionValue bodyBlock.2)]

private theorem loop_primitive (hk : Solidity.Goals.elabKernelTotal) :
    elabStmt1 contract (.loop {} condition [RawStmt.setBool "first0" false])
      { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((loopProgram, (flagLocals, 1)), {}) :=
  CoverageControl.producer_loop_default_success contract hk _ _
    { funs := [], top := false } (flagLocals, 1) (flagLocals, 1) (flagLocals, 1)
    {} {} {} conditionValue bodyBlock (condition_run hk) (body_run hk)

/-- Full preprocessing and elaboration of the generated loop. -/
theorem loop_run (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (.loop {} condition [RawStmt.setBool "first0" false])
      { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((loopProgram, (flagLocals, 1)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  have hg : (elabRec contract ()).elabStmt1
      (.loop {} condition [RawStmt.setBool "first0" false])
      { funs := [], top := false } (flagLocals, 1) {} =
      .ok ((loopProgram, (flagLocals, 1)), {}) := loop_primitive hk
  dsimp only [condition] at hg
  rw [hp]
  unfold condition
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM, fnPure_binop, fnPure_other]
  conv => lhs; whnf
  simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other]
  conv => lhs; whnf
  simp only [RawStmt.exprs, RawLoopSpec.exprs, Option.toList, List.flatMap_nil,
    List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.forIn_cons, List.forIn_nil, Bool.false_eq_true, if_false,
    narrowWholeUse?_binop, narrowWholeUse?_name, narrowWholeUse?_other]
  conv => lhs; whnf
  simp only [narrowPure_binop, narrowPure_other]
  conv => lhs; whnf
  dsimp only
  simp only [List.reverse_nil]
  rw [hg]
  rfl

def program : Blk contract [.val .bool] :=
  ⟨[.val .bool, .val .bool],
    .cons (.declLocal .bool (Var.ofName "first0") (some (.simple (.bool true))))
      (.cons (.loop .auto conditionValue bodyBlock.2) .nil)⟩

theorem program_placed : SProg.chain (ECtx.toNCtx caller).names
    (ECtx.toNCtx caller).ctx (flagProgram ++ loopProgram) = .ok program := rfl

private theorem block_run (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (.block [RawStmt.declBool "first0" true,
      .loop {} condition [RawStmt.setBool "first0" false]]) scope (caller, 1) {} =
      .ok ((flagProgram ++ loopProgram, (caller, 1)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  have hb : (elabRec contract ()).elabStmt1 (.block [RawStmt.declBool "first0" true,
      .loop {} condition [RawStmt.setBool "first0" false]]) scope (caller, 1) {} =
      .ok ((flagProgram ++ loopProgram, (caller, 1)), {}) := by
    have h := CoverageBranch.actual_block (C := contract) hk (sc := scope)
      (CoverageBranch.Children.cons (flag_run hk)
        (CoverageBranch.Children.cons (loop_run hk)
          (CoverageBranch.Children.nil (flagLocals, 1) ({} : CallMemo))))
    simpa only [List.append_nil] using h
  rw [hp]
  conv => lhs; whnf
  dsimp only
  rw [hb]
  rfl

/-- Kernel-proved elaboration of the complete lowered output, with both state layers. -/
theorem elaborated (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtsP contract lowered scope (caller, 1) {} =
      .ok ((flagProgram ++ loopProgram, (caller, 1)), {}) := by
  simpa only [List.append_nil] using CoverageBranch.actual_list
    (CoverageBranch.Children.cons (block_run hk)
      (CoverageBranch.Children.nil (caller, 1) ({} : CallMemo)))

def request : Request :=
  ⟨contract, ⟨inferInstance, none, input, scope, ⟨(caller, 0), {}⟩⟩, none⟩
def output : ProductionOutput := ⟨lowered, ⟨(caller, 1), {}⟩⟩
def after : Solidity.Correctness.Lowering.Checker.Snapshot := ⟨(caller, 1), {}⟩

/-- The actual full production pipeline succeeds under only the authorized
kernel hypothesis. This is the proof counterpart to the executable probe. -/
theorem pipeline_run (hk : Solidity.Goals.elabKernelTotal) :
    request.pipeline output after (flagProgram ++ loopProgram) program :=
  ⟨lowering_run, elaborated hk, program_placed⟩

/-- The frozen candidate trace protects the caller spelling and includes the
same parsed identifier in its generated interval. Its safety obligation fails. -/
theorem candidate_scope_unsafe :
    ¬ SafeSpellings request.input.names
      (Allocation.scope request output after).protectedNames
      (Allocation.scope request output after).generated := by
  have protectedMember : "first00" ∈ (Allocation.scope request output after).protectedNames := by
    change "first00" ∈ caller.map Prod.fst ++ _
    exact List.mem_append_left _ (by decide +kernel)
  have generated : ("first", 0) ∈ (Allocation.scope request output after).generated := by
    change ("first", 0) ∈ Allocation.generated request.input.names 0 1 (_ ++ ["first00"])
    unfold Allocation.generated
    rw [List.filterMap_append]
    exact List.mem_append_right _ (by decide +kernel)
  intro safe
  exact safe.2.2 ("first", 0) generated "first00" protectedMember (by decide +kernel)

/-- This failure does not depend on selecting a decoder: the actual admitted
pipeline alone contradicts the frozen candidate's allocation obligation. -/
theorem candidate_coverage_impossible (hk : Solidity.Goals.elabKernelTotal)
    (decode : Request → Option SourceProgram) :
    ¬ CoverageObligations loopBoundaryStage1 loopBoundaryStage1.reference decode := by
  intro h
  have run := pipeline_run hk
  have entry : loopBoundaryStage1.reference.entry request :=
    ⟨output, after, flagProgram ++ loopProgram, program, run⟩
  obtain ⟨scopes, trace, safe⟩ :=
    h.allocation request output after (flagProgram ++ loopProgram) program entry run
  change Allocation.trace request output after (flagProgram ++ loopProgram) program scopes at trace
  rw [trace.1] at safe
  exact candidate_scope_unsafe (safe _ (List.mem_singleton.mpr rfl))

theorem candidate_contract_impossible (hk : Solidity.Goals.elabKernelTotal)
    (decode : Request → Option SourceProgram) :
    ¬ LowerLoopsCorrectContract loopBoundaryStage1 loopBoundaryStage1.reference decode :=
  fun h => candidate_coverage_impossible hk decode h.2.1

namespace Reserved

/-- Unfold the common Reader/State/Except bind layers at an elaboration boundary. -/
local macro "reserved_bind" : tactic =>
  `(tactic| dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind])

/-- Reduce one preprocessing stage, then apply its explicit pure-expression laws. -/
local macro "reserved_phase" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    conv => lhs; whnf
    simp only [$facts,*]))

/-- The reserved raw witness; the legacy witness above remains unchanged. -/
def lowered : List RawStmt :=
  [.block [RawStmt.declBool "first1" true,
    .loop {} (.binop .or (.name "first1") (.bool false))
      [RawStmt.setBool "first1" false]]]

def flagProgram : SProg contract :=
  [.of (ECtx.toNCtx caller)
    (.declLocal .bool (Var.ofName "first1") (some (.simple (.bool true))))]

/-- Under the authorized kernel equation hypothesis, the actual declaration
producer accepts the flag beside the aliased caller. The complete pipeline
receipt below composes this step with the generated loop. -/
theorem flag_run (hk : Solidity.Goals.elabKernelTotal) :
    (((elabStmtP contract (RawStmt.declBool "first1" true)).run
      { funs := [], top := false }).run (caller, 2)).run {} =
      .ok ((flagProgram, (("first1", .val .bool) :: caller, 2)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  rw [hp]
  reserved_phase [RawStmt.mapExprsM, Option.mapM, fnPure_other]
  reserved_phase [bytesStmt, RawStmt.mapExprsM, Option.mapM, bytesPure_other]
  reserved_phase [RawStmt.exprs, Option.toList, List.map_cons, List.map_nil,
    List.forIn_cons, List.forIn_nil, Bool.false_eq_true, if_false, narrowWholeUse?_other]
  reserved_phase [narrowPure_other]
  conv => lhs; whnf
  rw [(hk.1 contract).1.2.2.2.1]
  unfold elabStmt1With
  dsimp only
  rw [bool_decl_type]
  dsimp only [ElabM.lift, StateT.lift, ReaderT.run, StateT.run, Bind.bind,
    ReaderT.bind, StateT.bind, Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
  simp only [Option.mapM, checkIn, bool_checked, bool_rows]
  conv => lhs; whnf
  rfl

open Solidity.Correctness.Lowering.Sim.Coverage.BooleanReceipt

def flagLocals : ECtx := ("first1", .val .bool) :: caller

def setFlagProgram : SProg contract :=
  [.of (ECtx.toNCtx flagLocals) (.assignLocal .here (.simple (.bool false)))]

private theorem synth_flag : synth contract (ECtx.toNCtx flagLocals) (.name "first1") =
    .ok (.val .bool (.simple (.local .here))) := by
  rw [synth]
  rfl

private theorem narrow_flag (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    narrowPost contract (.name "first1") (.bool false) sc (flagLocals, k) memo =
      .ok (([], (flagLocals, k)), memo) := rfl

/-- The loop's actual flag write also succeeds in the aliased intrinsic context. -/
theorem set_flag_run (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (RawStmt.setBool "first1" false)
      { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((setFlagProgram, (flagLocals, 2)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  have ha : (elabRec contract ()).hoistAssign (.name "first1") (.bool false) =
      pure ([], .assign (.name "first1") (.bool false)) :=
    kernel_hoist_assign_bool hk contract "first1" false
  rw [hp]
  reserved_phase [RawStmt.mapExprsM, fnPure_other]
  reserved_phase [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
  reserved_phase [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, if_false, narrowWholeUse?_other, narrowWholeUse?_name]
  reserved_phase [narrowPure_other]
  conv => lhs; whnf
  rw [(hk.1 contract).1.2.2.2.2.1]
  unfold hoistStmtWith
  dsimp only
  rw [ha]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [nctx_run]
  conv => lhs; whnf
  dsimp only
  rw [(hk.1 contract).1.2.2.2.1]
  unfold elabStmt1With
  dsimp only
  conv => lhs; whnf
  reserved_bind
  rw [narrow_flag]
  dsimp only
  unfold synthM
  reserved_bind
  rw [nctx_run]
  dsimp only
  rw [synth_flag]
  dsimp only [ElabM.lift, StateT.lift, Bind.bind, ReaderT.bind, StateT.bind,
    Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
  simp only [checkIn, check_bool]
  rfl

def condition : RawExpr := .binop .or (.name "first1") (.bool false)
def conditionValue : Val contract [.val .bool, .val .bool] .bool :=
  .binop .or rfl rfl (.simple (.local .here)) (.simple (.bool false))

private theorem condition_not_constant : condition.constRat? = none := by
  unfold condition
  rw [RawExpr.constRat?, RawExpr.constRat?]
  all_goals first | rfl | simp

private theorem flag_not_literal : (RawExpr.name "first1").isLit = false := by
  rw [RawExpr.isLit]
  all_goals first | rfl | simp

private theorem check_flag : check contract (ECtx.toNCtx flagLocals) .bool (.name "first1") =
    .ok (.simple (.local .here)) := by
  rw [check, checkVia, synth_flag]
  all_goals first | rfl | simp

private theorem check_condition : check contract (ECtx.toNCtx flagLocals)
    .bool condition = .ok conditionValue := by
  have hc := condition_not_constant
  dsimp only [condition] at hc
  unfold condition
  rw [check, hc]
  simp only [flag_not_literal, Bool.false_and, Bool.false_eq_true, if_false]
  rw [checkVia, synth, hc]
  simp only [flag_not_literal, Bool.false_eq_true, if_false]
  rw [synth_flag]
  dsimp only
  reserved_phase [synth_bool]
  conv => lhs; whnf
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, TExpr.toVal?, BinOp.accepts, BinOp.ret]
  rw [check_flag, check_bool]
  rfl
  all_goals simp

private theorem bool_any (f : RawExpr → Bool) :
    RawExpr.any f (.bool false) = f (.bool false) := by
  rw [RawExpr.any]
  all_goals first | rfl | simp

private theorem condition_hoist (hk : Solidity.Goals.elabKernelTotal) :
    hoist contract condition { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((([], condition), (flagLocals, 2)), {}) := by
  have hh : hoist contract = hoistWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.2.2.2
  have hf : condition.foldConst = pure condition := by
    unfold RawExpr.foldConst
    rw [condition_not_constant]
  have hp : ((RawExpr.bool false).hasCall || (RawExpr.bool false).hasIncDec ||
      hasNarrow contract flagLocals (.bool false) ||
      powerDataNeeded contract { funs := [], top := false } flagLocals (.bool false)) = false := by
    simp only [RawExpr.hasCall, RawExpr.hasIncDec, hasNarrow, powerDataNeeded, bool_any]
    rfl
  rw [hh]
  unfold hoistWith
  rw [hf]
  conv => lhs; whnf
  rw [hp]
  rfl

/-- Loop-condition processing succeeds without allocating a prelude. -/
theorem condition_run (hk : Solidity.Goals.elabKernelTotal) :
    loopExpr contract (ECtx.toNCtx flagLocals) .bool condition "condition"
      { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((conditionValue, (flagLocals, 2)), {}) := by
  unfold loopExpr loopExprWith
  conv => lhs; whnf
  rw [condition_hoist hk]
  conv => lhs; whnf
  rw [check_condition]
  rfl

open Solidity.Correctness.Lowering.Sim

def bodyBlock : Blk contract [.val .bool, .val .bool] :=
  ⟨_, .cons (.assignLocal .here (.simple (.bool false))) .nil⟩

theorem body_placed : SProg.chain (ECtx.toNCtx flagLocals).names
    (ECtx.toNCtx flagLocals).ctx setFlagProgram = .ok bodyBlock := rfl

theorem body_run (hk : Solidity.Goals.elabKernelTotal) :
    elabScope contract (ECtx.toNCtx flagLocals) [RawStmt.setBool "first1" false]
      { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((bodyBlock, (flagLocals, 2)), {}) := by
  apply CoverageBranch.actual_scope (C := contract)
    (sc := { funs := [], top := false }) (Γ := ECtx.toNCtx flagLocals)
    (entry := flagLocals) (k := 2)
    (CoverageBranch.Children.cons (set_flag_run hk)
      (CoverageBranch.Children.nil (flagLocals, 2) ({} : CallMemo)))
  exact body_placed

def loopProgram : SProg contract :=
  [.of (ECtx.toNCtx flagLocals) (.loop .auto conditionValue bodyBlock.2)]

private theorem loop_primitive (hk : Solidity.Goals.elabKernelTotal) :
    elabStmt1 contract (.loop {} condition [RawStmt.setBool "first1" false])
      { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((loopProgram, (flagLocals, 2)), {}) :=
  CoverageControl.producer_loop_default_success contract hk _ _
    { funs := [], top := false } (flagLocals, 2) (flagLocals, 2) (flagLocals, 2)
    {} {} {} conditionValue bodyBlock (condition_run hk) (body_run hk)

/-- Full preprocessing and elaboration of the generated loop. -/
theorem loop_run (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (.loop {} condition [RawStmt.setBool "first1" false])
      { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((loopProgram, (flagLocals, 2)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  have hg : (elabRec contract ()).elabStmt1
      (.loop {} condition [RawStmt.setBool "first1" false])
      { funs := [], top := false } (flagLocals, 2) {} =
      .ok ((loopProgram, (flagLocals, 2)), {}) := loop_primitive hk
  dsimp only [condition] at hg
  rw [hp]
  unfold condition
  reserved_phase [RawStmt.mapExprsM, fnPure_binop, fnPure_other]
  reserved_phase [bytesStmt, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other]
  reserved_phase [RawStmt.exprs, RawLoopSpec.exprs, Option.toList, List.flatMap_nil,
    List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.forIn_cons, List.forIn_nil, Bool.false_eq_true, if_false,
    narrowWholeUse?_binop, narrowWholeUse?_name, narrowWholeUse?_other]
  reserved_phase [narrowPure_binop, narrowPure_other]
  conv => lhs; whnf
  dsimp only
  simp only [List.reverse_nil]
  rw [hg]
  rfl

def program : Blk contract [.val .bool] :=
  ⟨[.val .bool, .val .bool],
    .cons (.declLocal .bool (Var.ofName "first1") (some (.simple (.bool true))))
      (.cons (.loop .auto conditionValue bodyBlock.2) .nil)⟩

theorem program_placed : SProg.chain (ECtx.toNCtx caller).names
    (ECtx.toNCtx caller).ctx (flagProgram ++ loopProgram) = .ok program := rfl

private theorem block_run (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (.block [RawStmt.declBool "first1" true,
      .loop {} condition [RawStmt.setBool "first1" false]]) scope (caller, 2) {} =
      .ok ((flagProgram ++ loopProgram, (caller, 2)), {}) := by
  have hp : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    (hk.1 contract).1.2.2.1
  have hb : (elabRec contract ()).elabStmt1 (.block [RawStmt.declBool "first1" true,
      .loop {} condition [RawStmt.setBool "first1" false]]) scope (caller, 2) {} =
      .ok ((flagProgram ++ loopProgram, (caller, 2)), {}) := by
    have h := CoverageBranch.actual_block (C := contract) hk (sc := scope)
      (CoverageBranch.Children.cons (flag_run hk)
        (CoverageBranch.Children.cons (loop_run hk)
          (CoverageBranch.Children.nil (flagLocals, 2) ({} : CallMemo))))
    simpa only [List.append_nil] using h
  rw [hp]
  conv => lhs; whnf
  dsimp only
  rw [hb]
  rfl

/-- Kernel-proved elaboration of the complete lowered output, with both state layers. -/
theorem elaborated (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtsP contract lowered scope (caller, 2) {} =
      .ok ((flagProgram ++ loopProgram, (caller, 2)), {}) := by
  simpa only [List.append_nil] using CoverageBranch.actual_list
    (CoverageBranch.Children.cons (block_run hk)
      (CoverageBranch.Children.nil (caller, 2) ({} : CallMemo)))

end Reserved

end Solidity.Examples.Lowering.Total.BoundaryV2
