import Solidity.Examples.Lowering.Total.ExecutionObservation
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Correctness.Lowering.Sim.Coverage.BooleanStmtInference
import Solidity.Correctness.Lowering.Sim.Coverage.ProductionV2

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FlagPipelineReceipt

open Solidity.Semantics Solidity.Correctness.Lowering.Total
open Solidity.Examples.Lowering.Total.ExecutionObservation
open Solidity.Correctness.Lowering.Sim.Coverage.BooleanReceipt

/-- The actual pipeline for `flag = true` preserves the input locals and memo
    and emits the same storage write used in the execution obstruction. -/
theorem flag_pipeline_from_kernel (kernel : Solidity.Goals.elabKernelTotal) :
    ∃ after parts, flagRequest.pipeline ⟨flagRequest.input.raw, flagRequest.input.before⟩
      after parts ⟨[], flagTarget⟩ := by
  letI : FreshNames := flagRequest.input.names
  let statement : Stmt flagRequest.contract [] [] :=
    .assign (.root "flag" rfl) (.val (.simple (.bool true)))
  let parts : SProg flagRequest.contract := [.of flagRequest.context statement]
  refine ⟨flagRequest.input.before, parts, flag_production, ?_, ?_⟩
  · have fix := (kernel.1 flagRequest.contract).1
    have single : elabStmtP flagRequest.contract =
        elabStmtPWith flagRequest.contract (elabRec flagRequest.contract ()) := fix.2.2.1
    have orderedName : RawExpr.orderNamed [] (.name "flag") = .ok (.name "flag") := rfl
    have orderedBool : RawExpr.orderNamed [] (.bool true) = .ok (.bool true) := rfl
    have wholeFlag :
        narrowWhole flagRequest.contract flagRequest.input.before.locals.1 (.name "flag") = false := rfl
    have post : narrowPost flagRequest.contract (.name "flag") (.bool true)
        flagRequest.input.scope flagRequest.input.before.locals flagRequest.input.before.memo =
          .ok (([], flagRequest.input.before.locals), flagRequest.input.before.memo) := rfl
    have synthFlag : synth flagRequest.contract flagRequest.input.before.locals.1.toNCtx (.name "flag") =
        .ok (.path (.prim .bool) (.loc (.root "flag" rfl))) := by
      rw [synth]; rfl
    have one : elabStmtP flagRequest.contract (.assign (.name "flag") (.bool true))
        flagRequest.input.scope flagRequest.input.before.locals flagRequest.input.before.memo =
          .ok ((parts, flagRequest.input.before.locals), flagRequest.input.before.memo) := by
      rw [single]
      conv => lhs; whnf
      simp only [RawStmt.mapExprsM, orderedName, orderedBool]
      conv => lhs; whnf
      simp only [RawStmt.mapExprsM, fnPure_other]
      conv => lhs; whnf
      simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
      conv => lhs; whnf
      simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
        Bool.false_eq_true, if_false, narrowWholeUse?_other, narrowWholeUse?_name, wholeFlag]
      conv => lhs; whnf
      simp only [narrowPure_other]
      conv => lhs; whnf
      rw [fix.2.2.2.2.1]
      unfold hoistStmtWith
      dsimp only
      rw [(kernel.1 flagRequest.contract).2.1.2.2.2.1,
        kernel_hoist_assign_bool kernel flagRequest.contract "flag" true]
      dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
        ReaderT.pure, StateT.pure, Except.pure]
      rw [nctx_run]
      conv => lhs; whnf
      dsimp only
      rw [fix.2.2.2.1]
      unfold elabStmt1With
      dsimp only
      conv => lhs; whnf
      dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
      rw [post]
      dsimp only
      unfold synthM
      dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
      rw [nctx_run]
      dsimp only
      rw [synthFlag]
      dsimp only [ElabM.lift, StateT.lift, Bind.bind, ReaderT.bind, StateT.bind,
        Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
      simp only [checkIn, check_bool]
      rfl
    change elabStmtsP flagRequest.contract [.assign (.name "flag") (.bool true)]
      flagRequest.input.scope flagRequest.input.before.locals flagRequest.input.before.memo = _
    rw [elabStmtsP_cons, elabStmtsP_nil]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [one]
    rfl
  · rfl

end Solidity.Examples.Lowering.Total.ExecutionObservation.FlagPipelineReceipt
