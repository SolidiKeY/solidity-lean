import Solidity.Source.AssumptionV2.Recursive
import Solidity.Semantics.RunWk

namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoopIteration

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env}

theorem skipsBodyAtFalse (G : Glob E) (frame : Fr) (state : St E) :
    let loop : AssumptionV2.Stmt E [] false .body [] [] := .whileLoop (.bool false) (.legacy (.ret rfl))
    ((family G (AssumptionV2.Program.legacy G.prog) none 8).statement frame true [] [] 0 none loop .nil).run
      (.nil, state) = (.ok (.normal .nil), (.nil, state)) := by
  dsimp only
  rw [whileIterationAtFuel (fuel := 7), whileIterationResult] <;> rfl

theorem doWhileBreakSkipsFailedCondition (G : Glob E) (frame : Fr) (state : St E) :
    let loop : AssumptionV2.Stmt E [] false .body [] [] :=
      .doWhile (.legacy .brk) (.unary .neg (.bool true))
    ((family G (AssumptionV2.Program.legacy G.prog) none 8).statement frame true [] [] 0 none loop .nil).run
      (.nil, state) = (.ok (.normal .nil), (.nil, state)) := by
  dsimp only
  rw [doWhileIterationAtFuel (fuel := 7), doWhileIterationResult] <;> rfl

theorem forContinueRunsPost (G : Glob E) (frame : Fr) (state : St E) :
    let loop : AssumptionV2.Stmt E [] false .body [.bool] [.bool] :=
      .forLoop (.legacy .skip) (.some (.local .here))
        (.some (.assign (.local .here) (.bool false))) (.legacy .cont)
    ((family G (AssumptionV2.Program.legacy G.prog) none 12).statement frame true [] [] 0 none loop
      (.cons (.bool true) .nil)).run (.nil, state) =
        (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) := by
  let program := AssumptionV2.Program.legacy G.prog
  let init : AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy .skip
  let cond : ROptBool E [.bool] := .some (.local .here)
  let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
  let body : AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy .cont
  let before : Locals E.layout [.bool] := .cons (.bool true) .nil
  let after : Locals E.layout [.bool] := .cons (.bool false) .nil
  have initialized :
      ((family G program none 11).statement frame true [0] [] 0 none init before).run (.nil, state) =
        (.ok (.normal before), (.nil, state)) := rfl
  have iterated :
      ((family G program none 11).loop frame true [1] [] 0 none cond post body before).run (.nil, state) =
        (.ok (.normal after), (.nil, state)) := by
    rw [forIterationAtFuel (fuel := 10), forIterationResult] <;> rfl
  dsimp only
  rw [forInitializerAtFuel (fuel := 11), forInitializerResult]
  simp only [Family.statementCalls, Family.itemsCalls, Family.blockCalls, List.nil_append]
  rw [initialized]
  dsimp only
  rw [iterated] <;> rfl

theorem whileBodyReturns (G : Glob E) (frame : Fr) (state : St E) :
    let loop : AssumptionV2.Stmt E [] false .body [] [] := .whileLoop (.bool true) (.legacy (.ret rfl))
    ((family G (AssumptionV2.Program.legacy G.prog) none 8).statement frame true [] [] 0 none loop .nil).run
      (.nil, state) = (.ok (.ret .nil), (.nil, state)) := rfl

theorem whileGuardFailsBeforeBody (G : Glob E) (frame : Fr) (state : St E) :
    let loop : AssumptionV2.Stmt E [] false .body [] [] :=
      .whileLoop (.unary .neg (.bool true)) (.legacy (.ret rfl))
    ((family G (AssumptionV2.Program.legacy G.prog) none 8).statement frame true [] [] 0 none loop .nil).run
      (.nil, state) = (.error (.source (.stuck "boolean unary")), (.nil, state)) := rfl


open Solidity.Correctness.Lowering.Total

theorem intrinsicSkipsFalseGuard {C : Contract} {Γ : Ctx} (state : Solidity.State C Γ) :
    TRun.loop (.simple (.bool false)) .refl (fun _ => .error .exhausted) state =
      .ok ⟨state, List.prefix_refl _⟩ := by
  rw [intrinsicLoopIterationResult]
  rfl

theorem intrinsicPropagatesBodyExhaustion {C : Contract} {Γ : Ctx} (state : Solidity.State C Γ) :
    TRun.loop (.simple (.bool true)) .refl (fun _ => .error .exhausted) state =
      .error .exhausted := by
  rw [intrinsicLoopIterationResult]
  rfl

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoopIteration
