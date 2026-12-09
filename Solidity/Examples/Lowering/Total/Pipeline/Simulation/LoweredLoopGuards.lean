import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopGuards

namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoweredLoopGuards

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites (notAny_ordered_bare notAny_twice)

variable {C : Contract} {Γ : Ctx}

private def flagContext [FreshNames] (name : String) : NCtx :=
  ECtx.toNCtx [(name, .val .bool)]

private def singleFlag [FreshNames] (name : String) : List (String × Idx (flagContext name).ctx (.val .bool)) :=
  [(name, .here)]

private theorem singleSlot [FreshNames] (name : String) :
    ∀ named ∈ singleFlag name, (flagContext name).lookupTy (Var.ofName named.1) = some (.val .bool) ∧
      (flagContext name).idx (Var.ofName named.1) (.val .bool) = .ok named.2 := by
  intro named h
  change named ∈ ([(name, .here)] : List (String × Idx (flagContext name).ctx (.val .bool))) at h
  rw [List.mem_singleton] at h
  subst named
  constructor
  · simp [flagContext, ECtx.toNCtx, NCtx.lookupTy, LocalTy.toLTy]
  · simp [flagContext, ECtx.toNCtx, NCtx.idx, NCtx.find, LocalTy.toLTy, Except.map]

private theorem checkTrue [FreshNames] (ctx : NCtx) :
    check C ctx .bool (.bool true) = .ok (.simple (.bool true)) := by
  rw [check]
  · rw [checkVia, synth]
    rfl
  all_goals intros <;> contradiction

private abbrev breakContext [FreshNames] := flagContext "brk"
private abbrev breakFlags [FreshNames] := singleFlag "brk"

theorem checkedBreakGuard [FreshNames] (state : State C []) :
    let raw := RawExpr.andAll (breakFlags.map fun named => .unop .not (.name named.1)) (.bool true)
    (check C breakContext .bool raw).map (fun c => c.evalT (state.push (t := .val .bool) true)) =
      .ok (.ok false) := by
  dsimp only
  rw [checkOrderedExitGuard breakContext breakFlags (.bool true) (.simple (.bool true)) (singleSlot "brk") (checkTrue breakContext)]
  change Except.ok ((orderedExitGuard [.here] (.simple (.bool true))).evalT
    (state.push (t := .val .bool) true)) = Except.ok (Except.ok false)
  rw [orderedExitGuardResult]
  rfl

theorem loopReaderRestoresCounter [FreshNames] (sc : ElabScope) (memo nextMemo : CallMemo) :
    let before : ECtx × Nat := ([("brk", .val .bool)], 5)
    let hoist : RawExpr → ElabM (SProg C × RawExpr) :=
      fun raw _ _ _ => .ok ((([], raw), ([], 6)), nextMemo)
    let raw := RawExpr.andAll (breakFlags.map fun named => .unop .not (.name named.1)) (.bool true)
    loopExprWith C hoist breakContext .bool raw "condition" sc before memo =
      .ok ((orderedExitGuard [.here] (.simple (.bool true)), before), nextMemo) := by
  dsimp only
  exact orderedExitGuardLoopRead breakContext breakFlags (.bool true) (.simple (.bool true))
    _ _ _ _ _ _ _ _ (singleSlot "brk") (checkTrue breakContext) rfl

theorem doFirstAllowsBody (state : State C Γ) :
    (orderedExitGuard [] (.binop .or rfl rfl (.simple (.local .here)) (.simple (.bool false)))).evalT
      (state.push (t := .val .bool) true) = .ok true := by
  rw [doFirstGuardResult]
  rfl

theorem firstResetRunsRest (state : State C (.val .bool :: Γ)) :
    ((Prog.cons (.assignLocal Idx.here (.simple (.bool false))) .nil).run state :
      TRes (Out C state.H (.val .bool :: Γ))) =
      .ok ⟨state.setLocal Idx.here false, List.prefix_refl _⟩ := by
  rw [resetFirstThenRun]
  rfl

theorem continueLocalStartsFalse (name : Var) (state : State C Γ) :
    ((Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) .nil).run state :
      TRes (Out C state.H (.val .bool :: Γ))) =
      .ok ⟨state.push (t := .val .bool) false, List.prefix_refl _⟩ := by
  rw [declareContinueThenRun]
  rfl

theorem breakSkipsExhaustingUpdate (state : State C Γ) :
    let update : Prog C (.val .bool :: Γ) (.val .bool :: Γ) := .cons .assumeFalse .nil
    (Stmt.ite (orderedExitGuard [.here] (.simple (.bool true))) update .nil).run
      (state.push (t := .val .bool) true) =
      .ok ⟨state.push (t := .val .bool) true, List.prefix_refl _⟩ := by
  dsimp only
  rw [forGuardedUpdateResult]
  rfl

theorem unflaggedExhaustingUpdateRuns (state : State C Γ) :
    let update : Prog C (.val .bool :: Γ) (.val .bool :: Γ) := .cons .assumeFalse .nil
    (Stmt.ite (orderedExitGuard [.here] (.simple (.bool true))) update .nil).run
      (state.push (t := .val .bool) false) = .error .exhausted := by
  dsimp only
  rw [forGuardedUpdateResult]
  rfl


/-- The lowerer allocates a fresh break name, and the reader uses that name's
typed slot with the incremented counter. The reader's temporary state is discarded. -/
theorem freshlyAllocatedBreakIsRead [FreshNames] (sc : ElabScope) (memo readMemo : CallMemo) :
    let name := FreshNames.name "brk" 5
    let ctx := flagContext name
    let hoist : RawExpr → ElabM (SProg C × RawExpr) :=
      fun raw _ _ _ => .ok ((([], raw), ([], 17)), readMemo)
    (((((notAny [.brk] (some (.bool true))).run {}).run sc).run ([], 5)).run memo).bind
      (fun (((raw, allocated), st), lowerMemo) =>
        (loopExprWith C hoist ctx .bool raw "condition" sc st lowerMemo).map
          (fun ((guard, after), finalMemo) => (((guard, allocated), after), finalMemo))) =
      .ok (((orderedExitGuard [.here] (.simple (.bool true)), { brk := some name }), ([], 6)), readMemo) := by
  dsimp only
  exact readAllocatedExitGuard [.brk] {} _ _ (singleFlag _) (.bool true) (.simple (.bool true))
    sc [] 5 6 memo readMemo _ ([], 17) _ rfl (singleSlot _) (checkTrue _) rfl

/-- The bare guard emitted by lowering skips the exhausting update when its
reused break flag is set, and executes the same update when that flag is clear. -/
theorem emittedForUpdateUsesBreakSlot [FreshNames] (state : State C []) (broken : Bool)
    (sc : ElabScope) (memo : CallMemo) :
    let fl : LoopFlags := { brk := some "brk" }
    let input := state.push (t := .val .bool) broken
    let update : Prog C [.val .bool] [.val .bool] := .cons .assumeFalse .nil
    (((((notAny [.brk]).run fl).run sc).run ([], 8)).run memo).bind
      (fun (((raw, _), _), _) =>
        (check C breakContext .bool raw).map (fun guard => (Stmt.ite guard update .nil).run input)) =
      .ok (if broken then .ok ⟨input, List.prefix_refl _⟩ else .error .exhausted) := by
  dsimp only
  have allocated := checkAllocatedUpdateGuard (C := C) [.brk] { brk := some "brk" }
    { brk := some "brk" } breakContext [] ("brk", .here) sc [] 8 8 memo rfl (singleSlot "brk")
  have rawRun : (((((notAny [.brk]).run { brk := some "brk" }).run sc).run ([], 8)).run memo) =
      .ok (((.unop .not (.name "brk"), { brk := some "brk" }), ([], 8)), memo) := by
    rw [notAny_ordered_bare]
    rfl
  rw [rawRun] at allocated ⊢
  simp only [Except.bind] at allocated ⊢
  generalize checked : check C breakContext .bool (.unop .not (.name "brk")) = result at allocated ⊢
  cases result with
  | error why => cases allocated
  | ok guard =>
    have exactGuard := congrArg (fun entry => entry.1.1.1) (Except.ok.inj allocated)
    dsimp only at exactGuard
    simp only [Except.map, exactGuard]
    rw [bareForGuardedUpdateResult]
    cases broken <;> rfl


/-- The two production guard calls share the allocated spellings after a mixed
visit with a fresh break flag, a held return flag, and a duplicate break visit. -/
theorem loopConditionReusesUpdateAllocation [FreshNames] (sc : ElabScope) (memo : CallMemo) :
    let name := FreshNames.name "brk" 5
    let final : LoopFlags := { brk := some name, ret := some "returnAlready" }
    let kinds := [Abrupt.brk, .ret, .brk]
    let body := RawExpr.name "condition"
    let exits := [name, "returnAlready", name].map fun x => RawExpr.unop .not (.name x)
    let bare := RawExpr.andAll [RawExpr.unop .not (.name name), .unop .not (.name "returnAlready")]
      (.unop .not (.name name))
    ((((do let update ← notAny kinds
           let condition ← notAny kinds (some body)
           pure (update, condition) : LowerM (RawExpr × RawExpr)).run
      { ret := some "returnAlready" }).run sc).run ([], 5)).run memo =
      .ok ((((bare, RawExpr.andAll exits body), final), ([], 6)), memo) := by
  dsimp only
  exact notAny_twice [.brk, .ret, .brk] { ret := some "returnAlready" }
    (.name "condition") sc [] 5 memo

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoweredLoopGuards
