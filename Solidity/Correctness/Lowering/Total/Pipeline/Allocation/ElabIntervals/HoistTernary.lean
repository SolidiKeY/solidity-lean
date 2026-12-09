import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-!
# The ternary arm preserves an entry counter floor

This leaf uses the public floor interface from checkpoint
`63de95c529d816c2382fd896b265d562fc6da510`. The allocation lane supplies
`HoistFloors` by induction; these are callback obligations, not restrictions
on a whole-run request. No monotonicity of speculative intermediate counters
is required: `above_get` retains the saved floor for `above_set`.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics

-- Discard unreachable continuations before applying the general bind law.
private theorem throw_tail_above {α β : Type} (n : Nat) (err : String)
    (f : α → ElabM β) : Above n ((throw err : ElabM α) >>= f) := by
  exact above_throw n err

private theorem pure_head_above {α β : Type} {n : Nat} (a : α)
    (f : α → ElabM β) (hf : Above n (f a)) :
    Above n ((pure a : ElabM α) >>= f) := hf

-- Dispatch on the operation before unification, so a large continuation is
-- never compared speculatively with every primitive floor law.
local syntax (name := ternaryFloorStep) "ternary_floor_step" : tactic

open Lean Meta Elab Tactic in
@[tactic ternaryFloorStep] private def evalTernaryFloorStep : Tactic :=
    fun _ => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return
  unless t.isAppOf ``Above do throwError "expected Above or forall"
  let mut op := t.getAppArgs.back!.consumeMData.headBeta
  while op.isLet do
    op := (op.letBody!.instantiate1 op.letValue!).consumeMData.headBeta
  let args := t.getAppArgs
  replaceMainGoal [← g.change (mkAppN t.getAppFn (args.set! (args.size - 1) op))]
  let hr := mkIdent `hr
  if op.isAppOf ``Bind.bind then
    let prior := op.getAppArgs[4]!.consumeMData.headBeta
    if prior.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| with_reducible apply pure_head_above))
    else if prior.getAppFn.constName?.any (fun n => n.toString.endsWith ".throw") then
      evalTactic (← `(tactic| with_reducible apply throw_tail_above))
    else if prior.isAppOf ``getThe then
      evalTactic (← `(tactic| with_reducible refine above_getMemo fun memo => ?_))
    else if prior.isAppOf ``MonadStateOf.get || prior.isAppOf ``MonadState.get then
      if prior.getAppArgs[0]!.isConstOf ``CallMemo then
        evalTactic (← `(tactic| with_reducible refine above_getMemo fun memo => ?_))
      else
        evalTactic (← `(tactic| with_reducible refine above_get fun saved saved_floor => ?_))
    else if prior.isAppOf ``MonadReaderOf.read || prior.isAppOf ``MonadReader.read then
      evalTactic (← `(tactic| with_reducible refine above_read fun scope => ?_))
    else
      evalTactic (← `(tactic| with_reducible apply above_bind))
  else if op.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| with_reducible exact above_pure _ _))
  else if op.getAppFn.constName?.any (fun n => n.toString.endsWith ".throw") then
    evalTactic (← `(tactic| with_reducible_and_instances exact above_throw _ _))
  else if op.isAppOf ``freshCapture then
    evalTactic (← `(tactic| with_reducible exact above_of_keeps (keeps_freshCapture _) _))
  else if op.isAppOf ``ElabM.lift then
    evalTactic (← `(tactic| with_reducible exact above_of_keeps (keeps_lift _) _))
  else if op.isAppOf ``liftM then
    evalTactic (← `(tactic| with_reducible exact above_liftM _ _))
  else if op.isAppOf ``modifyThe then
    evalTactic (← `(tactic| with_reducible exact above_modifyMemo _))
  else if op.isAppOf ``MonadStateOf.set then
    evalTactic (← `(tactic| with_reducible exact above_set (by assumption)))
  else if op.isAppOf ``ElabRec.hoist then
    evalTactic (← `(tactic| with_reducible apply ($hr).hoist))
  else if op.isAppOf ``ElabRec.elabStmtsP then
    evalTactic (← `(tactic| with_reducible apply ($hr).elabStmtsP))
  else
    let laws := [( ``ctx, ``ctx_above), (``nctx, ``nctx_above),
      (``synthM, ``synthM_above), (``checkIn, ``checkIn_above),
      (``captureRef, ``captureRef_above), (``afterCapture, ``afterCapture_above),
      (``declareShape, ``declareShape_above)]
    for (operation, law) in laws do
      if op.isAppOf operation then
        evalTactic (← `(tactic| with_reducible apply $(mkIdent law)))
        return
    try evalTactic (← `(tactic| split))
    catch _ => throwError "unsupported floor operation head: {op.getAppFn}"

/-- Every successful output of the actual ternary arm retains the entry floor,
including strings, speculative scalar/reference probes, reference joins and
pure fallback. The `hoist` and `elabStmtsP` fields of `hr` are the local
induction obligations used here; the remaining fields match the shared arm
interface. Saved contexts, counters and memo states are unrestricted. -/
theorem hoistWith_ternary_above [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e c a b : RawExpr) (he : e.foldConst = .ok (.ternary c a b)) :
    Above n (hoistWith C rc e) := by
  unfold hoistWith
  refine above_liftM_bind fun folded hfolded => ?_
  rw [he] at hfolded
  cases hfolded
  dsimp only
  repeat (any_goals ternary_floor_step)

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
