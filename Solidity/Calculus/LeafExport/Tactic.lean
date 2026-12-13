import Solidity.Calculus.LeafExport.State

/-!
# `sol_export`: a leaf as a plain Lean goal

After `sol_prove` a leaf is a sequent `H ⊢ φ` with no modality left.
`sol_export` turns it into an ordinary Lean goal over `Int`, `Nat`, `Bool`
and functions between them, with no `Fml`, `State` or `Storage` left, so
`omega`, `grind` and hand lemmas apply to it directly:

1. the leaf read as `Fml.Valid (H.wrap φ)` (`sol_leaf_keep`, that is
   `Proves.closeValid`), unwrapped in a typed state and evaluated
   (`sol_close_unwrap_th; intro σ; sol_close_eval; sol_close_landed`);
2. each landed write `st'.find r = some v` read as an equation of integers
   (`LeafExport.rdU_of_find`), and each `uint` read named: a root slot
   `rdU st r`, a slot of a `uint`-keyed mapping `m1 st r h a`
   (`Solidity.Calculus.LeafExport.Reads`), and in-range conversions read as
   integers (`uintOf_val_ite`);
3. every closed subterm of plain type that reads the state (a mapping as a
   function `Int → Int`, a slot or a transaction field as an `Int`)
   generalized to a fresh variable named after its root, and the state and
   every hypothesis that still mentions it cleared.

Steps 1–2 are equations; step 3 only strengthens the goal (`generalize`,
`clear`).  The proof the exported goal receives is therefore a proof of the
leaf, through `sol_leaf_keep`, checked by the kernel like any other tactic
proof.  Strengthening can lose what a proof needs: a hypothesis that still
reads the state after step 3 is cleared, so an exported goal can be
unprovable although the leaf holds.

`sol_export` fails, leaving the goal as it was, when the goal itself still
reads the state after these steps (a struct member, an array slot, a memory
read, a `Fml` the evaluation did not unfold).
-/
namespace Solidity

/-- `sol_export`: a leaf as a plain Lean goal.
Fails where a state read is left. -/
syntax (name := solExport) "sol_export" : tactic
namespace LeafExport
open Lean Meta Elab Tactic

/-- The evaluation: the leaf read in every typed state and evaluated
(`sol_close_eval`), each write named with its landed value, the landed
states opened (`sol_close_landed`).  The closer's later naming passes
(`sol_close_facts`, `sol_close_reads`) are not run: on a leaf of two or
more writes they alone exceed a declaration's heartbeats. -/
def evaluate : TacticM Unit := do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  if t.isAppOf ``Proves then evalTactic (← `(tactic| sol_leaf_keep))
  let t ← instantiateMVars (← getMainTarget)
  if t.isAppOf ``Fml.Valid then
    evalTactic (← `(tactic| (sol_close_unwrap_th; intro σ; sol_close_eval)))
  -- the landed states as binders (`CloseS.landedAll_def`), then introduced
  evalTactic (← `(tactic| all_goals (try sol_close_landed); all_goals try intros))

/-- Landed writes as equations, reads named. -/
def nameReads : TacticM Unit := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    for lem in [``rdU_of_find] do
      try
        let pf ← mkAppM lem #[d.toExpr]
        let ty ← inferType pf
        let g ← getMainGoal
        let (_, g) ← (← g.assert `hw ty pf).intro1P
        replaceMainGoal [g]
      catch _ => pure ()
  evalTactic (← `(tactic| (
    simp (config := { failIfUnchanged := false }) only
      [LeafExport.read_rdU] at *
    simp (config := { failIfUnchanged := false }) only
      [LeafExport.rdU_m1, LeafExport.rdU_m1v] at *)))

/-- In-range conversions read as integers (`uintOf_val_ite`): equations,
so nothing is lost. -/
def constants : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [LeafExport.uintOf_val_ite] at *))

/-- The export; the number of hypotheses that read the state and were
dropped (each one a fact the exported goal no longer has). -/
def run (strict : Bool) : TacticM Nat := do
  let saved ← saveState
  let mut out := #[]
  let mut dropped := 0
  for g in ← getGoals do
    setGoals [g]
    evaluate
    for g in ← getGoals do
      setGoals [g]
      nameReads
      constants
      dropped := dropped + (← generalizeState)
      if strict then
        if let some msg ← residual then
          saved.restore
          throwError "sol_export: {msg}"
      out := out ++ (← getGoals)
  setGoals out.toList
  return dropped

@[tactic solExport] def evalSolExport : Tactic := fun _ => discard <| run true
end LeafExport
end Solidity
