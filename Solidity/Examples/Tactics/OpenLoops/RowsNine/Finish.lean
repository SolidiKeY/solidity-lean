import Solidity.Examples.Tactics.OpenLoops.RowsNine.Stage3

/-! # Close the remaining nine-row walk after the third checkpoint.

The rest of the walk is four 128-step chunks. The first three run as the
checkpoints run theirs (`Checkpoint.walkPrefix`). The fourth ends the walk:
its last step closes the final modal-free leaf inside the chunk, so the chunk
leaves no goal. `Seq.chunk` would first replay that chunk in compiled code
only to learn that its leaf list is empty, which costs as much as the kernel
check that follows. Here the kernel alone checks that the chunk leaves no
leaf (`Proves.of_cutWithin` with `[]`); compiled code only ever proposed a
chunk's leaves, so no check is dropped. A change to the walk's shape fails
here loudly rather than leaving a goal. -/
namespace Solidity.Examples.Tactics.OpenLoops.RowsNine.Finish
open Lean Meta Elab Tactic

/-- The chunk of `steps` steps from the sequent `g` that ends the walk, checked
by the kernel alone: `cutWithin steps R H φ = some []`. A chunk that leaves a
leaf, or has a step with no rule, is rejected. -/
def closingChunk (g : MVarId) (steps : Nat) : MetaM Unit := do
  let some (C, R, Γ, H, φ) ← Seq.sequent? g | throwError "expected a closed sequent"
  let leafTy := mkApp (mkConst ``Seq.SLeaf) C
  let lsTy := mkApp (mkConst ``List [0]) leafTy
  let resTy := mkApp (mkConst ``Option [0]) lsTy
  let nil := mkApp (mkConst ``List.nil [0]) leafTy
  let target := mkApp2 (mkConst ``Option.some [0]) lsTy nil
  let h ← try
      Derive.kernelLemma (mkApp3 (mkConst ``Eq [1]) resTy
        (mkAppN (mkConst ``Seq.cutWithin) #[C, toExpr steps, R, Γ, H, φ]) target)
        (mkApp2 (mkConst ``Eq.refl [1]) resTy target)
    catch e => throwError "the closing chunk does not end the walk:{indentD e.toMessageData}"
  g.assign (mkAppN (mkConst ``Proves.of_cutWithin)
    #[C, toExpr steps, R, Γ, H, φ, nil, h, mkApp2 (mkConst ``Seq.SLeaf.nil) C R])

/-- Resume after the three checkpoints: three walk iterations, then the
closing chunk, each under a fresh heartbeat scope; four of the
`Seq.chunkFuel - 12` iterations `rows_nine_finish` allows. -/
elab "rows_nine_finish_closing" : tactic => Seq.withChunkDepth do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).erase g
  let next ← withCurrHeartbeats do
    let next ← mkFreshExprSyntheticOpaqueMVar (← whnf (← g.getType))
    g.assign next
    pure next.mvarId!
  let [last] ← Checkpoint.walkPrefix next 3
    | throwError "expected one obligation before the closing chunk"
  withCurrHeartbeats <| closingChunk last 128
  setGoals rest

/-- The remaining obligation of the original nine-row binomial walk. -/
theorem finish : Stage3.stage3Goal := by
  rows_nine_finish_closing

end Solidity.Examples.Tactics.OpenLoops.RowsNine.Finish
