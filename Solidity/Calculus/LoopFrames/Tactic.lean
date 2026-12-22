import Solidity.Calculus.FunContract
import Solidity.Calculus.LoopFrames.Kept

/-!
# `core_loop_frame F K`

A loop at the head of a goal `⊨ᶠ φ`, proved over the frame `F` with the fact
`K` kept (`loopFrameBox_kept`, `loopFrameDiamond_kept`): one goal is left, a
formula of the calculus, for `sol_symex` and `sol_close`.  That `F` covers the
body, that `F` leaves `K` alone and that `F` has no memory location are
computed (`rfl`); the tactic fails where one of them does not hold.

```
example : ⊨ᶠ dl!{ … → [ /// @custom:key invariant 0 <= i
                        while (i < n) { bank.balances[i] = 0; i = i + 1; } ] bank.total == t }
```
-/

namespace Solidity.LoopFrames

open Lean Elab Tactic Meta

/-- `core_loop_frame F K`: the loop at the head of the goal's modality by the
rule over the frame `F`, the fact `K` carried past the loop. -/
syntax "core_loop_frame " term:max ppSpace term:max : tactic

elab_rules : tactic
  | `(tactic| core_loop_frame $F $K) => withMainContext do
    let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
    let_expr Fml.Valid C φ := ty | throwError "core_loop_frame: expected a goal `⊨ᶠ φ`"
    let nil := ctxE []
    let (H, _, χ) ← Contract.peel C (mkApp2 (mkConst ``Hyps.nil) C nil) nil φ
    unless χ.isAppOf ``Fml.modal do
      throwError "core_loop_frame: no modality at the head of the formula{indentExpr χ}"
    let H ← Term.exprToSyntax H
    if χ.getAppArgs.any (·.isConstOf ``Modality.diamond) then
      evalTactic (← `(tactic| refine loopFrameDiamond_kept (H := $H) 1 $F $K ?_))
    else
      evalTactic (← `(tactic| refine loopFrameBox_kept (H := $H) 1 $F $K ?_))

end Solidity.LoopFrames
