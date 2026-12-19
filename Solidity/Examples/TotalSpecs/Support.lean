import Solidity.Calculus.TotalSpec.Basic

/-!
# Reading a callee off a call

`call_part% i φ`: the `i`-th of the arguments (`0`), the return (`1`) and the
body (`2`) of the first call in the scoped formula `φ` (behind its `∀`s and
premises), as the call elaborates them, so a total specification
(`TotalSpec`) is stated of the body a call runs; `total_contract` and
`total_contract_box` apply the use rules (`TotalSpec/Use.lean`) to the call
at the head of a goal, as `core_contract` does for a box contract.
-/

namespace Solidity.Examples.TotalSpecs.Support

open Lean Elab Meta Term

elab "call_part% " i:num φ:term : term => do
  let mut e ← whnf (← elabTerm φ none)
  while e.isAppOf ``Fml.all || e.isAppOf ``Fml.imp do
    e ← whnf e.getAppArgs.back!
  unless e.isAppOf ``Fml.modal do throwError "call_part%: expected a modality"
  let mut p ← whnf e.getAppArgs[e.getAppArgs.size - 3]!
  while p.isAppOf ``Prog.cons do
    let s ← whnf p.getAppArgs[p.getAppArgs.size - 2]!
    if s.isAppOf ``Stmt.call then
      let as := s.getAppArgs
      return as[as.size - 3 + i.getNat]!
    p ← whnf p.getAppArgs.back!
  throwError "call_part%: expected a call"

open Tactic in
/-- The goal's context `H` up to its first modality (`Contract.peel`). -/
private def headContext : TacticM (TSyntax `term) := withMainContext do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let_expr Fml.Valid C φ := ty | throwError "total_contract: expected a goal `⊨ᶠ φ`, scoped"
  let nil := ctxE []
  let (H, _, _) ← Contract.peel C (mkApp2 (mkConst ``Hyps.nil) C nil) nil φ
  Term.exprToSyntax H

/-- `total_contract μ h`: the call at the head of the goal's diamond by the
callee's total specification `h` (`useTotalC`), the goals `pre` and `post`
left. -/
elab "total_contract " μ:term:max ppSpace h:term:max : tactic => do
  let H ← headContext
  Tactic.evalTactic (← `(tactic| refine useTotalC (H := $H) (μ := $μ) $h ?pre ?post (by rfl) (by rfl)))

/-- `total_contract_box μ h`: the same at the box (`useTotalBoxC`), whose
`pre` owes no `requires`. -/
elab "total_contract_box " μ:term:max ppSpace h:term:max : tactic => do
  let H ← headContext
  Tactic.evalTactic (← `(tactic| refine useTotalBoxC (H := $H) (μ := $μ) $h ?pre ?post (by rfl) (by rfl)))

end Solidity.Examples.TotalSpecs.Support
