import Solidity.Calculus.PortedMemory
import Solidity.Calculus.DelabRules

/-!
# Printing the ported memory taclets

`PortedMemoryTaclet C k m s p` prints as the line that wrote it,
`dl[PortedMemoryTaclet C k]{ ⟨[ s; ]⟩ ⇝ p }`, by the rule table's printer (`tacletLine?`,
`Calculus/DelabRules.lean`), its side conditions and carried proofs out of sight as the table's are. -/

namespace Solidity.Delab

open Lean Meta PrettyPrinter Delaborator SubExpr
open Solidity (ppOn isEscape)

/-- `PortedMemoryTaclet C k m s p`: `dl[PortedMemoryTaclet C k]{ ⟨[ s; ]⟩ ⇝ p }`. -/
@[delab app.Solidity.PortedMemoryTaclet]
def delabPortedMemoryTaclet : Delab := do
  unless ← ppOn do failure
  let e ← getExpr
  guard (e.getAppNumArgs == 7)
  let m ← whnf (e.getArg! 2)
  let some (s, p) ← tacletLine? e (e.getArg! 5) (e.getArg! 6) m | failure
  if isEscape s then failure
  let args ← (List.range 2).toArray.mapM fun i => withNaryArg i delab
  let J ← `($(mkIdent (← unresolveNameGlobal ``PortedMemoryTaclet)) $args*)
  match_expr m with
  | Modality.box => `(dl[ $J ]{ [ $s:sol_stmt; ] ⇝ $p })
  | Modality.diamond => `(dl[ $J ]{ ⟨ $s:sol_stmt; ⟩ ⇝ $p })
  | _ => `(dl[ $J ]{ ⟨[ $s:sol_stmt; ]⟩ ⇝ $p })

/-- A ported taclet's type: its side conditions and carried proofs out of sight (`delabTacletSide`
does it for the table's judgements). -/
@[delab forallE]
def delabPortedMemoryTacletSide : Delab := do
  unless ← ppOn do failure
  let e ← getExpr
  unless e.getForallBody.isAppOf ``PortedMemoryTaclet do failure
  withTheReader SubExpr (fun s => { s with expr := Solidity.dropSide e })
    (Solidity.delabTacletBinders #[] #[])

end Solidity.Delab
