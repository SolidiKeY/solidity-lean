import Solidity.Semantics.Surface.LowerCorrect.Straight
import Solidity.Semantics.Surface.LowerCorrect.Sequence
import Solidity.Semantics.Surface.LowerCorrect.For
import Solidity.Semantics.Surface.LowerCorrect.DoWhile
import Lean.Elab.Print

namespace Solidity

/-- Whenever loop lowering succeeds, it preserves the run of the typed surface program. -/
theorem XProg.lowerLoops_correct : LowerLoopsCorrect :=
  XLower.lowerLoopsCorrect_of_cases fun C =>
    ⟨XLower.stmtCases C, XLower.seqCases C, XLower.forCase, XLower.doWhileCase C⟩

end Solidity

section
open Lean Elab Command

-- Record the same fresh scan used by the literal axiom pin below. The goal
-- reader checks ownership and decodes the data directly from the kernel term.
private def recordLoopProofAxioms : CommandElab := fun stx => withRef stx[0] do
  -- Lean.Parser.Command.printAxioms has two tokens followed by its identifier.
  let id := stx[2]
  unless id.isIdent do throwUnsupportedSyntax
  let proof ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some (.thmInfo _) := env.checked.get.find? proof
    | throwError "expected a checked theorem for {proof}"
  if env.isImportedConst proof then
    throwError "axiom record must be made in the defining module of {proof}"
  let axioms ← collectAxioms proof
  let record := Name.num (proof ++ `roadmapAxioms) 0
  liftCoreM <| addDecl <| .defnDecl <| mkDefinitionValEx record []
    (toTypeExpr (List Name)) (toExpr axioms.toList) .opaque .safe [record]
  if axioms.isEmpty then
    logInfo m!"'{proof}' does not depend on any axioms"
  else
    logInfo m!"'{proof}' depends on axioms: {axioms.qsort Name.lt |>.toList}"

attribute [local command_elab Lean.Parser.Command.printAxioms] recordLoopProofAxioms

/-- info: 'Solidity.XProg.lowerLoops_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.lowerLoops_correct
end
