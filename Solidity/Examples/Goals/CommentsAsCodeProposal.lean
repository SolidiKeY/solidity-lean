import Solidity.Goals.CommentsAsCodeProposal

/-! Controls for the proposed statement of `commentsAsCode`. The committed `rows` fail it: no
named theorem states the whole of nine sentences. The check reads only the dispositions, so an
accepted list says nothing about what its sentences mean. -/

namespace Solidity.Examples.Goals.CommentsAsCodeProposal

open Solidity.Docs.CommentsAsCode

private def clean : Row := ⟨`Solidity.Yul.LocalBoolInitialization,
  "The existing clean Boolean declaration has an exact Source projection.",
  stated_by% Solidity.Yul.LocalBoolInitialization.source_agrees⟩
private def outline : Row := ⟨`Solidity.Yul.RawCoherent, "An outline.", .aside .guidance⟩

-- A made-up claim about a declaration that does not exist.
private def missing : Row := ⟨`Solidity.Yul.RawCoherent, "Gone.", .absent `Solidity.Yul.gone⟩
-- A committed row: `capture_ofClean` states its capture half, nothing states the write half.
private def partly : Row := ⟨`Solidity.Yul.RawCoherent,
  "Source steps may retain actual already-clean results; assembly writes/capture remain unchanged.",
  .unbound⟩

example : check [clean, outline] = true := by decide
example : check [] = false := by decide
example : check [outline] = false := by decide
example : check [clean, missing] = false := by decide
example : rows.any (fun r => r.claim == partly.claim && r.disposition matches .unbound) = true := by
  decide
example : check [clean, partly] = false := by decide

/--
error: Unknown constant `Solidity.Yul.gone`
---
error: Unknown identifier `Solidity.Yul.gone`
-/
#guard_msgs in
example : Disposition := stated_by% Solidity.Yul.gone

-- A definition whose value is no proof is refused; one whose value is a proof is accepted.
/--
error: Application type mismatch: The argument
  @Yul.RawCoherent.coherent
has type
  {ctx : Source.Ctx} → Yul.RawFrame.State ctx → Bool
of sort `Type` but is expected to have type
  ?m.1
of sort `Prop` in the application
  Disposition.stated `Solidity.Yul.RawCoherent.coherent ?m.1 @Yul.RawCoherent.coherent
-/
#guard_msgs in
example : Disposition := stated_by% Solidity.Yul.RawCoherent.coherent
private def proofValued : True := trivial
example : Disposition := stated_by% proofValued

-- The committed rows: 5 stated, 1 aside, 9 unbound; refused until those 9 are bound.
#guard rows.length = 15
#guard (rows.filter Row.isStated).length = 5
#guard (rows.filter Row.isAside).length = 1
#guard (rows.filter (·.disposition matches .unbound)).length = 9
example : ¬ Solidity.Goals.commentsAsCodeProposal := by
  unfold Solidity.Goals.commentsAsCodeProposal; decide
-- Accepted once the unbound rows are dropped: the check cannot tell that sentences are missing.
example : check (rows.filter fun r => !(r.disposition matches .unbound)) = true := by decide

-- The axioms of the statement include those of every counterpart's proof.
/-- info: 'Solidity.Goals.commentsAsCodeProposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Goals.commentsAsCodeProposal

/-- info: 'Solidity.Docs.CommentsAsCode.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_iff

end Solidity.Examples.Goals.CommentsAsCodeProposal
