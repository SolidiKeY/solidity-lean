import Solidity.Goals.CommentsAsCodeProposal

/-! Controls for the proposed statement of `commentsAsCode`. The committed `rows` fail it: for four
sentences the repository has at most an anonymous `example`, which no row can name. -/

namespace Solidity.Examples.Goals.CommentsAsCodeProposal

open Solidity.Docs.CommentsAsCode

private def clean : Row := ⟨`Solidity.Yul.LocalBoolInitialization,
  "The existing clean Boolean declaration has an exact Source projection.",
  stated_by% Solidity.Yul.LocalBoolInitialization.project_finish_ofClean⟩
private def outline : Row := ⟨`Solidity.Yul.RawCoherent, "An outline.", .aside .guidance⟩

example : check [clean, outline] = true := by decide
example : check [] = false := by decide
example : check [outline] = false := by decide
-- A declaration missing at head, and a claim with no checked counterpart.
example : check [clean, { clean with disposition := .absent `Solidity.Yul.gone }] = false := by decide
example : check [clean, { clean with disposition := .unbound }] = false := by decide

/--
error: Unknown constant `Solidity.Yul.gone`
---
error: Unknown identifier `Solidity.Yul.gone`
-/
#guard_msgs in
example : Disposition := stated_by% Solidity.Yul.gone

-- A definition is no counterpart: its value proves nothing.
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

-- The committed rows: 6 stated, 5 asides, 4 unbound; refused until those 4 are bound.
#guard rows.length = 15
#guard (rows.filter Row.isStated).length = 6
#guard (rows.filter Row.isAside).length = 5
#guard (rows.filter (·.disposition matches .unbound)).length = 4
example : ¬ Solidity.Goals.commentsAsCodeProposal := by
  unfold Solidity.Goals.commentsAsCodeProposal; decide
example : check (rows.filter fun r => !(r.disposition matches .unbound)) = true := by decide

-- The axioms of the statement include those of every counterpart's proof.
/-- info: 'Solidity.Goals.commentsAsCodeProposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Goals.commentsAsCodeProposal

/-- info: 'Solidity.Docs.CommentsAsCode.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_iff

end Solidity.Examples.Goals.CommentsAsCodeProposal
