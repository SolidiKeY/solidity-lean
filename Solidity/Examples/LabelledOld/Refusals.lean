import Solidity.Calculus.LabelledOld.Paths
import Solidity.Examples.LabelledOld.Meaning

/-!
# Reads the rules refuse

A read of a label some path misses has no obligation, whatever is required;
the refusal names the label.
-/

namespace Solidity.Examples.LabelledOld

open Solidity.LabelledOld

/-- The read after one branch has no obligation, by its paths. -/
theorem oneBranch_refused (req : Fml StandardExample []) :
    ∃ r, oneBranch.obligation req (.now .tt) = .error r :=
  Labelled.obligation_refused oneBranch_misses req

/-- The read after the loop has no obligation, by its paths. -/
theorem afterLoop_refused (req : Fml StandardExample []) :
    ∃ r, afterLoop.obligation req (.now .tt) = .error r :=
  Labelled.obligation_refused afterLoop_misses req

example : oneBranch.obligation .tt (.now .tt) = .error (.outOfScope (.named "here")) := rfl
example : afterLoop.obligation .tt (.now .tt) = .error (.outOfScope (.named "here")) := rfl

/-- The read where the label is has one. -/
example : ∃ φ, insideBranch.obligation .tt (.now .tt) = .ok φ := ⟨_, rfl⟩

/-- `if (total < age) { label here; } else { label here; } assert total == \old@here(total);`:
refused, as in Dafny: a label's scope ends with its block, though both paths have one. -/
def bothBranches : Labelled StandardExample [] [] :=
  .ite someTest (.label "here" .nil) (.label "here" .nil) (.assert sameSince .nil)

example : bothBranches.obligation .tt (.now .tt) = .error (.outOfScope (.named "here")) := rfl

/-- `label here; label here;` -/
def twice : Labelled StandardExample [] [] := .label "here" (.label "here" .nil)

example : twice.obligation .tt (.now .tt) = .error (.redeclared "here") := rfl

end Solidity.Examples.LabelledOld
