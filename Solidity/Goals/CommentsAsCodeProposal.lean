import Solidity.Docs.CommentsAsCode

/-! Proposal beside the unstated `commentsAsCode` goal.

`docLintClean` checks committed prose counts, `docHistoryPurged` rejects history lines in its
corpus, and the calibrated prose policy bounds quantities of prose by area.
This proposal tracks which deleted factual sentences now have checked declarations.
The check requires a proof for every listed sentence outside the marked asides and at least one
proved row. `stated_by%` supplies the named declaration's proof for the committed bindings.
Review determines whether each proof states the whole sentence, whether each aside is
nonfactual, and whether the list covers the selected history. -/

namespace Solidity.Goals

def commentsAsCodeProposal : Prop :=
  Solidity.Docs.CommentsAsCode.check Solidity.Docs.CommentsAsCode.rows = true

end Solidity.Goals
