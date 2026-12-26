import Solidity.Docs.CommentsAsCode

/-! Proposed statement for the unstated goal `commentsAsCode`; not bound to it.

`docLintClean` and `proseCalibrated` concern how much prose there is, `docHistoryPurged` process
history under `docs/`; deleting a true comment breaks none of them. This statement adds that a
deleted fact about the code is not lost: every listed sentence that is no aside is bound to a
proved theorem. Review still judges whether a theorem says what its sentence said, whether an
aside is one, and whether `rows` is complete. -/

namespace Solidity.Goals

def commentsAsCodeProposal : Prop :=
  Solidity.Docs.CommentsAsCode.check Solidity.Docs.CommentsAsCode.rows = true

end Solidity.Goals
