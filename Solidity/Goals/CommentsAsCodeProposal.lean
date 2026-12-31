import Solidity.Docs.CommentsAsCode

/-! Proposed statement for the unstated goal `commentsAsCode`; not bound to it.

`docLintClean` bounds committed counts of prose, `proseCalibratedRatioRuleSound` states laws of a
rule for such counts, `docHistoryPurged` refuses history lines in a committed corpus; none looks at
what a deleted comment said. This statement adds that every listed deleted sentence not marked an
aside carries a proof, and at least one does. It reads only the dispositions, never a sentence, so
it does not show that a fact was kept. Review judges that: whether the declaration named is the one
proved (`stated_by%` ensures it) and says all its sentence said, whether an aside states no fact,
and whether `rows` is complete. -/

namespace Solidity.Goals

def commentsAsCodeProposal : Prop :=
  Solidity.Docs.CommentsAsCode.check Solidity.Docs.CommentsAsCode.rows = true

end Solidity.Goals
