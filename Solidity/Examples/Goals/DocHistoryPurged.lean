import Solidity.Goals.DocHistoryPurged

/-! Pin for the plan goal `docHistoryPurged`. -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.docHistoryPurged ← Solidity.Docs.history_purged plan g3-history-purge-docs
-/
#guard_msgs in
#roadmap_goal docHistoryPurged

open Solidity.Docs

example : historyFree [⟨"docs/x.md", ["Landed under " ++ "H" ++ "159 with the rest."]⟩] = false := by
  decide

example : historyFree [⟨"docs/x.md", ["The rule closes its premise by SHA256 of erc20-token."]⟩] = true := by
  decide

example : historyFree [⟨"docs/x.md", ["Step `g3-history-purge-docs` owns this."]⟩] = false := by
  decide

example : historyFree [⟨"docs/x.md", ["It was merged on 2026-10-29."]⟩] = false := by
  decide

example : historyFree [⟨"docs/x.md", ["The 2026-10-29 snapshot pins the corpus."]⟩] = true := by
  decide

example : historyFree [⟨"docs/x.md", ["Merged 2026-10-29."]⟩] = false := by
  decide

example : historyFree [⟨"docs/x.md", ["v2026-10-29 was the tag."]⟩] = true := by
  decide

#guard HistoryPurged.corpus.all fun f => f.lines.all HistoryPurged.historyLine

end Solidity.Goals
