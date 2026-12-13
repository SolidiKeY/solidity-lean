import Solidity.Tools.Goal
import Solidity.Docs.HistoryPurged.Corpus

/-! The plan goal `docHistoryPurged` (`g3-history-purge-docs`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Docs.history_purged "g3-history-purge-docs"]
def docHistoryPurged : Prop := Solidity.Docs.historyFree Solidity.Docs.HistoryPurged.corpus = true

end Solidity.Goals
