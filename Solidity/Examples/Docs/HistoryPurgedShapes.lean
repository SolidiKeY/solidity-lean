import Solidity.Docs.HistoryPurged

/-!
Regression cases for `historyLine` on each identifier shape in
`Solidity/Docs/HistoryPurged/Corpus.lean`. Every shape has a line that is
flagged and a reworded line that is not, so a purge that only rewords a token
shows up here.
-/

namespace Solidity.Examples.Docs.HistoryPurgedShapes

open Solidity.Docs.HistoryPurged

-- Process ids H<n> with 1 to 5 digits.
#guard historyLine "427: H1"
#guard historyLine "1: H68 H68"
#guard historyLine "15: H232"
#guard historyLine "see H4692"
#guard historyLine "see H12345."
#guard !historyLine "427: Hint"
#guard !historyLine "1: the 68th line"
#guard !historyLine "15: xH232"
#guard !historyLine "see H4692x"
#guard !historyLine "see H-12345"

-- Process ids G<n>.
#guard historyLine "32: G00"
#guard historyLine "102: G04 G28"
#guard !historyLine "32: Goo"
#guard !historyLine "102: G04a"

-- Escaped forms as written in the corpus (`\x48` = H, `\x47` = G, `\x61` = a).
#guard historyLine "1: \x4868 \x4868"
#guard historyLine "278: \x4718 \x4824"
#guard historyLine "238: \x4707 g07-\x61xiom-pins"
#guard !historyLine "1: \x48ello"
#guard !historyLine "278: \x47o"

-- Step slugs with digits and hyphens.
#guard historyLine "sf4-fix-entry-worlds"
#guard historyLine "23: g07-\x61xiom-pins (plain spelling)"
#guard historyLine "23: g07-\x61xiom-pins"
#guard historyLine "h28-non-vacuity"
#guard historyLine "260: h55-yul-artifact"
#guard historyLine "10: e1-loops"
#guard historyLine "466: e3-prime e3-double-prime"
#guard historyLine "115: x1e-classify-rest"
#guard historyLine "1243: cf1-abi-entry-fixtures"
#guard historyLine "4: p16-generator"
#guard !historyLine "sf-fix-entry-worlds"
#guard !historyLine "23: g07\x61xiompins"
#guard !historyLine "23: the \x61xiom pins"
#guard !historyLine "h282-non-vacuity"
#guard !historyLine "260: yul-artifact"
#guard !historyLine "10: e1loops"
#guard !historyLine "466: e3-Prime"
#guard !historyLine "115: and1-classify-rest"
#guard !historyLine "1243: abcd1-abi-entry-fixtures"
#guard !historyLine "4: p16-"

-- Dated landed/merged/was lines.
#guard historyLine "2026-12-14: landed"
#guard historyLine "Merged on 2026-01-02."
#guard historyLine "the gate was red until 2025-07-31"
#guard !historyLine "2026-12-14: shipped"
#guard !historyLine "landed without a date"
#guard !historyLine "merged 2026-1-02"
#guard !historyLine "it wasn't red on 2025-07-31x"

end Solidity.Examples.Docs.HistoryPurgedShapes
