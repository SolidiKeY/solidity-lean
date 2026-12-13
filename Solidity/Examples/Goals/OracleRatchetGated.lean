import Solidity.Goals.OracleRatchetGated

/-! Pin and acceptance checks for the plan goal `oracleRatchetGated`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.oracleRatchetGated ← Solidity.Goals.oracleRatchetGated_holds plan or1-oracle-ratchet
-/
#guard_msgs in
#roadmap_goal oracleRatchetGated

-- `proved` above already excludes `sorry` and axioms beyond propext, Classical.choice, Quot.sound.

open OracleRatchet

private def known : Pin := .knownMismatch "arithmetic-3fab.json" "o1"
private def manifest : List Case := [⟨"f", known⟩, ⟨"s", .agree⟩]

-- Every recorded case has its pinned verdict; unrecorded cases may agree or be blocked.
#guard gate manifest [⟨"f", .mismatch "o1"⟩, ⟨"s", .agree⟩]
#guard gate manifest [⟨"s", .agree⟩, ⟨"f", .mismatch "o1"⟩, ⟨"n", .agree⟩, ⟨"b", .blocked "r"⟩]
-- A new mismatch fails.
#guard !gate manifest [⟨"f", .mismatch "o1"⟩, ⟨"s", .agree⟩, ⟨"n", .mismatch "o2"⟩]
-- A known mismatch whose outcome changed fails.
#guard !gate manifest [⟨"f", .mismatch "o2"⟩, ⟨"s", .agree⟩]
-- A regression of an agreeing case fails, also to blocked.
#guard !gate manifest [⟨"f", .mismatch "o1"⟩, ⟨"s", .mismatch "o3"⟩]
#guard !gate manifest [⟨"f", .mismatch "o1"⟩, ⟨"s", .blocked "timeout"⟩]
-- A fixed known mismatch fails until the baseline is improved with it.
#guard !gate manifest [⟨"f", .agree⟩, ⟨"s", .agree⟩]
-- A missing case or a duplicate row fails.
#guard !gate manifest [⟨"s", .agree⟩]
#guard !gate manifest [⟨"f", .mismatch "o1"⟩, ⟨"s", .agree⟩, ⟨"s", .mismatch "o3"⟩]
#guard !gate [⟨"s", .agree⟩, ⟨"s", .agree⟩] [⟨"s", .agree⟩]

-- Updates may fix known mismatches and add agreements, nothing else.
#guard improves manifest [⟨"f", .agree⟩, ⟨"s", .agree⟩]
#guard improves manifest (manifest ++ [⟨"n", .agree⟩])
#guard !improves manifest [⟨"f", known⟩, ⟨"s", .knownMismatch "x" "o3"⟩]
#guard !improves manifest (manifest ++ [⟨"n", .knownMismatch "y" "o4"⟩])
#guard !improves manifest [⟨"f", .knownMismatch "arithmetic-3fab.json" "o9"⟩, ⟨"s", .agree⟩]
#guard !improves manifest [⟨"s", .agree⟩]

-- The linear uniqueness check and the pinned run used for the recorded snapshot.
#guard ascending ["a", "b", "c"]
#guard !ascending ["a", "c", "b"]
#guard !ascending ["a", "a"]
#guard gate manifest.reverse (pinnedRun manifest.reverse)
#guard committedManifest.length == recordedObservations.length

end Solidity.Goals
