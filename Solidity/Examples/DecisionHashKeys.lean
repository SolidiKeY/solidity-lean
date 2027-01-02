import Solidity.Examples.DecisionHashCore

/-!
# Two kinds of hash as mapping keys

Public names remain in `Solidity.Examples.DecisionHashes` for existing consumers.
-/
namespace Solidity.Examples.DecisionHashes
open Solidity.Decide
set_option Elab.async false

/-! ### Two kinds as keys

Two mappings keyed by hashes of the strings, one by `keccak256`
(`mapping(string => uint)`), one by `sha256` (a `mapping(uint => uint)`
read at the hash).  The second kind's words key `shas` and are linked to
the first kind's (`Fml.tk`); the relabeling of each kind moves its root's
entries (`Fml.tk_complete`). -/

section TwoKeys

/-- info: ["proved", "refuted"] -/
#guard_msgs in #eval [twoKeys, twoKeysBad].map verdict

/-- info: [true, true] -/
#guard_msgs in #eval [twoKeys, twoKeysBad].map (fun φ => φ.hashCovered && φ.inTarget {})

/-- Both leaves in one kernel check, so the hashes of the string family they
share are computed once. -/
private theorem keys_coveredK2 : (twoKeys.coveredK2 .keccak .sha256 &&
    mixedKinds.coveredK2 .keccak .sha256) = true := by decide +kernel

/-- `Fml.hashCovered` by its `keccak256`, `sha256` way. -/
private theorem hashCovered_of_K2 {φ : Fml Names2 []} (hh : φ.hasHash = true)
    (hk : φ.coveredK2 .keccak .sha256 = true) : φ.hashCovered = true := by
  unfold Fml.hashCovered
  rw [hh, Bool.true_and]
  refine List.any_eq_true.mpr ⟨tryK2 .keccak .sha256 (by decide) (by decide), ?_, hk⟩
  unfold hashTries
  iterate 3 apply List.mem_cons_of_mem
  exact List.mem_cons_self

theorem twoKeys_covered : twoKeys.hashCovered = true :=
  hashCovered_of_K2 (by decide +kernel) (Bool.and_eq_true_iff.mp keys_coveredK2).1

/-- info: "proved" -/
#guard_msgs in #eval verdict mixedKinds

theorem mixedKinds_covered : mixedKinds.hashCovered = true :=
  hashCovered_of_K2 (by decide +kernel) (Bool.and_eq_true_iff.mp keys_coveredK2).2

end TwoKeys


end Solidity.Examples.DecisionHashes
