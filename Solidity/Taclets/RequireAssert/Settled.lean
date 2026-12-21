import Solidity.Taclets.Common.Settled
import Solidity.Taclets.RequireAssert.Derived

/-!
# solkey's `taclets/RequireAssert.sol`, settled

Every obligation of `Solkey.Taclets.RequireAssert.problems` is derived
(`Derived.lean`), none refuted: the `RequireAssert` conjunct of
`Solidity.Goals.solkeyTacletsDerived` (`Solidity/Goals/SolkeyTaclets.lean`).
The theorems are chained in the order of `problems`, the source's.
-/

namespace Solidity.Taclets.RequireAssert

open Solidity

theorem settled : Settled Solkey.Taclets.RequireAssert.problems [] :=
  Settled.of_covered_nil <|
    .cons_derived Solkey.Taclets.RequireAssert.requireGuardBox.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.requireHoldsDiamond.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.requireTrueLiteral.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.requireFalseLiteral.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.testStorageComplexReceiverEmptyPush.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageFieldDecomposition.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageFieldDeepValue.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageIndexDecomposition.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageIndexRootArray.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageFieldDisjointFields.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageFieldDisjointRoots.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.memoryAssignForms.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.memoryDelete.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.storageAliasRebindOriginal.proved <|
    .cons_derived Solkey.Taclets.RequireAssert.testSimpleAssert.proved <|
    .nil

end Solidity.Taclets.RequireAssert

/--
info: 'Solidity.Taclets.RequireAssert.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.Taclets.RequireAssert.settled
