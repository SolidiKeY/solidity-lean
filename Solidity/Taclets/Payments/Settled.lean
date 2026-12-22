import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Payments.Derived

/-!
# solkey's `taclets/Payments.sol`, settled

Every obligation of `Solkey.Taclets.Payments.problems` is derived
(`Derived.lean`), none refuted: the `Payments` conjunct of
`Solidity.Goals.solkeyTacletsDerived`, chained in the order of `problems`. `sendDiscardedResult` has no obligation: the import marks it
unsupported (`Solidity/Solkey/Taclets/Payments.lean`).
-/

namespace Solidity.Taclets.Payments

open Solidity

theorem settled : Settled Solkey.Taclets.Payments.problems [] :=
  Settled.of_covered_nil <|
    .cons_derived Solkey.Taclets.Payments.transferToOwner.proved <|
    .cons_derived Solkey.Taclets.Payments.transferUnfoldReceiver.proved <|
    .cons_derived Solkey.Taclets.Payments.transferUnfoldArgument.proved <|
    .cons_derived Solkey.Taclets.Payments.sendToOwner.proved <|
    .cons_derived Solkey.Taclets.Payments.sendUnfoldReceiver.proved <|
    .cons_derived Solkey.Taclets.Payments.sendUnfoldArgument.proved <|
    .cons_derived Solkey.Taclets.Payments.transferUnfundedKeepsStorage.proved <|
    .cons_derived Solkey.Taclets.Payments.sendFailureIsNoRevert.proved <|
    .cons_derived Solkey.Taclets.Payments.callFailureIsNoRevert.proved <|
    .cons_derived Solkey.Taclets.Payments.callUnfoldReceiver.proved <|
    .cons_derived Solkey.Taclets.Payments.unprovableValueCallKeepsStorage.proved <|
    .cons_derived Solkey.Taclets.Payments.callToSender.proved <|
    .cons_derived Solkey.Taclets.Payments.tryCallCatchKeepsState.proved <|
    .cons_derived Solkey.Taclets.Payments.tryCallBindsReturnAndPanicCode.proved <|
    .cons_derived Solkey.Taclets.Payments.tryCallUnmatchedFailureReverts.proved <|
    .cons_derived Solkey.Taclets.Payments.externalCallKeepsStorage.proved <|
    .nil

/--
info: 'Solidity.Taclets.Payments.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.Payments
