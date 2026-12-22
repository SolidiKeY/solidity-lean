import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Modifiers.Derived

/-!
# solkey's `taclets/Modifiers.sol`, settled

Every obligation of `Solkey.Taclets.Modifiers.problems` is derived
(`Derived.lean`), none refuted: the `Modifiers` conjunct of
`Solidity.Goals.solkeyTacletsDerived`, chained in the order of `problems`.
-/

namespace Solidity.Taclets.Modifiers

open Solidity

theorem settled : Settled Solkey.Taclets.Modifiers.problems [] :=
  Settled.of_covered_nil <|
    .cons_derived Solkey.Taclets.Modifiers.modifierCallsInternalFunction.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierLocalsArePerApplication.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierRepeatedReturnAndLocals.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierReentersArguments.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierSkippedPlaceholder.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierTakenPlaceholder.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierReturnResumesOuterSuffix.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierLoopBodyReturnStaysInFrame.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierWhileJumps.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierDoWhileJumps.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierArgument.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierResumesAfterReturn.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierFirstListedOutermost.proved <|
    .cons_derived Solkey.Taclets.Modifiers.modifierOnObligation.proved <|
    .nil

/--
info: 'Solidity.Taclets.Modifiers.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.Modifiers
