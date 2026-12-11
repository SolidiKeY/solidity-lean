import Solidity.Site.Playground.Compose

/-! # Checks for the composed playground goal

Controls for `Solidity.Site.Playground.Compose`: the theorem's type, and its axioms
pinned to the standard three. -/

namespace Solidity.Examples.Site.Playground.Compose

open Solidity.Site.Playground

example : Solidity.Site.Playground.RetryAgreeProof.ObligationsAgree → Solidity.Goals.playground :=
  playground_of_obligationsAgree

/--
info: 'Solidity.Site.Playground.playground_of_obligationsAgree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms playground_of_obligationsAgree

end Solidity.Examples.Site.Playground.Compose
