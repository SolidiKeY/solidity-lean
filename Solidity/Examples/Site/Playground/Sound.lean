import Solidity.Site.Playground.Sound
import Solidity.Examples.Site.PlaygroundDraft

/-! # Checks for the playground's `Sound` conjunct

`checkWithGoals_sound` applied to the playground's shipped `Identity` example
(`Examples.Site.PlaygroundDraft.identityRequest`, the source in
`site/examples.json`) and to the loop retry `QuantifiedDiamond.count`: what a
captured proved or wrong verdict gives, and actual runs showing that these
requests succeed with decided captures, so the theorem is not applied vacuously.
The runs are `#eval`s of the runtime; the theorem holds for every request. -/

namespace Solidity.Examples.Site.Playground.Sound

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Site.Playground.SoundProof Solidity.Examples.Site.PlaygroundDraft

/-- A capture shown as proved is valid under the runtime's assumption record. -/
theorem proved_holds {request rows : Json} {goals : Array RequestGoalCapture}
    (h : checkWithGoals request = .ok (rows, goals)) {g : RequestGoalCapture}
    (hg : g ∈ goals.toList) {r : Json} (hr : g.result = some r) (hp : shownOf r = .proved) :
    Holds g.formula := by
  have := checkWithGoals_sound request rows goals h g hg r hr
  rwa [hp] at this

/-- A capture shown as wrong is not valid under the runtime's assumption record. -/
theorem wrong_fails {request rows : Json} {goals : Array RequestGoalCapture}
    (h : checkWithGoals request = .ok (rows, goals)) {g : RequestGoalCapture}
    (hg : g ∈ goals.toList) {r : Json} (hr : g.result = some r) (hw : shownOf r = .wrong) :
    ¬ Holds g.formula := by
  have := checkWithGoals_sound request rows goals h g hg r hr
  rwa [hw] at this

/-- The shipped `Identity` request: every capture of its run is backed. -/
theorem identity_sound {request rows : Json} {goals : Array RequestGoalCapture}
    (_ : identityRequest = .ok request) (h : checkWithGoals request = .ok (rows, goals)) :
    Sound goals := checkWithGoals_sound request rows goals h

/-- The loop-retry request: the first evaluation and the retry are both backed. -/
theorem count_sound {request rows : Json} {goals : Array RequestGoalCapture}
    (_ : countRequest = .ok request) (h : checkWithGoals request = .ok (rows, goals)) :
    Sound goals := checkWithGoals_sound request rows goals h

/-- The shown verdict of every capture of a run, in order. -/
def captured (request : Except String Json) : Except String (List (String × Bool × Option Shown)) := do
  let (_, goals) ← checkWithGoals (← request)
  return goals.toList.map fun g => (g.functionName, g.retry, g.result.map shownOf)

/-! The `Identity` run succeeds and captures a proved verdict for `identity`
(`caller` is refused before any obligation is built, so it has no capture):
`identity_sound` constrains an actual verdict. The `count` run captures the
undecided first evaluation and the proved retry. -/

/-- info: Except.ok [("identity", false, some (Solidity.Site.PlaygroundDraft.Shown.proved))] -/
#guard_msgs in
#eval captured identityRequest

/--
info: Except.ok [("count", false, some (Solidity.Site.PlaygroundDraft.Shown.unknown)),
 ("count", true, some (Solidity.Site.PlaygroundDraft.Shown.proved))]
-/
#guard_msgs in
#eval captured countRequest

/-- info: 'Solidity.Site.Playground.SoundProof.checkWithGoals_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkWithGoals_sound

/-- info: 'Solidity.Examples.Site.Playground.Sound.proved_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved_holds

/-- info: 'Solidity.Examples.Site.Playground.Sound.wrong_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrong_fails

end Solidity.Examples.Site.Playground.Sound
