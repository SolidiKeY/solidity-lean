import Solidity.Tools.Goal
import Solidity.Site.Playground

/-! The plan goal `playground` (`pg-web-playground`), one module per goal.

Statement approved by decision H9363 (answer to Q-PG1): for every request the page
can send to `DirectRuntime` (so for every shipped example and every edited
source, whatever AST the pinned soljson gives it):

* every verdict the page shows as proved or wrong is the runtime's verdict on an
  obligation it built and is true of that obligation under the runtime's
  assumption record (`Sound`, `Covered`; `ValidA`, H9365);
* a decided verdict of the annotation-free loop retry (`unrollLoops`) also holds
  of the original annotated obligation (`RetrySound`, H9363);
* every row the runtime marks refuted carries its counterexample (`Witnessed`);
* input outside the supported fragment (`Admitted`: what the shared decoder and
  the intrinsic builder accept, defined without the runtime's rows) shows a
  refusal, not a verdict: a contract the decoder does not read fails the whole
  request, and every non-admitted entry gets a row (not dropped) whose status is
  `unsupported` or `skipped` (`Refuses`);
* the page labels `unsupported` rows distinctly from every other status
  (`UnsupportedLabelled`, decision H9726). The current page does not: it shows
  them as unknown, like pending ones; the site's owner makes that change. -/

namespace Solidity.Goals

open Lean Solidity.Goal Solidity.Tools.DirectRuntime
open Solidity.Site.PlaygroundDraft Solidity.Site.Playground

@[goal Solidity.Site.playground "pg-web-playground"]
def playground : Prop :=
  (∀ (request rows : Json) (goals : Array RequestGoalCapture),
    checkWithGoals request = .ok (rows, goals) →
      Sound goals ∧ Covered rows goals ∧ RetrySound goals) ∧
  (∀ request rows, Solidity.Tools.DirectRuntime.check request = .ok rows → Witnessed rows) ∧
  (∀ request, Refuses request) ∧
  UnsupportedLabelled

end Solidity.Goals
