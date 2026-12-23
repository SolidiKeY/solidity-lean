import Solidity.Tools.Goal
import Solidity.Site.Playground

/-! H9363/Q-PG1: for every page request to `DirectRuntime` (shipped examples or edited source, for any pinned-soljson AST), every page verdict shown as proved or wrong is the runtime's verdict on its built obligation, true under its assumption record (`Sound`, `Covered`, `ValidA`/H9365).
A decided annotation-free `unrollLoops` retry holds for the original annotated obligation (`RetrySound`/H9363); every refuted row carries its counterexample (`Witnessed`). Outside `Admitted` (the shared decoder and intrinsic builder accept it, independently of runtime rows), show refusal, not a verdict:
a contract the decoder cannot read fails the whole request; every non-admitted entry has an `unsupported` or `skipped` row and is never dropped (`Refuses`). Page labels distinguish `unsupported` from all other statuses (`UnsupportedLabelled`/H9726); labels are distinct from verdicts. -/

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
