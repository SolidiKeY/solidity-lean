import Solidity.Tools.Goal
import Solidity.Site.Playground

/-! The `playground` plan goal (`pg-web-playground`), approved by H9363 (Q-PG1),
covers every request the page can send to `DirectRuntime`: shipped examples and
edited source, for any AST from the pinned soljson.

* Each verdict the page shows as proved or wrong is the runtime's verdict on its built obligation,
  true under its assumption record (`Sound`, `Covered`; `ValidA`, H9365).
* A decided annotation-free loop retry (`unrollLoops`) holds for the original
  annotated obligation (`RetrySound`, H9363); every refuted row carries its
  counterexample (`Witnessed`).
* Outside the supported fragment (`Admitted`, defined by the shared decoder and
  intrinsic builder independently of runtime rows), refuse rather than give a
  verdict: decoder failure rejects the whole request, and every non-admitted
  entry has an `unsupported` or `skipped` row, never dropped (`Refuses`).
* Page labels distinguish `unsupported` from every other status
  (`UnsupportedLabelled`, H9726); labels are distinct from verdicts. -/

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
