import Solidity.Goals.Playground
import Solidity.Site.Playground

/-! Pin for the plan goal `playground`, and controls for the candidate statements in
`Solidity.Site.Playground` (unbound: the goal stays unstated until one is approved). -/

namespace Solidity.Goals

/--
info: unstated Solidity.Goals.playground ← Solidity.Site.playground plan pg-web-playground
-/
#guard_msgs in
#roadmap_goal playground

open Lean Solidity.Site.Playground Solidity.Site.PlaygroundDraft

/-- The generated list is the whole picker list of `site/examples.json`. -/
example : examples.map (·.title) = ["Identity"] := by decide

/-- The runtime's statuses stay distinct. -/
example : (statusOf (Json.mkObj [("status", toJson "refuted")]) matches .refuted none) := by
  decide
example : (statusOf (Json.mkObj [("status", toJson "unsupported")]) matches .unsupported) := by
  decide
example : (statusOf (Json.mkObj [("status", toJson "pending")]) matches .undecided) := by
  decide

/-- A refused request shows no verdict; an unsupported row is shown as unknown. -/
example : pageVerdicts (.error "invalid function identity") = [] := pageVerdicts_error _
example : shownOf (Json.mkObj [("status", toJson "unsupported")]) = .unknown := shown_unsupported
example (request : Json) : Refuses request := refuses request

/-- A refuted row without a counterexample violates `Witnessed`. -/
example : ¬ Witnessed (Json.arr #[Json.mkObj [("status", toJson "refuted")]]) := fun h =>
  absurd (h _ (List.mem_singleton.mpr rfl) none rfl) (by decide)

/-- Both candidates are stated propositions (nonvacuity of the names). -/
example : candidateA = (Solidity.Site.PlaygroundDraft.statement ∧
    (∀ request rows, Solidity.Tools.DirectRuntime.check request = .ok rows → Witnessed rows) ∧
    ∀ request, Refuses request) := rfl
example : candidateB (fun _ => Json.null) = candidateB (fun _ => Json.null) := rfl

end Solidity.Goals
