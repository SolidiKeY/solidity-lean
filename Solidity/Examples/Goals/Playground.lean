import Solidity.Goals.Playground
import Solidity.Site.Playground

/-! Pin for the plan goal `playground` (open: stated, not proved), and controls for
the definitions it is stated with (`Solidity.Site.Playground`). -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.playground ← Solidity.Site.playground plan pg-web-playground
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

/-- The page's labels today (mirror of `resultHtml`). -/
example : (pageLabel "proved", pageLabel "refuted", pageLabel "unsupported") =
    ("proved", "wrong", "unknown") := by decide

/-- The current page does not meet `UnsupportedLabelled` (H9726): `unsupported`
and `pending` share the label `unknown`. This pins the reported site mismatch. -/
example : ¬ UnsupportedLabelled := fun h => h "pending" (by decide) (by decide)

/-- The refusal conjunct of the goal is proved; the rest stays open. -/
example : ∀ request, Refuses request := refuses

end Solidity.Goals
