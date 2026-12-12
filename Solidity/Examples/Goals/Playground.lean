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

/-- A rejecting row shows no verdict; a proved row does not reject, so `Refuses`
is not met by a runtime that answers non-admitted entries with verdicts. -/
example : Rejects (Json.mkObj [("status", toJson "skipped")]) := .inr rfl
example : ¬ Rejects (Json.mkObj [("status", toJson "proved")]) := by
  intro h
  rcases h with h | h <;> exact absurd (congrArg Except.toOption h) (by decide)
example {row : Json} (h : Rejects row) : shownOf row = .unknown := rejects_unknown h
example {row : Json} (h : statusOf row matches .unsupported) : shownOf row = .unknown :=
  unsupported_unknown h
example {request source rows member row : Json} (h : Refuses request)
    (hs : request.getObjVal? "contract" = .ok source)
    (hc : Solidity.Tools.DirectRuntime.check request = .ok rows)
    (hm : member ∈ entries source) (hn : ¬ Admitted source member) (hr : row ∈ rowsOf rows)
    (hi : row.getObjVal? "sourceId" = member.getObjVal? "id") : shownOf row = .unknown :=
  refuses_no_verdict h hs hc hm hn hr hi

/-- A refuted row without a counterexample violates `Witnessed`. -/
example : ¬ Witnessed (Json.arr #[Json.mkObj [("status", toJson "refuted")]]) := fun h =>
  absurd (h _ (List.mem_singleton.mpr rfl) none rfl) (by decide)

/-- The page's labels (mirror of `resultHtml`). -/
example : (pageLabel "proved", pageLabel "refuted", pageLabel "unsupported",
    pageLabel "pending") = ("proved", "wrong", "unsupported", "unknown") := by decide

/-- `unsupported` has its own label, apart from `pending`, `proved` and `refuted` (H9726). -/
example : pageLabel "unsupported" ≠ pageLabel "pending" ∧
    pageLabel "unsupported" ≠ pageLabel "proved" ∧
    pageLabel "unsupported" ≠ pageLabel "refuted" := by decide

example : UnsupportedLabelled := Solidity.Site.Playground.unsupported_labelled

end Solidity.Goals
