import Solidity.Tools.DirectRuntime

/-! # Draft statement for the web playground goal

Draft only: `Solidity.Goals.playground` stays `Unstated` until the user
approves this statement (plan step `pg-playground-statement-draft`).

The playground (`site/`, `site/runtime.txt`) sends the solc AST of the edited
source to the browser build of `Solidity.Tools.DirectRuntime.checkString`, which
runs `DirectRuntime.check`, and shows each returned row as `proved`, `wrong` or
`unknown` (`resultHtml` in `site/app.js`, re-exported by `site/playground.mjs`:
status `"proved"` is proved, `"refuted"` is wrong, every other status is
unknown). The compiler, the worker
and the page are JS that Lean cannot see, so the statement is about the Lean
run the page displays: for every request, `DirectRuntime.checkWithGoals` (which
returns exactly the rows of `check`, `checkWithGoals_forget`) retains each
obligation it decided, and

* `Sound`: each captured verdict is true of the captured intrinsic obligation
  (`proved` means `Fml.Valid`, `wrong` means `¬ Fml.Valid`, unknown claims
  nothing);
* `Covered`: each row the page shows as proved or wrong is backed by a captured
  goal of the same function and source identity with the same verdict.

Caveat: when the first evaluation is `pending` and the function has an
annotated loop, the shown row comes from the runtime's retry, whose captured
obligation is built from the body with loop annotations removed
(`unrollLoops`); this draft judges that verdict against the retry obligation,
not the annotated one.

The recorded Lean example pages (`site/examples.json` projects, recorded by
`scripts/site/export.mjs` from the language server) are not part of this draft:
they are frozen editor output, not a Lean run. -/

namespace Solidity.Site.PlaygroundDraft

open Lean Solidity Solidity.Tools.DirectRuntime

/-- The three verdicts the page shows. -/
inductive Shown where
  | proved
  | wrong
  | unknown
  deriving DecidableEq, Repr

/-- The page's status mapping (`resultHtml`), mirrored. -/
def shown (status : String) : Shown :=
  if status = "proved" then .proved else if status = "refuted" then .wrong else .unknown

/-- The verdict a result object shows; a missing or non-string status is unknown. -/
def shownOf (result : Json) : Shown :=
  match result.getObjValAs? String "status" with
  | .ok status => shown status
  | .error _ => .unknown

/-- What a shown verdict claims about an obligation. -/
def Claims {C : Contract} : Shown → Fml C [] → Prop
  | .proved, φ => Fml.Valid φ
  | .wrong, φ => ¬ Fml.Valid φ
  | .unknown, _ => True

/-- A captured goal is backed when the verdict of its actual result holds of
its actual obligation. Listing-only captures (`result = none`) claim nothing. -/
def Backed (g : RequestGoalCapture) : Prop :=
  ∀ r, g.result = some r → Claims (shownOf r) g.formula

/-- The rows of a report, as the page iterates them. -/
def rowsOf : Json → List Json
  | .arr rows => rows.toList
  | _ => []

/-- A captured goal answers a row: same function, same source identity, same verdict. -/
def Answers (g : RequestGoalCapture) (row : Json) : Prop :=
  row.getObjValAs? String "function" = .ok g.functionName ∧
  row.getObjValAs? Int "sourceId" = .ok g.sourceId ∧
  ∃ r, g.result = some r ∧ shownOf r = shownOf row

/-- Every captured verdict is true of its obligation. -/
def Sound (goals : Array RequestGoalCapture) : Prop := ∀ g ∈ goals.toList, Backed g

/-- Every decided row is answered by a captured goal. -/
def Covered (rows : Json) (goals : Array RequestGoalCapture) : Prop :=
  ∀ row ∈ rowsOf rows, shownOf row ≠ .unknown → ∃ g ∈ goals.toList, Answers g row

/-- One successful run satisfies the playground property. -/
def Faithful (rows : Json) (goals : Array RequestGoalCapture) : Prop :=
  Sound goals ∧ Covered rows goals

/-- **Draft goal.** Whatever request the page sends, every verdict it shows as
proved or wrong is the runtime's verdict on an obligation it built, and that
verdict is true of that obligation in the intrinsic semantics. -/
def statement : Prop :=
  ∀ (request rows : Json) (goals : Array RequestGoalCapture),
    checkWithGoals request = .ok (rows, goals) → Faithful rows goals

/-! ## Proved parts -/

theorem shown_proved : shown "proved" = .proved := rfl
theorem shown_refuted : shown "refuted" = .wrong := rfl

/-- Statuses other than `proved` and `refuted` (`pending`, `unsupported`,
`skipped`, `ready`, …) are shown as unknown and claim nothing. -/
theorem shown_other {s : String} (hp : s ≠ "proved") (hr : s ≠ "refuted") :
    shown s = .unknown := by
  simp only [shown, hp, hr, if_false]

theorem claims_unknown {C : Contract} (φ : Fml C []) : Claims .unknown φ := trivial

/-- A shown verdict never claims both validity and invalidity. -/
theorem claims_consistent {C : Contract} {φ : Fml C []} :
    ¬ (Claims .proved φ ∧ Claims .wrong φ) := fun ⟨h, h'⟩ => h' h

/-- Listing-only captures and undecided results are backed outright. -/
theorem backed_of_unknown (g : RequestGoalCapture)
    (h : ∀ r, g.result = some r → shownOf r = .unknown) : Backed g := by
  intro r hr
  rw [h r hr]
  exact trivial

/-- A run that decides nothing (every row and every captured result unknown,
e.g. a listing request or unsupported input) is faithful: the property only
constrains the verdicts the page shows as proved or wrong. -/
theorem faithful_of_undecided (rows : Json) (goals : Array RequestGoalCapture)
    (hg : ∀ g ∈ goals.toList, ∀ r, g.result = some r → shownOf r = .unknown)
    (hr : ∀ row ∈ rowsOf rows, shownOf row = .unknown) : Faithful rows goals :=
  ⟨fun g h => backed_of_unknown g (hg g h), fun row h hu => absurd (hr row h) hu⟩

end Solidity.Site.PlaygroundDraft
