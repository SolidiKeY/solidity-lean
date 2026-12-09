import Solidity.Tools.DirectRuntime
import Solidity.Calculus.Assumptions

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
  under the runtime's assumption record (`proved` means `ValidA` at the
  invariant `⊤` and the solc runner's defaults, no callback on `transfer`/`send`
  and the contract's evaluation order; `wrong` means its negation; unknown
  claims nothing). The page's claim is therefore conditional on that record
  (user decision H9365);
* `Covered`: each row the page shows as proved or wrong is backed by a captured
  goal of the same function and source identity with the same verdict.

* `RetrySound`: when the first evaluation is `pending` and the function has an
  annotated loop, the shown row comes from the runtime's retry, whose captured
  obligation is built from the body with loop annotations removed
  (`unrollLoops`). A decided retry verdict must also hold of the original
  annotated obligation, captured in the same run (user decision H9363).
  Annotations choose proof rules and do not change execution
  (`Stmt.run_loop`), so this is expected to hold; it is not proved here.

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

/-- The runtime's assumption record for a contract: the solc runner's defaults
(no callback on `transfer`/`send`, solc tail), at the contract's evaluation order. -/
def assumptionsOf (C : Contract) : Assumptions :=
  { order := if OrderReading.legacy.matches C.evalOrder then .legacy else .viaIR }

/-- Validity as the runtime decides it: `ValidA` at the invariant `⊤` under
`assumptionsOf C`. -/
def Holds {C : Contract} (φ : Fml C []) : Prop := ValidA Invariant.top (assumptionsOf C) φ

/-- What a shown verdict claims about an obligation. -/
def Claims {C : Contract} : Shown → Fml C [] → Prop
  | .proved, φ => Holds φ
  | .wrong, φ => ¬ Holds φ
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

/-- `g0` is the first evaluation that caused the retry `g`: not itself a
retry, same function and source identity, and its result is the retry's prior
result. -/
def Origin (g g0 : RequestGoalCapture) : Prop :=
  g0.retry = false ∧ g0.functionName = g.functionName ∧ g0.sourceId = g.sourceId ∧
  g.priorResult = g0.result

/-- A decided retry verdict also holds of its original annotated obligation. -/
def RetryBacked (goals : Array RequestGoalCapture) (g : RequestGoalCapture) : Prop :=
  g.retry = true → ∀ r, g.result = some r → shownOf r ≠ .unknown →
    ∃ g0 ∈ goals.toList, Origin g g0 ∧ Claims (shownOf r) g0.formula

/-- Every decided retry verdict holds of the original obligation. -/
def RetrySound (goals : Array RequestGoalCapture) : Prop :=
  ∀ g ∈ goals.toList, RetryBacked goals g

/-- One successful run satisfies the playground property. -/
def Faithful (rows : Json) (goals : Array RequestGoalCapture) : Prop :=
  Sound goals ∧ Covered rows goals ∧ RetrySound goals

/-- **Draft goal.** Whatever request the page sends, every verdict it shows as
proved or wrong is the runtime's verdict on an obligation it built, and that
verdict is true of that obligation in the intrinsic semantics under the
runtime's assumption record, and of the annotated obligation for a loop retry. -/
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
  ⟨fun g h => backed_of_unknown g (hg g h), fun row h hu => absurd (hr row h) hu,
    fun g h _ r hres hu => absurd (hg g h r hres) hu⟩

/-- A first evaluation imposes nothing on retries. -/
theorem retryBacked_of_initial (goals : Array RequestGoalCapture) (g : RequestGoalCapture)
    (h : g.retry = false) : RetryBacked goals g := fun hr => absurd (h.symm.trans hr) (by decide)

/-- A decided retry verdict whose first evaluation is missing from the run is
refused. -/
theorem retry_unanchored {goals : Array RequestGoalCapture} {g : RequestGoalCapture} {r : Json}
    (hg : g ∈ goals.toList) (hretry : g.retry = true) (hres : g.result = some r)
    (hd : shownOf r ≠ .unknown) (hno : ∀ g0 ∈ goals.toList, ¬ Origin g g0) :
    ¬ RetrySound goals := fun h =>
  let ⟨g0, hm, ho, _⟩ := h g hg hretry r hres hd
  hno g0 hm ho

end Solidity.Site.PlaygroundDraft
