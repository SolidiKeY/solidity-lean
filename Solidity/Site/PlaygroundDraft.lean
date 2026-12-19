import Solidity.Tools.DirectRuntime
import Solidity.Calculus.Assumptions

namespace Solidity.Site.PlaygroundDraft

open Lean Solidity Solidity.Tools.DirectRuntime

inductive Shown where
  | proved
  | wrong
  | unknown
  deriving DecidableEq, Repr

def shown (status : String) : Shown :=
  if status = "proved" then .proved else if status = "refuted" then .wrong else .unknown

def shownOf (result : Json) : Shown :=
  match result.getObjValAs? String "status" with
  | .ok status => shown status
  | .error _ => .unknown

def assumptionsOf (C : Contract) : Assumptions :=
  { order := if OrderReading.legacy.matches C.evalOrder then .legacy else .viaIR }

def Holds {C : Contract} (φ : Fml C []) : Prop := ValidA Invariant.top (assumptionsOf C) φ

def Claims {C : Contract} : Shown → Fml C [] → Prop
  | .proved, φ => Holds φ
  | .wrong, φ => ¬ Holds φ
  | .unknown, _ => True

def Backed (g : RequestGoalCapture) : Prop :=
  ∀ r, g.result = some r → Claims (shownOf r) g.formula

def rowsOf : Json → List Json
  | .arr rows => rows.toList
  | _ => []

def Answers (g : RequestGoalCapture) (row : Json) : Prop :=
  row.getObjValAs? String "function" = .ok g.functionName ∧
  row.getObjValAs? Int "sourceId" = .ok g.sourceId ∧
  ∃ r, g.result = some r ∧ shownOf r = shownOf row

def Sound (goals : Array RequestGoalCapture) : Prop := ∀ g ∈ goals.toList, Backed g

def Covered (rows : Json) (goals : Array RequestGoalCapture) : Prop :=
  ∀ row ∈ rowsOf rows, shownOf row ≠ .unknown → ∃ g ∈ goals.toList, Answers g row

def Origin (g g0 : RequestGoalCapture) : Prop :=
  g0.retry = false ∧ g0.functionName = g.functionName ∧ g0.sourceId = g.sourceId ∧
  g.priorResult = g0.result

def RetryBacked (goals : Array RequestGoalCapture) (g : RequestGoalCapture) : Prop :=
  g.retry = true → ∀ r, g.result = some r → shownOf r ≠ .unknown →
    ∃ g0 ∈ goals.toList, Origin g g0 ∧ Claims (shownOf r) g0.formula

def RetrySound (goals : Array RequestGoalCapture) : Prop :=
  ∀ g ∈ goals.toList, RetryBacked goals g

def Faithful (rows : Json) (goals : Array RequestGoalCapture) : Prop :=
  Sound goals ∧ Covered rows goals ∧ RetrySound goals

def statement : Prop :=
  ∀ (request rows : Json) (goals : Array RequestGoalCapture),
    checkWithGoals request = .ok (rows, goals) → Faithful rows goals

theorem shown_proved : shown "proved" = .proved := rfl
theorem shown_refuted : shown "refuted" = .wrong := rfl

theorem shown_other {s : String} (hp : s ≠ "proved") (hr : s ≠ "refuted") :
    shown s = .unknown := by
  simp only [shown, hp, hr, if_false]

theorem claims_unknown {C : Contract} (φ : Fml C []) : Claims .unknown φ := trivial

theorem claims_consistent {C : Contract} {φ : Fml C []} :
    ¬ (Claims .proved φ ∧ Claims .wrong φ) := fun ⟨h, h'⟩ => h' h

theorem backed_of_unknown (g : RequestGoalCapture)
    (h : ∀ r, g.result = some r → shownOf r = .unknown) : Backed g := by
  intro r hr
  rw [h r hr]
  exact trivial

theorem faithful_of_undecided (rows : Json) (goals : Array RequestGoalCapture)
    (hg : ∀ g ∈ goals.toList, ∀ r, g.result = some r → shownOf r = .unknown)
    (hr : ∀ row ∈ rowsOf rows, shownOf row = .unknown) : Faithful rows goals :=
  ⟨fun g h => backed_of_unknown g (hg g h), fun row h hu => absurd (hr row h) hu,
    fun g h _ r hres hu => absurd (hg g h r hres) hu⟩

theorem retryBacked_of_initial (goals : Array RequestGoalCapture) (g : RequestGoalCapture)
    (h : g.retry = false) : RetryBacked goals g := fun hr => absurd (h.symm.trans hr) (by decide)

theorem retry_unanchored {goals : Array RequestGoalCapture} {g : RequestGoalCapture} {r : Json}
    (hg : g ∈ goals.toList) (hretry : g.retry = true) (hres : g.result = some r)
    (hd : shownOf r ≠ .unknown) (hno : ∀ g0 ∈ goals.toList, ¬ Origin g g0) :
    ¬ RetrySound goals := fun h =>
  let ⟨g0, hm, ho, _⟩ := h g hg hretry r hres hd
  hno g0 hm ho

end Solidity.Site.PlaygroundDraft
