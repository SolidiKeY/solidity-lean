import Solidity.Site.Playground.Examples
import Solidity.Site.PlaygroundDraft



























namespace Solidity.Site.Playground

open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared
open Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft


inductive Status where
  | proved
  | refuted (counterexample : Option Json)
  | unsupported
  | undecided
  deriving Inhabited


def statusOf (row : Json) : Status :=
  match row.getObjValAs? String "status" with
  | .ok "proved" => .proved
  | .ok "refuted" => .refuted (row.getObjVal? "counterexample").toOption
  | .ok "unsupported" => .unsupported
  | _ => .undecided



def pageVerdicts : Except String Json → List Shown
  | .ok rows => (rowsOf rows).map shownOf
  | .error _ => []






def Admitted (source member : Json) : Prop :=
  ∃ base, contract executableReader source = .ok base ∧
  ∃ name d, function executableReader member source.compress = .ok (name, d) ∧
  ∃ clauses, keyClauses (docText member) = .ok clauses ∧
  ∃ φ, Solidity.Frontend.ExecutableAst.Shared.obligation lowerBodyLoops
    (fun C Γ => Problem.callPre C Γ false [] false [] true)
    { base with funs := [(name, d)] } name
    (clauses.any fun c => c.kind == "requires" || c.kind == "ensures")
    (clauses.any (·.kind == "box")) = .ok φ



def Rejects (row : Json) : Prop :=
  row.getObjValAs? String "status" = .ok "unsupported" ∨
  row.getObjValAs? String "status" = .ok "skipped"


def entries (source : Json) : List Json :=
  (rowsOf ((source.getObjVal? "nodes").toOption.getD .null)).filter fun n =>
    (n.getObjValAs? String "nodeType").toOption == some "FunctionDefinition" &&
    ((n.getObjValAs? String "visibility").toOption == some "public" ||
      (n.getObjValAs? String "visibility").toOption == some "external")







def Refuses (request : Json) : Prop :=
  ∀ source, request.getObjVal? "contract" = .ok source →
    ((∀ e, contract executableReader source = .error e →
        ∃ r, Solidity.Tools.DirectRuntime.check request = .error r) ∧
     ∀ rows, Solidity.Tools.DirectRuntime.check request = .ok rows →
      ∀ member ∈ entries source, ¬ Admitted source member →
        ((request.getObjVal? "function").isOk = false →
          (request.getObjVal? "sourceId").isOk = false →
          ∃ row ∈ rowsOf rows, row.getObjVal? "sourceId" = member.getObjVal? "id") ∧
        ∀ row ∈ rowsOf rows, row.getObjVal? "sourceId" = member.getObjVal? "id" →
          Rejects row)


def Witnessed (rows : Json) : Prop :=
  ∀ row ∈ rowsOf rows, ∀ c, statusOf row = .refuted c → c.isSome





def pageLabel (status : String) : String :=
  if status = "proved" then "proved" else if status = "refuted" then "wrong"
  else if status = "unsupported" then "unsupported" else "unknown"



def UnsupportedLabelled : Prop :=
  ∀ s, s ≠ "unsupported" → pageLabel "unsupported" ≠ pageLabel s

theorem unsupported_labelled : UnsupportedLabelled := by
  intro s hs h
  have e : pageLabel "unsupported" = "unsupported" := by decide
  rw [e] at h
  unfold pageLabel at h
  by_cases h1 : s = "proved"
  · rw [if_pos h1] at h; exact absurd h (by decide)
  rw [if_neg h1] at h
  by_cases h2 : s = "refuted"
  · rw [if_pos h2] at h; exact absurd h (by decide)
  rw [if_neg h2, if_neg hs] at h
  exact absurd h (by decide)



theorem pageVerdicts_error (r : String) : pageVerdicts (.error r) = [] := rfl

theorem shown_unsupported : shownOf (Json.mkObj [("status", toJson "unsupported")]) = .unknown := by
  decide


theorem unsupported_unknown {row : Json} (h : statusOf row matches .unsupported) :
    shownOf row = .unknown := by
  unfold statusOf at h
  unfold shownOf
  cases hs : row.getObjValAs? String "status" with
  | error _ => rfl
  | ok s =>
    rw [hs] at h
    by_cases h1 : s = "proved"
    · subst h1; simp at h
    by_cases h2 : s = "refuted"
    · subst h2; simp at h
    simp only [shown, h1, h2, if_false]


theorem rejects_unknown {row : Json} (h : Rejects row) : shownOf row = .unknown := by
  unfold shownOf
  rcases h with h | h <;> rw [h] <;> decide


theorem refuses_no_verdict {request source rows member : Json} (h : Refuses request)
    (hs : request.getObjVal? "contract" = .ok source)
    (hc : Solidity.Tools.DirectRuntime.check request = .ok rows)
    (hm : member ∈ entries source) (hn : ¬ Admitted source member)
    {row : Json} (hr : row ∈ rowsOf rows) (hi : row.getObjVal? "sourceId" = member.getObjVal? "id") :
    shownOf row = .unknown :=
  rejects_unknown (((h source hs).2 rows hc member hm hn).2 row hr hi)

end Solidity.Site.Playground
