import Solidity.Site.PlaygroundDraft

/-! # Controls for the draft playground statement

Nonvacuity controls for `Solidity.Site.PlaygroundDraft.statement`: the page's
status mapping, a backed proved verdict and a backed wrong verdict, refusals of
mismatched verdicts and of a decided row with no captured goal, and one actual
runtime run on the playground's `Identity` example.

The `Identity` request below is hand-written solc-shaped AST data for the
source in `site/examples.json`; it is quotation data, not compiler output, and
does not certify the browser's soljson step. -/

namespace Solidity.Examples.Site.PlaygroundDraft

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft

def provedRow : Json := Json.mkObj [("status", toJson "proved")]
def refutedRow : Json := Json.mkObj [("status", toJson "refuted")]
def pendingRow : Json := Json.mkObj [("status", toJson "pending")]

/-! ## The page's mapping -/

theorem provedRow_shown : shownOf provedRow = .proved := by decide
theorem refutedRow_shown : shownOf refutedRow = .wrong := by decide
theorem pendingRow_shown : shownOf pendingRow = .unknown := by decide
theorem noStatus_shown : shownOf (Json.mkObj []) = .unknown := by decide

/-! ## Positive: a true verdict is backed -/

def C : Contract := { vars := [] }
local instance : InContract := ⟨C⟩
/-- `true`. -/
def valid : Fml C [] := dl!{ true }
/-- `false`. -/
def invalid : Fml C [] := dl!{ false }

theorem valid_valid : Fml.Valid valid := fun _ => trivial
theorem invalid_invalid : ¬ Fml.Valid invalid := fun h => h (State.init C) trivial

theorem proved_backed : Claims (shownOf provedRow) valid := by
  rw [provedRow_shown]; exact valid_valid
theorem wrong_backed : Claims (shownOf refutedRow) invalid := by
  rw [refutedRow_shown]; exact invalid_invalid

/-! ## Refusals: a mismatched verdict is rejected -/

theorem proved_on_invalid_refused : ¬ Claims (shownOf provedRow) invalid := by
  rw [provedRow_shown]; exact invalid_invalid
theorem wrong_on_valid_refused : ¬ Claims (shownOf refutedRow) valid := by
  rw [refutedRow_shown]; exact fun h => h valid_valid

/-- A decided row with no captured goal is not covered. -/
theorem uncovered_refused : ¬ Covered (Json.arr #[provedRow]) #[] := by
  intro h
  obtain ⟨g, hg, _⟩ := h provedRow (by simp [rowsOf]) (by rw [provedRow_shown]; decide)
  simp at hg

/-- The page's other statuses claim nothing. -/
example : shown "pending" = .unknown := shown_other (by decide) (by decide)
example : shown "proved" = .proved ∧ shown "refuted" = .wrong := ⟨shown_proved, shown_refuted⟩
example : Claims .unknown invalid := claims_unknown invalid
example : ¬ (Claims .proved valid ∧ Claims .wrong valid) := claims_consistent

/-- A decided row with no captured goal makes the run unfaithful. -/
theorem uncovered_unfaithful : ¬ Faithful (Json.arr #[provedRow]) #[] :=
  fun h => uncovered_refused h.2

/-- An undecided run with no captures is faithful. -/
theorem undecided_faithful : Faithful (Json.arr #[pendingRow]) #[] :=
  faithful_of_undecided _ _ (fun _ h => by simp at h) (fun row h => by
    simp only [rowsOf, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact pendingRow_shown)

/-- The draft goal is exactly soundness and coverage of every successful run. -/
theorem statement_unfold : statement ↔ ∀ request rows goals,
    checkWithGoals request = .ok (rows, goals) → Sound goals ∧ Covered rows goals := Iff.rfl

/-- Every capture of a faithful run is backed. -/
theorem backed_of_statement (h : statement) {request rows goals}
    (hr : checkWithGoals request = .ok (rows, goals)) : ∀ g ∈ goals.toList, Backed g :=
  (h request rows goals hr).1

/-- A captured goal answering a row shares its verdict. -/
theorem answers_verdict {g : RequestGoalCapture} {row : Json} (h : Answers g row) :
    ∃ r, g.result = some r ∧ shownOf r = shownOf row := h.2.2

/-- An unknown row needs no goal. -/
theorem pending_covered : Covered (Json.arr #[pendingRow]) #[] := by
  intro row h hu
  simp only [rowsOf, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h; exact absurd pendingRow_shown hu

/-! ## An actual run on the `Identity` example -/

/-- solc-shaped AST for `site/examples.json`'s `Identity` source: the specified
`identity` and the unspecified `caller` that calls it. -/
def identityRequest : Except String Json := Json.parse r#"{"contract":{"nodeType":"ContractDefinition","contractKind":"contract","name":"Identity","id":20,"nodes":[
{"nodeType":"FunctionDefinition","id":9,"name":"identity","kind":"function","visibility":"public","stateMutability":"pure","modifiers":[],
 "documentation":{"nodeType":"StructuredDocumentation","id":1,"text":"@custom:key ensures \\result == value"},
 "parameters":{"nodeType":"ParameterList","parameters":[{"nodeType":"VariableDeclaration","id":3,"name":"value","constant":false,"mutability":"mutable","stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"nodeType":"ElementaryTypeName","name":"uint256","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}]},
 "returnParameters":{"nodeType":"ParameterList","parameters":[{"nodeType":"VariableDeclaration","id":5,"name":"result","constant":false,"mutability":"mutable","stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"nodeType":"ElementaryTypeName","name":"uint256","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}]},
 "body":{"nodeType":"Block","id":8,"statements":[{"nodeType":"Return","id":7,"functionReturnParameters":4,"expression":{"nodeType":"Identifier","id":6,"name":"value","referencedDeclaration":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}}}]}},
{"nodeType":"FunctionDefinition","id":19,"name":"caller","kind":"function","visibility":"public","stateMutability":"pure","modifiers":[],"documentation":"",
 "parameters":{"nodeType":"ParameterList","parameters":[]},
 "returnParameters":{"nodeType":"ParameterList","parameters":[{"nodeType":"VariableDeclaration","id":12,"name":"","constant":false,"mutability":"mutable","stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"nodeType":"ElementaryTypeName","name":"uint256","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}]},
 "body":{"nodeType":"Block","id":18,"statements":[{"nodeType":"Return","id":17,"functionReturnParameters":13,"expression":{"nodeType":"FunctionCall","id":16,"kind":"functionCall","names":[],"arguments":[{"nodeType":"Literal","id":15,"kind":"number","value":"1","typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"}}],"expression":{"nodeType":"Identifier","id":14,"name":"identity","referencedDeclaration":9,"typeDescriptions":{"typeString":"function (uint256) pure returns (uint256)","typeIdentifier":"t_function_internal_pure$_t_uint256_$returns$_t_uint256_$"}},"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}}}]}}
]}}"#

/-- Run the actual runtime and print, per row, the shown verdict and whether a
captured goal answers it with the same verdict. -/
def identityReport : Except String String := do
  let (rows, goals) ← checkWithGoals (← identityRequest)
  let answeredAs (row : Json) (v : Shown) : Bool := goals.any fun g =>
    some g.functionName == (row.getObjValAs? String "function").toOption &&
    some g.sourceId == (row.getObjValAs? Int "sourceId").toOption &&
    (g.result.map shownOf) == some v
  let line (row : Json) : String :=
    let name := (row.getObjValAs? String "function").toOption.getD "?"
    s!"{name}: {repr (shownOf row)} answered={answeredAs row (shownOf row)} \
      mismatchAnswered={answeredAs row .wrong}"
  return "; ".intercalate ((rowsOf rows).map line)

/--
info: Except.ok "identity: Solidity.Site.PlaygroundDraft.Shown.proved answered=true mismatchAnswered=false; caller: Solidity.Site.PlaygroundDraft.Shown.unknown answered=false mismatchAnswered=false"
-/
#guard_msgs in
#eval identityReport

end Solidity.Examples.Site.PlaygroundDraft
