import Solidity.Site.PlaygroundDraft

/-! # Controls for the draft playground statement

Nonvacuity controls for `Solidity.Site.PlaygroundDraft.statement`: the page's
status mapping, a backed proved verdict and a backed wrong verdict, refusals of
mismatched verdicts, of a decided row with no captured goal and of a retry
without its first evaluation, one actual runtime run on the playground's
`Identity` example, and one actual loop retry (`QuantifiedDiamond.count`).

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

theorem valid_valid : Holds valid := ⟨by decide, fun _ => trivial⟩
theorem invalid_invalid : ¬ Holds invalid := fun h => h.2 (State.init C) trivial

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
  fun h => uncovered_refused h.2.1

/-- An undecided run with no captures is faithful. -/
theorem undecided_faithful : Faithful (Json.arr #[pendingRow]) #[] :=
  faithful_of_undecided _ _ (fun _ h => by simp at h) (fun row h => by
    simp only [rowsOf, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact pendingRow_shown)

/-- The draft goal is exactly soundness, coverage and retry soundness of every
successful run. -/
theorem statement_unfold : statement ↔ ∀ request rows goals,
    checkWithGoals request = .ok (rows, goals) →
      Sound goals ∧ Covered rows goals ∧ RetrySound goals := Iff.rfl

/-- A run with no captures has no retry to anchor. -/
theorem empty_retrySound : RetrySound #[] := fun _ h => by simp at h

/-- Every first evaluation of a faithful run is retry-backed outright. -/
example (goals : Array RequestGoalCapture) (g : RequestGoalCapture) (h : g.retry = false) :
    RetryBacked goals g := retryBacked_of_initial goals g h

/-- A faithful run anchors every decided retry verdict. -/
theorem retry_anchored_of_statement (h : statement) {request rows goals}
    (hr : checkWithGoals request = .ok (rows, goals)) : RetrySound goals :=
  (h request rows goals hr).2.2

/-- A decided retry without its first evaluation is refused. -/
example {goals : Array RequestGoalCapture} {g : RequestGoalCapture} {r : Json}
    (hg : g ∈ goals.toList) (hretry : g.retry = true) (hres : g.result = some r)
    (hd : shownOf r ≠ .unknown) (hno : ∀ g0 ∈ goals.toList, ¬ Origin g g0) :
    ¬ Faithful rows goals := fun h => retry_unanchored hg hretry hres hd hno h.2.2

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

/-! ## An actual loop retry: `QuantifiedDiamond.count`

The first evaluation of `count` (a `while` loop with a quantified invariant)
is `pending`; the runtime retries with the annotations stripped and proves it.
The AST is `tests/solc/QuantifiedDiamond.ast.json` cut to that one function. -/

/-- `function count() public pure returns (uint r) { /// invariant r <= 3, ∀ q < r, q < 3; decreases 3 - r
while (r < 3) { r++; } assert(r == 3); }` -/
def countRequest : Except String Json := Json.parse r#"{"contract":{"canonicalName":"QuantifiedDiamond","contractKind":"contract","id":154,"name":"QuantifiedDiamond","nodeType":"ContractDefinition","nodes":[{"body":{"nodeType":"Block","src":"250:208:0","line":7,"statements":[{"body":{"nodeType":"Block","src":"420:8:0","line":11,"statements":[{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,"src":"422:3:0","line":11,"subExpression":{"name":"r","nodeType":"Identifier","referencedDeclaration":8,"src":"422:1:0","line":11,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"422:3:0","line":11}]},"condition":{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"r","nodeType":"Identifier","referencedDeclaration":8,"src":"413:1:0","line":11,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"<","rightExpression":{"kind":"number","nodeType":"Literal","src":"417:1:0","line":11,"typeDescriptions":{"typeString":"int_const 3","typeIdentifier":"t_rational_3_by_1"},"value":"3"},"src":"413:5:0","line":11,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}},"documentation":"@custom:key invariant r <= 3\n @custom:key invariant \\forall uint q; q < r -> q < 3\n @custom:key decreases 3 - r","nodeType":"WhileStatement","src":"406:22:0","line":11,"loopSpec":["invariant r <= 3","invariant \\forall uint q; q < r -> q < 3","decreases 3 - r"]},{"expression":{"arguments":[{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"r","nodeType":"Identifier","referencedDeclaration":8,"src":"444:1:0","line":12,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"==","rightExpression":{"kind":"number","nodeType":"Literal","src":"449:1:0","line":12,"typeDescriptions":{"typeString":"int_const 3","typeIdentifier":"t_rational_3_by_1"},"value":"3"},"src":"444:6:0","line":12,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}}],"expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,"src":"437:6:0","line":12,"typeDescriptions":{"typeString":"function (bool) pure","typeIdentifier":"t_function_assert_pure$_t_bool_$returns$__$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"437:14:0","line":12,"tryCall":false,"typeDescriptions":{"typeString":"tuple()","typeIdentifier":"t_tuple$__$"}},"nodeType":"ExpressionStatement","src":"437:14:0","line":12}]},"functionSelector":"06661abd","id":25,"kind":"function","name":"count","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"218:2:0","line":7},"returnParameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":8,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","src":"242:6:0","line":7,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"242:4:0","line":7,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"241:8:0","line":7},"src":"204:254:0","line":7,"stateMutability":"pure","visibility":"public"}],"src":"137:2135:0","line":5}}"#

/-- Whether a captured goal has its first evaluation among `goals` (`Origin`). -/
def hasOrigin (goals : Array RequestGoalCapture) (g : RequestGoalCapture) : Bool :=
  goals.any fun g0 => !g0.retry && g0.functionName == g.functionName &&
    g0.sourceId == g.sourceId && g.priorResult == g0.result

/-- Per retry capture: its shown verdict, whether its first evaluation is in the
run, and whether it would still be anchored once first evaluations are dropped. -/
def countReport : Except String String := do
  let (rows, goals) ← checkWithGoals (← countRequest)
  let retries := goals.filter (·.retry)
  let line (g : RequestGoalCapture) : String :=
    s!"{g.functionName}: {repr (g.result.map shownOf)} anchored={hasOrigin goals g} \
      anchoredWithoutFirst={hasOrigin retries g}"
  return s!"rows={(rowsOf rows).map shownOf |>.map repr}; " ++ "; ".intercalate (retries.toList.map line)

/--
info: Except.ok "rows=[Solidity.Site.PlaygroundDraft.Shown.proved]; count: some (Solidity.Site.PlaygroundDraft.Shown.proved) anchored=true anchoredWithoutFirst=false"
-/
#guard_msgs in
#eval countReport

end Solidity.Examples.Site.PlaygroundDraft
