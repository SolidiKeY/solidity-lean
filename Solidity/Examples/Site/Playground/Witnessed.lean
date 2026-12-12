import Solidity.Site.Playground.Witnessed

/-! # Controls for `check_witnessed`

One actual runtime run on a refuting request: its row is `refuted` and carries
the runtime's counterexample, as `WitnessedProof.check_witnessed` guarantees for
every successful run. The request is hand-written solc-shaped AST data, not
compiler output. -/

namespace Solidity.Examples.Site.Playground.Witnessed

open Lean Solidity.Tools.DirectRuntime Solidity.Site.Playground Solidity.Site.PlaygroundDraft

/-- `/// @custom:key ensures \result == 0
function wrong(uint256 value) public pure returns (uint256 result) { return value; }` -/
def wrongRequest : Except String Json := Json.parse r#"{"contract":{"nodeType":"ContractDefinition","contractKind":"contract","name":"Wrong","id":20,"nodes":[
{"nodeType":"FunctionDefinition","id":9,"name":"wrong","kind":"function","visibility":"public","stateMutability":"pure","modifiers":[],
 "documentation":{"nodeType":"StructuredDocumentation","id":1,"text":"@custom:key ensures \\result == 0"},
 "parameters":{"nodeType":"ParameterList","parameters":[{"nodeType":"VariableDeclaration","id":3,"name":"value","constant":false,"mutability":"mutable","stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"nodeType":"ElementaryTypeName","name":"uint256","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}]},
 "returnParameters":{"nodeType":"ParameterList","parameters":[{"nodeType":"VariableDeclaration","id":5,"name":"result","constant":false,"mutability":"mutable","stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"nodeType":"ElementaryTypeName","name":"uint256","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}]},
 "body":{"nodeType":"Block","id":8,"statements":[{"nodeType":"Return","id":7,"functionReturnParameters":4,"expression":{"nodeType":"Identifier","id":6,"name":"value","referencedDeclaration":3,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}}}]}}
]}}"#

/-- Per row of the actual run: its function, its status, and whether `statusOf`
sees a counterexample on a refuted row. -/
def wrongReport : Except String String := do
  let rows ← Solidity.Tools.DirectRuntime.check (← wrongRequest)
  let line (row : Json) : String :=
    let name := (row.getObjValAs? String "function").toOption.getD "?"
    let status := (row.getObjValAs? String "status").toOption.getD "?"
    let witnessed := match statusOf row with
      | .refuted c => toString c.isSome
      | _ => "n/a"
    s!"{name}: {status} witnessed={witnessed}"
  return "; ".intercalate ((rowsOf rows).map line)

/--
info: Except.ok "wrong: refuted witnessed=true"
-/
#guard_msgs in
#eval wrongReport

/-- The theorem applies to this run: whatever rows it returns are `Witnessed`. -/
example (request rows : Json) (_ : wrongRequest = .ok request) (h : Solidity.Tools.DirectRuntime.check request = .ok rows) :
    Witnessed rows :=
  Solidity.Site.Playground.WitnessedProof.check_witnessed request rows h

/-- A refuted row without a counterexample is what the theorem excludes. -/
example : ¬ Witnessed (Json.arr #[Json.mkObj [("status", toJson "refuted")]]) := fun h =>
  absurd (h _ (List.mem_singleton.mpr rfl) none rfl) (by decide)

/--
info: 'Solidity.Site.Playground.WitnessedProof.check_witnessed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.Site.Playground.WitnessedProof.check_witnessed

end Solidity.Examples.Site.Playground.Witnessed
