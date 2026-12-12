import Solidity.Tools.PositionedTrace
import Solidity.Tools.DirectRuntime

/-!
# Controls for the positioned trace producer

`Tools/PositionedTrace.lean` on a real request: the TestSuite function
`localArithmeticInRange` with its assertion's literal bumped (`x + 1` to
`x + 2`, the `lit` mutant of `scripts/smt-refute/corpus.mjs`) and the unchanged
`additionSimple`, in a `TestSuite` contract keeping only the suite's value state
variables. With the suite's mappings and arrays declared, `DirectRuntime.check`
refutes no mutant at all (its model search needs value-typed storage), so the
control trims them. `contractAst` is the pinned soljson's AST of `source`
(`scripts/solc-ast.mjs --no-wrapper`), unedited; `sourceDigest` is Node's
`createHash('sha256')` of `source`, what `trace-presentation.cjs` binds.
The counterexample is the one `DirectRuntime.check` reports in this file.
-/

namespace Solidity.Examples.Tactics.PositionedTrace

open Lean Solidity.Tools.PositionedTrace

def source : String := r#"// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract TestSuite {
  uint age;
  uint balance;
  uint total;
  bool flag;

  /// @custom:key box
  function localArithmeticInRange(uint x) public pure {
    require(x >= 1 && x <= 100);
    uint r;
    r = x + 1;
    r -= 1;
    ++r;
    assert(r == x + 2);
  }

  /// @custom:key box
  function additionSimple() public pure {
    uint r = 1 + 2;
    assert(r == 3);
  }
}
"#

def contractAst : String := r#"{"canonicalName":"TestSuite","contractKind":"contract","id":68,"name":"TestSuite","nodeType":"ContractDefinition","nodes":[{"constant":false,"id":3,"mutability":"mutable","name":"age","nodeType":"VariableDeclaration","src":"80:8:0","line":4,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"80:4:0","line":4,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"constant":false,"id":5,"mutability":"mutable","name":"balance","nodeType":"VariableDeclaration","src":"92:12:0","line":5,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"92:4:0","line":5,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"constant":false,"id":7,"mutability":"mutable","name":"total","nodeType":"VariableDeclaration","src":"108:10:0","line":6,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"108:4:0","line":6,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"},{"constant":false,"id":9,"mutability":"mutable","name":"flag","nodeType":"VariableDeclaration","src":"122:9:0","line":7,"stateVariable":true,"storageLocation":"default","typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"},"typeName":{"name":"bool","nodeType":"ElementaryTypeName","src":"122:4:0","line":7,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}},"visibility":"internal"},{"body":{"nodeType":"Block","src":"210:110:0","line":10,"statements":[{"expression":{"arguments":[{"commonType":{"typeIdentifier":"t_bool","typeString":"bool"},"leftExpression":{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"x","nodeType":"Identifier","referencedDeclaration":12,"src":"224:1:0","line":11,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":">=","rightExpression":{"kind":"number","nodeType":"Literal","src":"229:1:0","line":11,"typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"},"value":"1"},"src":"224:6:0","line":11,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}},"nodeType":"BinaryOperation","operator":"&&","rightExpression":{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"x","nodeType":"Identifier","referencedDeclaration":12,"src":"234:1:0","line":11,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"<=","rightExpression":{"kind":"number","nodeType":"Literal","src":"239:3:0","line":11,"typeDescriptions":{"typeString":"int_const 100","typeIdentifier":"t_rational_100_by_1"},"value":"100"},"src":"234:8:0","line":11,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}},"src":"224:18:0","line":11,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}}],"expression":{"name":"require","nodeType":"Identifier","referencedDeclaration":-18,"src":"216:7:0","line":11,"typeDescriptions":{"typeString":"function (bool) pure","typeIdentifier":"t_function_require_pure$_t_bool_$returns$__$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"216:27:0","line":11,"tryCall":false,"typeDescriptions":{"typeString":"tuple()","typeIdentifier":"t_tuple$__$"}},"nodeType":"ExpressionStatement","src":"216:27:0","line":11},{"declarations":[{"constant":false,"id":26,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","src":"249:6:0","line":12,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"249:4:0","line":12,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"nodeType":"VariableDeclarationStatement","src":"249:6:0","line":12},{"expression":{"leftHandSide":{"name":"r","nodeType":"Identifier","referencedDeclaration":26,"src":"261:1:0","line":13,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Assignment","operator":"=","rightHandSide":{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"x","nodeType":"Identifier","referencedDeclaration":12,"src":"265:1:0","line":13,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"+","rightExpression":{"kind":"number","nodeType":"Literal","src":"269:1:0","line":13,"typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"},"value":"1"},"src":"265:5:0","line":13,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"src":"261:9:0","line":13,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"261:9:0","line":13},{"expression":{"leftHandSide":{"name":"r","nodeType":"Identifier","referencedDeclaration":26,"src":"276:1:0","line":14,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"Assignment","operator":"-=","rightHandSide":{"kind":"number","nodeType":"Literal","src":"281:1:0","line":14,"typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"},"value":"1"},"src":"276:6:0","line":14,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"276:6:0","line":14},{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":true,"src":"288:3:0","line":15,"subExpression":{"name":"r","nodeType":"Identifier","referencedDeclaration":26,"src":"290:1:0","line":15,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"ExpressionStatement","src":"288:3:0","line":15},{"expression":{"arguments":[{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"r","nodeType":"Identifier","referencedDeclaration":26,"src":"304:1:0","line":16,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"==","rightExpression":{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"x","nodeType":"Identifier","referencedDeclaration":12,"src":"309:1:0","line":16,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"+","rightExpression":{"kind":"number","nodeType":"Literal","src":"313:1:0","line":16,"typeDescriptions":{"typeString":"int_const 2","typeIdentifier":"t_rational_2_by_1"},"value":"2"},"src":"309:5:0","line":16,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"src":"304:10:0","line":16,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}}],"expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,"src":"297:6:0","line":16,"typeDescriptions":{"typeString":"function (bool) pure","typeIdentifier":"t_function_assert_pure$_t_bool_$returns$__$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"297:18:0","line":16,"tryCall":false,"typeDescriptions":{"typeString":"tuple()","typeIdentifier":"t_tuple$__$"}},"nodeType":"ExpressionStatement","src":"297:18:0","line":16}]},"documentation":{"nodeType":"StructuredDocumentation","src":"136:19:0","line":9,"text":"@custom:key box"},"functionSelector":"0e2481f0","id":50,"kind":"function","name":"localArithmeticInRange","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[{"constant":false,"id":12,"mutability":"mutable","name":"x","nodeType":"VariableDeclaration","src":"190:6:0","line":10,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"190:4:0","line":10,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"src":"189:8:0","line":10},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"210:0:0","line":10},"src":"158:162:0","line":10,"stateMutability":"pure","visibility":"public"},{"body":{"nodeType":"Block","src":"384:45:0","line":20,"statements":[{"declarations":[{"constant":false,"id":55,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","src":"390:6:0","line":21,"stateVariable":false,"storageLocation":"default","typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","src":"390:4:0","line":21,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"visibility":"internal"}],"initialValue":{"commonType":{"typeIdentifier":"t_rational_3_by_1","typeString":"int_const 3"},"leftExpression":{"kind":"number","nodeType":"Literal","src":"399:1:0","line":21,"typeDescriptions":{"typeString":"int_const 1","typeIdentifier":"t_rational_1_by_1"},"value":"1"},"nodeType":"BinaryOperation","operator":"+","rightExpression":{"kind":"number","nodeType":"Literal","src":"403:1:0","line":21,"typeDescriptions":{"typeString":"int_const 2","typeIdentifier":"t_rational_2_by_1"},"value":"2"},"src":"399:5:0","line":21,"typeDescriptions":{"typeString":"int_const 3","typeIdentifier":"t_rational_3_by_1"}},"nodeType":"VariableDeclarationStatement","src":"390:14:0","line":21},{"expression":{"arguments":[{"commonType":{"typeIdentifier":"t_uint256","typeString":"uint256"},"leftExpression":{"name":"r","nodeType":"Identifier","referencedDeclaration":55,"src":"417:1:0","line":22,"typeDescriptions":{"typeString":"uint256","typeIdentifier":"t_uint256"}},"nodeType":"BinaryOperation","operator":"==","rightExpression":{"kind":"number","nodeType":"Literal","src":"422:1:0","line":22,"typeDescriptions":{"typeString":"int_const 3","typeIdentifier":"t_rational_3_by_1"},"value":"3"},"src":"417:6:0","line":22,"typeDescriptions":{"typeString":"bool","typeIdentifier":"t_bool"}}],"expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,"src":"410:6:0","line":22,"typeDescriptions":{"typeString":"function (bool) pure","typeIdentifier":"t_function_assert_pure$_t_bool_$returns$__$"}},"kind":"functionCall","names":[],"nodeType":"FunctionCall","src":"410:14:0","line":22,"tryCall":false,"typeDescriptions":{"typeString":"tuple()","typeIdentifier":"t_tuple$__$"}},"nodeType":"ExpressionStatement","src":"410:14:0","line":22}]},"documentation":{"nodeType":"StructuredDocumentation","src":"324:19:0","line":19,"text":"@custom:key box"},"functionSelector":"ad5df472","id":67,"kind":"function","name":"additionSimple","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[],"src":"369:2:0","line":20},"returnParameters":{"nodeType":"ParameterList","parameters":[],"src":"384:0:0","line":20},"src":"346:83:0","line":20,"stateMutability":"pure","visibility":"public"}],"src":"57:374:0","line":3}"#

def sourceDigest : String := "5018c6d02d1f712f5ee31e9f61340aeae73d20500188e9235ab9e9a395fd5bb2"

/-! ## The binding's hash and the member text -/

#guard sourceHash "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sourceHash source == sourceDigest
#guard rawMember "b" r#" {"a" : {"b":[1,"}"]}, "b":{"z":1,"a":"\"}"} ,"c":2}"# == some r#"{"z":1,"a":"\"}"}"#
#guard rawMember "c" r#"{"a":"c","c": 2 }"# == some "2"
#guard rawMember "d" r#"{"a":1}"# == none

/-! ## UTF-16 positions from byte offsets -/

-- `é` is two bytes and one unit, `𝔘` four bytes and two units
#guard position "a\né𝔘 x" 9 == some (1, 4)
#guard position "a\né𝔘 x" 3 == none
#guard position "a\né𝔘 x" 10 == some (1, 5)
#guard position "a\né𝔘 x" 11 == none

/-! ## The requests -/

/-- The caller's binding, keys in the order `trace-presentation.cjs` writes them. -/
def binding (digest : String) : String :=
  "{\"uri\":\"file:///TestSuite.sol\",\"version\":7,\"sourceHash\":\"" ++ digest ++
    "\",\"session\":\"s-1\",\"requestId\":\"r-1\"}"

def request (function : String) : String :=
  "{\"contract\":" ++ contractAst ++ ",\"function\":" ++ (toJson function).compress ++ "}"

/-- The counterexample of `function`'s row in an actual `DirectRuntime.check`
run, as text; `null` where the row has none. -/
def counterexample (function : String) : Except String String := do
  let rows ← Solidity.Tools.DirectRuntime.check (← Json.parse (request function))
  let [row] := (← rows.getArr?).toList | throw "rows"
  return (row.getObjValD "counterexample").compress

def input (function digest : String) : Except String String := do
  return "{\"binding\":" ++ binding digest ++ ",\"source\":" ++ (toJson source).compress ++
    ",\"request\":" ++ request function ++ ",\"counterexample\":" ++ (← counterexample function) ++ "}"

/-! ## A refuted mutant: the full output -/

/-- Print what `traceString` answers for `function` under a binding of `digest`. -/
def run (function digest : String) : IO Unit := do
  IO.println (traceString (← IO.ofExcept (input function digest)))

/--
info: {"binding":{"uri":"file:///TestSuite.sol","version":7,"sourceHash":"5018c6d02d1f712f5ee31e9f61340aeae73d20500188e9235ab9e9a395fd5bb2","session":"s-1","requestId":"r-1"},"items":[{"assumption":"assume 1 == x && 0 == age && 0 == balance && 0 == total && false == flag;","position":{"character":4,"line":10}},{"assumption":"assume 1 == x && 0 == age && 0 == balance && 0 == total && false == flag;","position":{"character":4,"line":11}},{"assumption":"assume 1 == x && 0 == r && 0 == age && 0 == balance && 0 == total && false == flag;","position":{"character":4,"line":12}},{"assumption":"assume 1 == x && 2 == r && 0 == age && 0 == balance && 0 == total && false == flag;","position":{"character":4,"line":13}},{"assumption":"assume 1 == x && 1 == r && 0 == age && 0 == balance && 0 == total && false == flag;","position":{"character":4,"line":14}},{"assumption":"assume 1 == x && 2 == r && 0 == age && 0 == balance && 0 == total && false == flag;","position":{"character":4,"line":15}}]}
-/
#guard_msgs in
#eval run "localArithmeticInRange" sourceDigest

/-- The source text from each item's position to the end of its line. -/
def itemLines (output : String) : Except String (List String) := do
  let items ← (← Json.parse output).getObjValAs? (Array Json) "items"
  items.toList.mapM fun item => do
    let p ← item.getObjVal? "position"
    let line := (source.splitOn "\n").getD (← p.getObjValAs? Nat "line") ""
    return line.drop (← p.getObjValAs? Nat "character")

-- each position is where its statement starts in `source`
/--
info: require(x >= 1 && x <= 100);
uint r;
r = x + 1;
r -= 1;
++r;
assert(r == x + 2);
-/
#guard_msgs in
#eval do
  for line in ← IO.ofExcept (do itemLines (traceString (← input "localArithmeticInRange" sourceDigest))) do
    IO.println line

/-! ## A proved function: `null` -/

/--
info: null
null
-/
#guard_msgs in
#eval do
  IO.println (← IO.ofExcept (counterexample "additionSimple"))
  run "additionSimple" sourceDigest

/-! ## A changed binding: refused -/

-- the document changed after the check: the binding's hash is another text's
/-- info: {"gap":"refused: the binding's sourceHash is not the source text's"} -/
#guard_msgs in
#eval run "localArithmeticInRange" (sourceHash (source ++ " "))

end Solidity.Examples.Tactics.PositionedTrace
