import Lean.Data.Json

/-!
# The havoc plan of an inline assembly block

Under `PState.abstractUnsupported` (off by default) an `assembly` block is
planned as a hole (`SolcJson/Havoc.lean`), its footprint read over from
solc's JSON: storage and balances when it writes storage, calls or creates,
memory when it writes memory, the Solidity locals it assigns. A block that
ends the call (`return`, `stop`, `selfdestruct`) or rebinds a pointer stays
refused. With no `havoc` statement in the grammar, the plan is only reported.
-/

namespace Solidity.Frontend.HavocPlan

open Lean (Json)

/-- A planned hole: its footprint as the import reads it. -/
structure Plan where
  storage : Bool := false
  balances : Bool := false
  memory : Bool := false
  /-- The assigned Solidity locals, by declaration identity. -/
  locals : List Int := []
  deriving Repr, DecidableEq, Inhabited

private def kind (j : Json) : String := (j.getObjValAs? String "nodeType").toOption.getD ""

/-- Every object below `j`, `j` included, in document order. -/
partial def nodes (j : Json) : List Json :=
  match j with
  | .obj kvs => j :: (kvs.toArray.toList.flatMap fun (_, v) => nodes v)
  | .arr a => a.toList.flatMap nodes
  | _ => []

/-- The builtins whose success ends the call: the typed run cannot express it. -/
def haltingBuiltins : List String := ["return", "stop", "selfdestruct"]

def balanceBuiltins : List String := ["call", "callcode", "delegatecall", "create", "create2"]
def storageBuiltins : List String := ["sstore", "tstore"] ++ balanceBuiltins

def memoryBuiltins : List String :=
  ["mstore", "mstore8", "mcopy", "calldatacopy", "codecopy", "extcodecopy",
   "returndatacopy", "call", "callcode", "delegatecall", "staticcall"]

/-- The Yul builtins (and user functions) a block calls, by name. -/
def calledNames (ast : Json) : List String :=
  (nodes ast).filterMap fun n => do
    guard (kind n == "YulFunctionCall")
    let f ← (n.getObjVal? "functionName").toOption
    (f.getObjValAs? String "name").toOption

/-- The identifiers a block assigns (`x := …`, `x, y := …`), by name and
source span. -/
def assigned (ast : Json) : List (String × String) :=
  (nodes ast).flatMap fun n =>
    if kind n == "YulAssignment" then
      match (n.getObjValAs? (Array Json) "variableNames").toOption with
      | some vs => vs.toList.filterMap fun v => do
          pure ((← (v.getObjValAs? String "name").toOption), (← (v.getObjValAs? String "src").toOption))
      | none => []
    else []

/-- The plan of an `InlineAssembly` node, or why the havoc cannot cover it.
solc keys each reference to a Solidity declaration by the source span of its
occurrence, so a reference is assigned when an assigned identifier has its
span. -/
def assembly (j : Json) : Except String Plan := do
  unless kind j == "InlineAssembly" do throw "not an inline assembly block"
  let some ast := (j.getObjVal? "AST").toOption | throw "an assembly block without its Yul AST"
  let calls := calledNames ast
  if let some h := haltingBuiltins.find? calls.contains then
    throw s!"assembly calling `{h}` ends the call successfully, which no havoc covers"
  let spans := (assigned ast).map (·.2)
  let refs := ((j.getObjValAs? (Array Json) "externalReferences").toOption.getD #[]).toList
  let mut locals : List Int := []
  for r in refs do
    let some decl := (r.getObjValAs? Int "declaration").toOption
      | throw "an assembly reference without its declaration identity"
    let some src := (r.getObjValAs? String "src").toOption
      | throw "an assembly reference without its source span"
    if spans.contains src then
      let pointer := (r.getObjValAs? Bool "isSlot").toOption == some true ||
        (r.getObjValAs? Bool "isOffset").toOption == some true ||
        !((r.getObjValAs? String "suffix").toOption.getD "").isEmpty
      if pointer then
        throw "assembly assigning a `.slot`, `.offset` or `.length` rebinds a pointer, which no havoc covers"
      unless locals.contains decl do locals := locals ++ [decl]
  pure { storage := storageBuiltins.any calls.contains
         balances := balanceBuiltins.any calls.contains
         memory := memoryBuiltins.any calls.contains
         locals }

/-- The plan, as the reason a refused function reports under the flag. -/
def Plan.describe (p : Plan) : String :=
  let parts := (if p.storage then ["storage"] else []) ++ (if p.balances then ["balances"] else []) ++
    (if p.memory then ["memory"] else []) ++
    (if p.locals.isEmpty then [] else [s!"locals {p.locals}"])
  "havoc=assembly of {" ++ ", ".intercalate parts ++ "}"

end Solidity.Frontend.HavocPlan

namespace Solidity.Frontend.HavocPlan.Checks

open Lean (Json)

private def ident (name src : String) : Json :=
  Json.mkObj [("nodeType", "YulIdentifier"), ("name", name), ("src", src)]

private def callOf (f : String) (args : List Json) : Json :=
  Json.mkObj [("nodeType", "YulFunctionCall"),
    ("functionName", Json.mkObj [("nodeType", "YulIdentifier"), ("name", f)]),
    ("arguments", Json.arr args.toArray)]

private def block (stmts : List Json) (refs : List Json) : Json :=
  Json.mkObj [("nodeType", "InlineAssembly"),
    ("AST", Json.mkObj [("nodeType", "YulBlock"), ("statements", Json.arr stmts.toArray)]),
    ("externalReferences", Json.arr refs.toArray)]

private def ref (decl : Int) (src : String) (slot : Bool := false) : Json :=
  Json.mkObj [("declaration", decl), ("src", src), ("isSlot", slot), ("isOffset", false),
    ("valueSize", (1 : Nat))]

/- `sstore(0, x)` reads `x` and writes storage. -/
#guard (assembly (block [Json.mkObj [("nodeType", "YulExpressionStatement"),
    ("expression", callOf "sstore" [ident "x" "20:1:0"])]] [ref 7 "20:1:0"])).toOption ==
    some { storage := true }

/- `return(0, 32)` ends the call successfully: refused. -/
#guard (assembly (block [Json.mkObj [("nodeType", "YulExpressionStatement"),
    ("expression", callOf "return" [])]] [])).toOption == none

end Solidity.Frontend.HavocPlan.Checks
