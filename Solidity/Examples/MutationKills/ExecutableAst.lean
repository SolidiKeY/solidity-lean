import Solidity.Frontend.ExecutableAst.Shared.Compose
import Solidity.Frontend.ExecutableAst.Shared.ObligationCapture

/-!
# Mutation kills: the executable solc AST reader

Checks of the definitions of `Frontend/ExecutableAst/` that read solc's JSON AST into
raw statements. Each one fails under a one-change mutant of the original definition that
the modules depending on it accepted (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`); the comment before it names the change.
A refused node usually stands beside its accepted neighbour. The nodes are written by
hand, with the fields the reader looks at, except where a comment says otherwise.

`#guard` evaluates the readers that are `partial` or split strings, which the kernel does
not unfold; it is a test of the compiled definition, not a kernel proof.

`library_push_read_as_builtin` is a defect of the original reader, not a kill.
-/

namespace Solidity.Examples.MutationKills.ExecutableAst
open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst Solidity.Frontend.ExecutableAst.Shared

/-! ## Compact solc nodes -/

def nd (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("nodeType", kind) :: fields)
def ty (s : String) (id : String := "") : String × Json :=
  ("typeDescriptions", Json.mkObj [("typeString", s), ("typeIdentifier", id)])
def ident (x : String) (t : String := "uint256") : Json := nd "Identifier" [("name", x), ty t]
def lit (n : String) : Json :=
  nd "Literal" [("kind", "number"), ("value", n), ty s!"int_const {n}"]
def elem (s : String) (more : List (String × Json) := []) : Json :=
  nd "ElementaryTypeName" (("name", s) :: ty s :: more)
def list (l : List Json) : Json := .arr l.toArray
def block (ss : List Json) : Json := nd "Block" [("statements", list ss)]
def tup (cs : List Json) : Json := nd "TupleExpression"
  [("isInlineArray", false), ("components", list cs), ty "tuple(uint256,uint256)"]
def assign (op : String) (l r : Json) : Json := nd "ExpressionStatement" [("expression",
  nd "Assignment" [("operator", op), ("leftHandSide", l), ("rightHandSide", r), ty "uint256"])]
def call (f : Json) (args : List Json) (more : List (String × Json) := []) : Json :=
  nd "FunctionCall" ([("expression", f), ("arguments", list args), ty "tuple()"] ++ more)
def builtin (f : String) (id : Int) (args : List Json) : Json := nd "ExpressionStatement"
  [("expression", call (nd "Identifier" [("name", f), ("referencedDeclaration", id)]) args)]
def key (s : String) : String × Json :=
  ("documentation", Json.mkObj [("text", "@custom:key " ++ s)])
def names (j : Json) : Except String RawExpr := .name <$> str j "name"
def noStmts (_ : Json) : Except String (List RawStmt) := .ok []
def uintTy (_ : Json) : Except String (Ty × RawTy) := .ok (.prim .uint, .named "uint")
def uint : Ty := .prim .uint
def refusal {α : Type} : Except String α → String | .error e => e | .ok _ => "accepted"

/-! ## Scopes and obligations -/

def empty : Contract := { vars := [] }
def noLoops : BodyLoopLowerer := fun _ _ raw => pure raw
def noPre : PlainEntryPre := fun _ _ => .tt

-- Mutant: the binders of a quantified loop invariant are not reserved.
#guard Scope.reservedNames empty { params := [], body := [.whileLoop
    { qinv := [.all .uint "i" (.expr (.bool true))] } (.bool true) []] } == ["i"]
/-- Mutant: the return names are not reserved. -/
theorem returns_reserved :
    Scope.reservedNames empty { params := [], rets := [("r", uint)], body := [] } = ["r"] := rfl
-- Mutant: a nested scope keeps the outer names, so it may not shadow.
#guard (Scope.validateScopes ["x"] [.ite (.bool true) [.decl (.named "uint") "x" none] []]).isOk
#guard !(Scope.validateScopes ["x"] [.decl (.named "uint") "x" none]).isOk
-- Mutant: a `try`'s return names are not in the scope of its success block.
#guard !(Scope.validateScopes [] [.tryCall (.name "this") "f" [] [(.named "uint", "x")]
  [.decl (.named "uint") "x" none] [] none [] []]).isOk
-- Mutant: the return names are left out of the scope check.
#guard !(primitiveReturnObligation noLoops noPre empty
  { params := [], rets := [("r", uint)], body := [.decl (.named "uint") "r" none] } true).isOk
-- Mutant: the direct obligation is built without the scope check.
def twice : FunDecl :=
  { params := [], body := [.decl (.named "uint") "x" none, .decl (.named "uint") "x" none] }
#guard refusal (assertionObligation noLoops noPre { vars := [], funs := [("f", twice)] }
    "f" true) == "x is already declared, or names a state variable"
/-- A contract with an invariant owes the specified obligation.
Mutant: the invariant is ignored. -/
theorem invariant_specified (lower pre) (C : Contract) (name : String) (box : Bool)
    (h : C.inv.isEmpty = false) :
    obligation lower pre C name false box = specObligation C name := by
  simp only [obligation, h, Bool.false_eq_true, ↓reduceIte]
/-- Mutant: a parameter with a width marker (`uint8 x`) is admitted. -/
theorem width_refused : primitiveReturnObligation noLoops noPre empty
    { params := [("x", uint)], rets := [("r", uint)], body := [], widths := [("x", 8)] } true =
    .error "plain return obligation" := rfl

-- A called function's name counts only through the body's indices.
-- Mutant: `bodySeed` ignores those.
#guard Scope.bodySeed empty { params := [], body := [.call (.name "se9") []] } == 10

/-! ## Composition -/

def localDecl (loc : String) (init : Json := .null) (state : Bool := false) (name : String := "x")
    (d : String × Json := ty "uint256" "t_uint256") : Json :=
  nd "VariableDeclarationStatement" [("initialValue", init), ("declarations", list [
    nd "VariableDeclaration" [("name", name), ("storageLocation", loc), ("stateVariable", state),
     ("constant", false),
     ("mutability", "mutable"), d, ("typeName", nd "ElementaryTypeName"
       [("name", "uint256"), ty "uint256" "t_uint256"])]])]

-- Mutant: `memory` is no reference location, so `uint memory x` is a plain local.
#guard (executableStatements (localDecl "default")).isOk
#guard !(executableStatements (localDecl "memory")).isOk
-- Mutant: tuples are not dispatched to the tuple reader.
#guard match executableExpression (tup [ident "x"]) with | .ok (.name "x") => true | _ => false
/-- Mutant: the composed reader keeps the plain expression reader. -/
theorem composed_expression : executableReader.expression = executableExpression := rfl

/-! ## Tuples -/

-- Mutant: a tuple component may be a call.
#guard refusal (ControlTuple.scalar (fun _ => .ok (.call "f" [])) (ident "x")) ==
  "nested tuple or call"
/-- Mutant: the arity of a tuple value is not checked. -/
theorem values_arity : ControlTuple.values names 3 (tup [ident "a", ident "b"]) =
    .error "tuple arity mismatch" := rfl
/-- Mutant: a discarded environment read is accepted. -/
theorem discarded_env_refused :
    ControlTuple.preserveDiscarded [false, true] (.tuple [.env .msgSender, .num 1]) =
    .error "unknown: discarded potentially failing pure read" := rfl
-- Mutant: an index access is no tuple target.
#guard match ControlTuple.target (fun _ => .ok (.name "a")) (nd "IndexAccess" [ty "uint256"]) with
  | .ok (some (.name "a")) => true | _ => false
-- Mutant: a declared tuple place may lack a name.
#guard refusal (ControlTuple.declaration uintTy (nd "VariableDeclaration" [("name", ""),
    ("typeName", elem "uint256")])) == "unnamed tuple declaration"
/-- Mutant: `(a, b) += (c, d)` is read as an assignment. -/
theorem compound_tuple_refused : ControlTuple.statementsStep names noStmts uintTy
    (assign "+=" (tup [ident "a", ident "b"]) (tup [ident "c", ident "d"])) =
    .error "tuple compound assignment" := rfl
-- Mutant: a place that is no declaration is read as an empty place.
#guard refusal (ControlTuple.declaration uintTy (nd "Identifier" [])) == "tuple declaration node"
/-- Mutant: the packet keeps the plain statement reader. -/
theorem tuple_reader_statements : ControlTuple.reader.statements = ControlTuple.statements := rfl

/-! ## Memory -/

def refLocal (t : Ty) (raw : RawTy) (loc spell id : String) (init : Json := .null)
    (state : Bool := false) : Except String (List RawStmt) :=
  Memory.statementsStep names noStmts (fun _ => .ok (t, raw))
    (localDecl loc init state "x" (ty spell id))
def ints : Ty := .array (.prim .int)

/-- Mutants: a memory local is read as a storage local; `int` is spelled `uint256`. -/
theorem memory_local :
    refLocal ints (.array (.named "int")) "memory" "int256[]"
      "t_array$_t_int256_$dyn_memory_ptr" =
    .ok [.declMemory (.array (.named "int")) "x" none] := rfl
/-- Mutant: the inner array of a storage pointer is expected to be a storage pointer. -/
theorem nested_storage_local :
    refLocal (.array ints) (.array (.array (.named "int"))) "storage" "int256[][]"
      "t_array$_t_array$_t_int256_$dyn_storage_$dyn_storage_ptr" (ident "y") =
    .ok [.declStorage (.array (.array (.named "int"))) "x" (some (.name "y"))] := rfl
/-- Mutant: the type identifier, which names the location, is not compared. -/
theorem location_mismatch_refused :
    refLocal ints (.array (.named "int")) "memory" "int256[]"
      "t_array$_t_int256_$dyn_storage_ptr" =
    .error "memory reader: inconsistent type identifier/location" := rfl
/-- Mutant: a state variable is read as a local. -/
theorem state_local_refused :
    refLocal uint (.named "uint") "default" "uint256" "t_uint256" (state := true) =
    .error "memory reader: state local" := rfl
/-- Mutant: the packet keeps the plain statement reader. -/
theorem memory_reader_statements : Memory.reader.statements = Memory.statements := rfl
def zeroArr (n : String) : Json := nd "ArrayTypeName" [("baseType", nd "ElementaryTypeName"
    [("name", "uint256"), ty "uint256" "t_uint256"]), ("length", lit n),
  ty s!"uint256[{n}]" s!"t_array$_t_uint256_${n}_storage_ptr"]
-- Mutant: an array of length zero is accepted.
#guard (Memory.typeName (zeroArr "1")).isOk
#guard !(Memory.typeName (zeroArr "0")).isOk
def alloc (ns : List Json) : Json :=
  nd "FunctionCall" [("kind", "functionCall"), ("tryCall", false),
  ("names", list ns), ("arguments", list [ident "n"]),
  ty "uint256[2] memory[] memory" "t_array$_t_array$_t_uint256_$2_memory_ptr_$dyn_memory_ptr",
  ("expression", nd "NewExpression" [("typeName", .null),
    ty "function (uint256) pure returns (uint256[2] memory[] memory)"
      ("t_function_objectcreation_pure$_t_uint256_$returns$_" ++
        "t_array$_t_array$_t_uint256_$2_memory_ptr_$dyn_memory_ptr_$")])]
def allocTy (_ : Json) : Except String (Ty × RawTy) :=
  .ok (.array (.fixed uint 2), .array (.fixed (.named "uint") 2))
/-- `new uint256[2][](n)`. Mutant: a fixed array loses `memory` in the expected spelling. -/
theorem nested_allocation : Memory.expressionStep names allocTy (alloc []) =
    .ok (.newArr (.array (.fixed (.named "uint") 2)) (.name "n")) := rfl
/-- Mutant: named allocation arguments are ignored. -/
theorem named_allocation_refused : Memory.expressionStep names allocTy (alloc ["length"]) =
    .error "memory reader: named allocation arguments" := rfl

/-! ## Types -/

/-- Mutant: a malformed array field is read as an empty one. -/
theorem malformed_array_refused :
    (arrDefault (Json.mkObj [("modifiers", "m")]) "modifiers").isOk = false := rfl
/-- Mutant: a `null` field counts as present. -/
theorem null_absent : optional (Json.mkObj [("falseBody", .null)]) "falseBody" = none := rfl
/-- Mutant: `bool` is read as `uint`. -/
theorem bool_prim : prim (ident "b" "bool") = .ok (.prim .bool) := rfl
/-- Mutant: `address payable` is no parameter type. -/
theorem payable_param : paramPrim (ident "a" "address payable") = .ok (.prim .uint) := rfl
-- Mutant: `address` is no tuple leaf.
#guard (localPrim (ident "a" "address")).isOk
/-- Mutant: the spellings of a mapping's key and value are swapped. -/
theorem mapping_spelling : typeNameStep (fun j => match str j "name" with
      | .ok "bool" => .ok (.prim .bool, .named "bool") | _ => .ok (uint, .named "uint"))
    (nd "Mapping" [("keyType", elem "bool"), ("valueType", elem "uint256")]) =
    .ok (.mapping .bool uint, .mapping (.named "bool") (.named "uint")) := rfl
def userTy (id : Int) (more : List (String × Json) := []) : Json :=
  nd "UserDefinedTypeName" (("referencedDeclaration", id) :: more)
-- Mutant: an enum state variable loses the name of its enum.
#guard match stateTypeName [(7, "Color")] [] (userTy 7) with
  | .ok (.prim .uint, .named "Color") => true | _ => false
def struct (id : Int) (name : String) (t : Json) : Json := nd "StructDefinition" [("id", id),
  ("name", name), ("members", list [Json.mkObj [("name", "a"), ("typeName", t)]])]
-- Mutant: a struct may not name a struct declared after it.
#guard match contractStructs [] #[struct 1 "S" (userTy 2), struct 2 "T" (elem "uint256")] with
  | .ok [(2, "T", _), (1, "S", _)] => true | _ => false
-- Mutant: a struct that contains itself is left out silently.
#guard match contractStructs [] #[struct 1 "S" (nd "ArrayTypeName" [("baseType", userTy 1)])] with
  | .error "struct S contains itself" => true | _ => false
/-- Mutant: a mapping key's marker is keyed as its value's. -/
theorem key_marker : markerRowsOf [] (.mapping (.named "address") (.named "uint")) "m" =
    addressRows.map (fun r => ("m{}" ++ r.1, r.2)) := rfl
/-- Mutant: an `address payable` parameter has no marker row. -/
theorem payable_marker : addressParamRows (ident "a" "address payable") "a" =
    addressParamRows (ident "a" "address") "a" := rfl
-- Mutant: a struct name is read as an enum name.
#guard localEnumName? (userTy 7 [ty "struct C.S", ("pathNode", Json.mkObj [("name", "S")])]) == none
/-- Mutant: an `address payable` local loses its spelling. -/
theorem payable_local : localValueTypeName (elem "address" [("stateMutability", "payable")]) =
    .ok (uint, .named "address") := rfl

/-! ## Expressions -/

-- Mutant: the branches of a conditional are swapped.
#guard match Shared.expressionStep names (nd "Conditional" [("condition", ident "c"),
    ("trueExpression", ident "a"), ("falseExpression", ident "b"), ty "uint256"]) with
  | .ok (.ternary (.name "c") (.name "a") (.name "b")) => true | _ => false
-- Mutant: `1 ether` is read as `1`.
def number (unit : Json) : Json :=
  nd "Literal" [("kind", "number"), ("value", "1"), ("subdenomination", unit), ty "uint256"]
#guard match Shared.expression (number .null) with | .ok (.num 1) => true | _ => false
#guard refusal (Shared.expression (number "ether")) == "literal units"
def unary (op : String) (x : Json) (more : List (String × Json)) : Json :=
  nd "UnaryOperation" (("operator", op) :: ("subExpression", x) :: ty "uint256" :: more)
-- Mutant: `~x` is read as `-x`.
#guard match Shared.expression (unary "~" (ident "x") []) with
  | .ok (.unop .bnot (.name "x")) => true | _ => false
-- Mutant: any one-argument type conversion is read as `address(x)`.
def convert (t : String) : Json := call (nd "ElementaryTypeNameExpression" [("typeName", elem t)])
  [ident "x"] [("kind", "typeConversion")]
#guard match Shared.expression (convert "address") with
  | .ok (.call "address" [.name "x"]) => true | _ => false
#guard !(Shared.expression (convert "uint8")).isOk
-- Mutant: an expression may lack its compiler type.
#guard refusal (Shared.expression (ident "x" "")) == "missing expression type"

/-! ## Specifications -/

-- Mutant: `--` is not treated as comment syntax.
#guard (tokens "a - b").isOk
#guard !(tokens "a -- b").isOk
/-- Mutant: `%` binds as loosely as `+`. -/
theorem percent_precedence : precedence "%" = precedence "*" := rfl
-- Mutants: `\exists` is read as `\forall`; `\old(x)` is read as `x`.
#guard match specExpr 0 ["\\", "exists", "uint", "i", ";", "\\", "old", "(", "x", ")"] with
  | .ok (.ex .uint "i" (.old (.name "x")), []) => true | _ => false
-- Mutant: comparisons chain.
#guard (specExpr 0 ["a", "<", "b"]).isOk
#guard refusal (specExpr 0 ["a", "<", "b", "<", "c"]) == "nonassociative comparison"
-- Mutant: tokens after a clause are ignored.
#guard (specification (Json.mkObj [key "requires x"])).isOk
#guard refusal (specification (Json.mkObj [key "requires x y"])) ==
  "unsupported specification suffix"
-- Mutants: the implication is reversed; the operands are swapped.
#guard match rawInvariant (.imp (.name "p") (.binop .sub (.name "a") (.name "b"))) with
  | .ok (.imp (.name "p") (.binop .sub (.name "a") (.name "b"))) => true | _ => false
-- Mutant: tokens after a loop invariant are ignored.
def specLoop (s : String) : Json := Json.mkObj [("loopSpec", list [s])]
#guard (Shared.loopSpec (specLoop "invariant a")).isOk
#guard refusal (Shared.loopSpec (specLoop "invariant a b")) == "loop invariant suffix"
-- Mutant: `noCallback`'s argument is ignored.
#guard match contractClauses "@custom:key noCallback" with | .ok [_] => true | _ => false
#guard !(contractClauses "@custom:key noCallback now").isOk
-- Mutant: a clause no contract has is ignored.
#guard (contractInvariants (Json.mkObj [key "invariant x"])).isOk
#guard !(contractInvariants (Json.mkObj [key "ensures x"])).isOk

/-! ## Statements -/

def marked (j : Json) : Except String (List RawStmt) := return [.assert (← names j)]
def stmt (j : Json) : Except String (List RawStmt) := Shared.statementsStep names marked uintTy j

/-- Mutant: the branches of an `if` are swapped. -/
theorem if_branches : stmt (nd "IfStatement" [("condition", ident "c"), ("trueBody", ident "a"),
    ("falseBody", ident "b")]) =
    .ok [.ite (.name "c") [.assert (.name "a")] [.assert (.name "b")]] := rfl
/-- Mutant: a `for` loop's update is dropped. -/
theorem for_update : stmt (nd "ForStatement" [("loopExpression", ident "u"), ("body", ident "b")]) =
    .ok [.forLoop {} [] none [.assert (.name "u")] [.assert (.name "b")]] := rfl
/-- Mutant: `x--` is read as `x++`. -/
theorem decrement : stmt (nd "ExpressionStatement" [("expression", unary "--" (ident "x") [])]) =
    .ok [.incDec .postDec (.name "x")] := rfl
/-- Mutant: the data of `revert(m)` is ignored. -/
theorem revert_data_refused : stmt (builtin "revert" (-19) []) = .ok [.revert] ∧
    stmt (builtin "revert" (-19) [ident "m"]) = .error "revert with data" := ⟨rfl, rfl⟩
/-- Mutant: a user function named `assert` is read as the builtin. -/
theorem user_assert_refused : stmt (builtin "assert" (-3) [ident "c"]) =
      .ok [.assert (.name "c")] ∧
    (stmt (builtin "assert" 3 [ident "c"])).isOk = false := ⟨rfl, rfl⟩
/-- Mutant: an `unchecked` block is read as a checked one. -/
theorem unchecked_block : stmt (nd "UncheckedBlock" [("statements", list [])]) =
    .ok [.block [.unchecked []]] := rfl
/-- Mutant: `break` is read as `continue`. -/
theorem break_read : stmt (nd "Break" []) = .ok [.brk] := rfl
-- Mutant: `<=` is read as a compound assignment.
#guard (stmt (assign "+=" (ident "a") (ident "b"))).isOk
#guard refusal (stmt (assign "<=" (ident "a") (ident "b"))) == "assignment operator"
-- Mutant: the statement reader refuses narrow locals.
def narrowDecl : Json := nd "VariableDeclarationStatement" [("declarations",
  list [nd "VariableDeclaration" [("name", "x"), ("typeName", elem "uint8")]])]
#guard match Shared.statements narrowDecl with
  | .ok [.decl (.named "uint8") "x" none] => true | _ => false

/-! ## A defect of the original

solc 0.8.34 resolves `a.push(x)` on `address[] a`, `uint256 x`, under
`using L for address[];`, to the library's `push(address[] storage, uint256)`: the member's
`referencedDeclaration` is that function's positive identity. The reader never looks at it.
-/

/-- A member call `a.push(x)` is read as the builtin `push` whatever declaration `id` it
refers to, a user's library function included. -/
theorem library_push_read_as_builtin (id : Int) : stmt (nd "ExpressionStatement" [("expression",
    call (nd "MemberAccess" [("memberName", "push"), ("referencedDeclaration", id),
      ("expression", ident "a" "address[] storage ref")]) [ident "x"])]) =
    .ok [.call (.field (.name "a") "push") [.name "x"]] := rfl

/-! ## Functions and contracts -/

def param (x : String) : Json :=
  Json.mkObj [("parameters", list [nd "VariableDeclaration" [("name", x), ty "uint256"]])]
/-- Mutant: an unnamed parameter is given a fresh name. -/
theorem unnamed_parameter_refused : params (param "") false "r" = .error "unnamed parameter" ∧
    params (param "") true "r" = .ok [("r0", uint)] := ⟨rfl, rfl⟩
/-- Mutant: the reader drops every specification. -/
theorem reader_specification : reader.specification = specification := rfl
def fn (mutability : String) (mods : List Json) (body : List Json := []) : Json :=
  let none := Json.mkObj [("parameters", list [])]
  nd "FunctionDefinition" [("kind", "function"), ("name", "f"), ("stateMutability", mutability),
    ("modifiers", list mods), ("parameters", none), ("returnParameters", none),
    ("body", block body)]
-- Mutant: a payable function is read as nonpayable.
#guard match Shared.function reader (fn "payable" []) "" with
  | .ok ("f", d) => d.payable | _ => false
/-- Mutant: the modifiers of a function are ignored. -/
theorem modifiers_refused :
    Shared.function reader (fn "payable" ["m"]) "" = .error "constructor or modifiers" := rfl
def ctr (nodes : List Json) (bases : List Json := [])
    (kind : String := "ContractDefinition") : Json :=
  nd kind [("contractKind", "contract"), ("baseContracts", list bases), ("nodes", list nodes)]
def root (loc : String) : Json := nd "VariableDeclaration" [
  ("name", "x"), ("mutability", "mutable"),
  ("storageLocation", loc), ("typeName", elem "uint256"), ("value", lit "5")]
-- Mutant: the initializer of a state variable is dropped.
#guard match contract reader (ctr [root "default"]) with
  | .ok c => (match c.inits with | [("x", .num 5)] => true | _ => false)
  | .error _ => false
-- Mutant: a transient variable is read as storage.
#guard refusal (contract reader (ctr [root "transient"])) == "transient storage"
-- Mutant: another node kind is read as a contract.
#guard refusal (contract reader (ctr [root "default"] (kind := "Other"))) ==
  "compact verifier: expected contract definition"
/-- Mutant: the base contracts are ignored. -/
theorem bases_refused : contract reader (ctr [] ["B"]) = .error "inheritance or interface" := rfl

/-! ## Metadata -/

def prefixed : String × Json := ("prefix", true)
-- Mutants: the prefix flag is not required; the metadata check is skipped.
#guard (checkedExpression (unary "-" (ident "x") [prefixed])).isOk
#guard refusal (checkedExpression (unary "-" (ident "x") [])) ==
  "unary expression lacks its prefix flag"
-- Mutant: an operator bound to a user function is read as the builtin one.
#guard refusal (checkedExpression (unary "-" (ident "x") [prefixed, ("function", (3 : Int))])) ==
  "compact verifier: unsupported operator alias"
def ret (x : Json) : Json := nd "Return" [("expression", x)]
-- Mutant: the metadata check of a statement is skipped.
#guard (checkedStatements (ret (unary "-" (ident "x") [prefixed]))).isOk
#guard !(checkedStatements (ret (unary "-" (ident "x") []))).isOk
-- Mutant: the metadata check of a function is skipped.
#guard !(Shared.function reader (fn "pure" [] [ret (unary "-" (ident "x") [])]) "").isOk

/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.returns_reserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms returns_reserved
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.invariant_specified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms invariant_specified
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.width_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms width_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.composed_expression' depends on axioms: [propext] -/
#guard_msgs in #print axioms composed_expression
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.values_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values_arity
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.discarded_env_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms discarded_env_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.compound_tuple_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms compound_tuple_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.tuple_reader_statements' depends on axioms: [propext] -/
#guard_msgs in #print axioms tuple_reader_statements
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.memory_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memory_local
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.nested_storage_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nested_storage_local
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.location_mismatch_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms location_mismatch_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.state_local_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms state_local_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.memory_reader_statements' depends on axioms: [propext] -/
#guard_msgs in #print axioms memory_reader_statements
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.nested_allocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nested_allocation
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.named_allocation_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms named_allocation_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.malformed_array_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms malformed_array_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.null_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms null_absent
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.bool_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bool_prim
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.payable_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payable_param
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.mapping_spelling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mapping_spelling
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.key_marker' does not depend on any axioms -/
#guard_msgs in #print axioms key_marker
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.payable_marker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms payable_marker
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.payable_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payable_local
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.percent_precedence' does not depend on any axioms -/
#guard_msgs in #print axioms percent_precedence
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.if_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms if_branches
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.for_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms for_update
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.decrement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decrement
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.revert_data_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms revert_data_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.user_assert_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms user_assert_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.unchecked_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unchecked_block
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.break_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms break_read
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.library_push_read_as_builtin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms library_push_read_as_builtin
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.unnamed_parameter_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unnamed_parameter_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.reader_specification' depends on axioms: [propext] -/
#guard_msgs in #print axioms reader_specification
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.modifiers_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms modifiers_refused
/-- info: 'Solidity.Examples.MutationKills.ExecutableAst.bases_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bases_refused

end Solidity.Examples.MutationKills.ExecutableAst
