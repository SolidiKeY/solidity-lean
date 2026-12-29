import Solidity.Calculus.Closers
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.Import

/-!
# Library calls and `using for`

Is the target or the effect of a library call solc's? Two readers of a call are attacked.
`solc_import` (`Solidity/Frontend/SolcJson`) reads the tree solc resolved and runs the function's
body in the caller; the source semantics (`Solidity/Source`) resolves the call itself, tried here as
`try … catch Error(string memory)`; it refuses `return L.f(x)`. Not attacked: the fragments
`solc_world_library` and `Frontend/LibraryTryImport.lean`. solc is the pinned 0.8.38 (`1835d247`);
its programs ran on `@ethereumjs/evm` (Osaka, optimizer off, both pipelines).

## Finding 1. A `public` library function works on the caller's memory (`calculus`)

**Rule.** A call of a `public` or `external` library function is a `DELEGATECALL`: a `memory`
argument is ABI-encoded and the function changes its own copy. **Claim.** `extensionCalls`
(`Solidity/Language/FeatureInfo.lean:700`): "external library calls require their own world/storage
abstraction", and `externalLibraryCalls` (737): "General library arguments … remain unsupported", so
the import should not take one for an internal call. **Culprit.**
`Solidity/Frontend/SolcJson/Body.lean:1451` (`isExternalMember`) looks for ` external` in solc's
type string; that of `L.set` is `function (uint256[] memory) pure`, so `call` prints it as an
internal call. **Witness.** `memoryArg()` below returns 0 (both pipelines); the import returns 7
(`memory_shared_viaIR`, `memory_shared_legacy`), and the calculus derives `r == 7` (`calculus`).
**Suggested fix.** Refuse a call, from outside the library, of a `public` or `external` library
function with a `memory` parameter or result, or copy both.

## Finding 2. A member that is not unique (`contract_candidates`, `address_candidates`)

**Rule.** solc looks among the type's own members and the bound functions together, and refuses a
call that two of them fit: `Member "transfer" not unique after argument-dependent lookup`.
**Culprit.** `Solidity/Source/LibraryTyping.lean:42` (`libraryOverloads`) does not read the type's
own members. **Witness.** The call runs the library's function where the type has a contract
function, `transfer`, `push` or a struct member of that name; solc refuses all four texts.
**Suggested fix.** Refuse a bound call whose name is a member of the receiver's type that fits.

## Finding 3. A library calls itself externally (`throughThis`, `throughName`)

**Rule.** solc refuses `this.f(a)` in a library (`Member "f" not found or not visible`) and `L.f(a)`
in `L` (`Libraries cannot call their own functions externally`). **Culprit.** `Typed.inferN` gives
`this` in a library a contract type (`Solidity/Source/Infer.lean:191`; the call resolves at 395),
and `libraryOverloads` does not check the scope. **Witness.** Both texts are accepted; `this.f(1)`
in `L` runs `C.f`, a function `L` does not name. **Suggested fix.** Refuse both.

Findings 2 and 3 are about texts solc refuses, so neither shows a compiled program run wrongly.

## What was attacked

Each item gives solc's rule, then the check over the import, then that over the source semantics.

1. An internal function gets the caller's reference; assigning its parameter moves only its own
   pointer. `storage_pointer`; the internal call is refused.
2. A `public` function gets storage by reference and memory by copy, and its revert undoes its
   writes. Finding 1, for memory only; `storageRef`, for storage only.
3. `msg` and `address(this)` are the caller's. `context_kept` and `context`, without `msg.value`:
   not checked over the import, and refused.
4. The receiver has the directive's type, converts to the first parameter, and one overload fits.
   `overload_resolved`, for exact types only; `overloads`, `one`.
5. A list binds its functions alone. `listed_function`; refused.
6. The type's own members compete with the bound functions. `builtin_name`; finding 2.
7. The receiver runs once, and first via IR and for a `public` function. `receiver_once`; `order`.
8. A directive holds in its contract, not in a derived one. solc resolves it for the import; `one`.

Known and not repeated: legacy runs the arguments of an attached internal function before its
receiver (`RedTeam/Frontend/AttachedCallLegacy`). For the source semantics the theorems are about
resolution, and the runs are `#guard`s, as in the other files over `RedTeam/Source/Run`.

## The imported text

SHA-256 `02f5121b…`. `Tree.unit` is the tree `scripts/solc-ast.mjs --via-ir` writes for it, without
the source positions and `typeIdentifier`, `line`, `constant`, `functionSelector`, an empty `names`
and a false `stateVariable`.

```solidity
pragma solidity ^0.8.38;
library L {
  struct T { uint v; }
  function set(uint[] memory a) public pure { a[0] = 7; }
  function put(T storage a, T storage b) internal { a = b; a.v = 7; }
  function ctx() internal view returns (address, address) { return (msg.sender, address(this)); }
  function o(uint a) internal pure returns (uint) { return a + 1; }
  function o(int) internal pure returns (uint) { return 2; }
  function push(uint[] storage a, uint x, uint y) internal { a.push(x + y); }
  function j(uint a, uint b) internal pure returns (uint) { return a * 10 + b; }
}
library M { function o(uint a) internal pure returns (uint) { return a + 4; } }
contract C {
  using L for *;
  L.T s; L.T t; uint[] xs; uint n;
  function i() internal returns (uint) { return ++n; }
  function memoryArg() public pure returns (uint) {
    uint[] memory a = new uint[](1); L.set(a); return a[0]; }
  function storageArg() public returns (uint) { s.v = 1; s.put(t); return s.v * 10 + t.v; }
  function context() public view returns (bool) {
    (address a, address b) = L.ctx(); return a == msg.sender && b == address(this); }
  function overload(uint x, int y) public pure returns (uint) { return x.o() * 10 + y.o(); }
  function native() public returns (uint) { xs.push(3); xs.push(4, 5); return xs[0] * 10 + xs[1]; }
  function order() public returns (uint) { return i().j(i()); }
}
contract D {
  using {M.o} for uint;
  function o(uint) public pure returns (uint) { return 9; }
  function listed(uint x) public pure returns (uint) { return x.o(); }
}
```
-/

namespace Solidity.HuntLibraryCalls

open Lean (Json)

/-! ## The fixture: solc's syntax tree, node by node -/

namespace Tree

def node (kind type : String) (fields : List (String × Json)) : Json := .mkObj <|
  [("nodeType", .str kind), ("src", .str "0:0:0")] ++
  (if type == "" then [] else [("typeDescriptions", .mkObj [("typeString", .str type)])]) ++ fields
def list (js : List Json) : Json := .arr js.toArray
def U := "uint256"
def elem (name type : String) := node "ElementaryTypeName" type [("name", .str name)]
def uint := elem "uint" U
def addrName := elem "address" ""
def addr := node "ElementaryTypeName" "address"
  [("name", .str "address"), ("stateMutability", .str "nonpayable")]
def array (base : Json) (type : String) := node "ArrayTypeName" type [("baseType", base)]
def uints := array uint "uint256[]"
def path (name : String) (ref : Nat) :=
  node "IdentifierPath" "" [("name", .str name), ("referencedDeclaration", ref)]
def user (name : String) (ref : Nat) (type : String) :=
  node "UserDefinedTypeName" type [("pathNode", path name ref), ("referencedDeclaration", ref)]
def var (name : String) (id : Nat) (location : String) (type : Json) := node "VariableDeclaration"
  (((type.getObjVal? "typeDescriptions").bind
    (·.getObjValAs? String "typeString")).toOption.getD "")
  [("id", id), ("mutability", .str "mutable"), ("name", .str name),
   ("storageLocation", .str location), ("typeName", type), ("visibility", .str "internal")]
def state (name : String) (id : Nat) (type : Json) :=
  (var name id "default" type).setObjVal! "stateVariable" true
def u (name : String) (id : Nat) := var name id "default" uint
def ident (name : String) (ref : Int) (type : String) :=
  node "Identifier" type [("name", .str name), ("referencedDeclaration", .num ref)]
def num (n : Nat) := node "Literal" s!"int_const {n}"
  [("kind", .str "number"), ("value", .str s!"{n}")]
def index (a i : Json) (type : String) :=
  node "IndexAccess" type [("baseExpression", a), ("indexExpression", i)]
/-- `ref` is 0 for a member that names no declaration. -/
def member (e : Json) (name : String) (ref : Nat) (type : String) := node "MemberAccess" type <|
  [("expression", e), ("memberName", .str name)] ++
  if ref = 0 then [] else [("referencedDeclaration", (ref : Json))]
def assign (a b : Json) (type : String) := node "Assignment" type
  [("leftHandSide", a), ("operator", .str "="), ("rightHandSide", b)]
def compare (common : String) (a : Json) (op : String) (b : Json) (type : String) :=
  node "BinaryOperation" type [("commonType", .mkObj [("typeString", .str common)]),
    ("leftExpression", a), ("operator", .str op), ("rightExpression", b)]
def binary (a : Json) (op : String) (b : Json) (type : String) := compare type a op b type
def equal (a b : Json) (common : String) := compare common a "==" b "bool"
def incr (a : Json) (type : String) := node "UnaryOperation" type
  [("operator", .str "++"), ("prefix", true), ("subExpression", a)]
def call (kind : String) (f : Json) (args : List Json) (type : String) := node "FunctionCall" type
  [("arguments", list args), ("expression", f), ("kind", .str kind), ("tryCall", false)]
def run := call "functionCall"
def conv := call "typeConversion"
def tuple (es : List Json) (type : String) := node "TupleExpression" type
  [("components", list es), ("isInlineArray", false)]
def toType (t : Json) (type : String) := node "ElementaryTypeNameExpression" type [("typeName", t)]
def newT (t : Json) (type : String) := node "NewExpression" type [("typeName", t)]
def eval (e : Json) := node "ExpressionStatement" "" [("expression", e)]
def ret (e : Json) := node "Return" "" [("expression", e)]
def decl (vars : List Json) (e : Json) := node "VariableDeclarationStatement" ""
  [("declarations", list vars), ("initialValue", e)]
def params (ps : List Json) := node "ParameterList" "" [("parameters", list ps)]
def fn (name : String) (id : Nat) (visibility mutability : String) (ps rs body : List Json) :=
  node "FunctionDefinition" "" [("body", node "Block" "" [("statements", list body)]), ("id", id),
    ("kind", .str "function"), ("name", .str name), ("parameters", params ps),
    ("returnParameters", params rs), ("stateMutability", .str mutability),
    ("visibility", .str visibility)]
def struct (name : String) (id : Nat) (full : String) (ms : List Json) := node "StructDefinition" ""
  [("canonicalName", .str full), ("id", id), ("members", list ms), ("name", .str name),
   ("visibility", .str "public")]
def usingAll (name : String) (ref : Nat) :=
  node "UsingForDirective" "" [("global", false), ("libraryName", path name ref)]
def usingList (name : String) (ref : Nat) (type : Json) := node "UsingForDirective" ""
  [("functionList", list [.mkObj [("function", path name ref)]]), ("global", false),
   ("typeName", type)]
def contract (kind name : String) (id : Nat) (nodes : List Json) := node "ContractDefinition" ""
  [("canonicalName", .str name), ("contractKind", .str kind), ("id", id), ("name", .str name),
   ("nodes", list nodes)]

def pragma : List Json := ["solidity", "^", "0.8", ".38"]
def unit : Json := node "SourceUnit" "" [("id", 315), ("nodes", list [
node "PragmaDirective" "" [("literals", list pragma)],
contract "library" "L" 111 [
  struct "T" 4 "L.T" [u "v" 3], fn "set" 17 "public" "pure" [var "a" 7 "memory" uints] [] [eval
    (assign (index (ident "a" 7 "uint256[] memory") (num 0) U) (num 7) U)], fn "put" 37 "internal"
    "nonpayable" [var "a" 20 "storage" (user "T" 4 "struct L.T"), var "b" 23 "storage" (user "T" 4
    "struct L.T")] [] [eval (assign (ident "a" 20 "struct L.T storage pointer") (ident "b" 23
    "struct L.T storage pointer") "struct L.T storage pointer"), eval (assign (member (ident "a" 20
    "struct L.T storage pointer") "v" 3 U) (num 7) U)], fn "ctx" 53 "internal" "view" [] [var "" 40
    "default" addr, var "" 42 "default" addr] [ret (tuple [(member (ident "msg" (-15) "msg")
    "sender" 0 "address"), (conv (toType addrName "type(address)") [(ident "this" (-28)
    "library L")] "address")] "tuple(address,address)")], fn "o" 65 "internal" "pure" [u "a" 55] [u
    "" 58] [ret (binary (ident "a" 55 U) "+" (num 1) U)], fn "o" 75 "internal" "pure" [var "" 67
    "default" (elem "int" "int256")] [u "" 70] [ret (num 2)], fn "push" 94 "internal" "nonpayable"
    [var "a" 78 "storage" uints, u "x" 80, u "y" 82] [] [eval (run (member (ident "a" 78
    "uint256[] storage pointer") "push" 0 "function (uint256[] storage pointer,uint256)") [(binary
    (ident "x" 80 U) "+" (ident "y" 82 U) U)] "tuple()")], fn "j" 110 "internal" "pure" [u "a" 96,
    u "b" 98] [u "" 101] [ret (binary (binary (ident "a" 96 U) "*" (num 10) U) "+" (ident "b" 98 U)
    U)]],
contract "library" "M" 124 [
  fn "o" 123 "internal" "pure" [u "a" 113] [u "" 116] [ret (binary (ident "a" 113 U) "+" (num 4)
    U)]],
contract "contract" "C" 288 [
  usingAll "L" 111, state "s" 129 (user "L.T" 4 "struct L.T"), state "t" 132 (user "L.T" 4
    "struct L.T"), state "xs" 135 uints, state "n" 137 uint, fn "i" 146 "internal" "nonpayable" []
    [u "" 140] [ret (incr (ident "n" 137 U) U)], fn "memoryArg" 173 "public" "pure" [] [u "" 149]
    [decl [var "a" 155 "memory" uints] (run (newT uints
    "function (uint256) pure returns (uint256[] memory)") [num 1] "uint256[] memory"), eval (run
    (member (ident "L" 111 "type(library L)") "set" 17 "function (uint256[] memory) pure") [(ident
    "a" 155 "uint256[] memory")] "tuple()"), ret (index (ident "a" 155 "uint256[] memory") (num 0)
    U)], fn "storageArg" 199 "public" "nonpayable" [] [u "" 176] [eval (assign (member (ident "s"
    129 "struct L.T storage ref") "v" 3 U) (num 1) U), eval (run (member (ident "s" 129
    "struct L.T storage ref") "put" 37
    "function (struct L.T storage pointer,struct L.T storage pointer)") [(ident "t" 132
    "struct L.T storage ref")] "tuple()"), ret (binary (binary (member (ident "s" 129
    "struct L.T storage ref") "v" 3 U) "*" (num 10) U) "+" (member (ident "t" 132
    "struct L.T storage ref") "v" 3 U) U)], fn "context" 225 "public" "view" [] [var "" 202
    "default" (elem "bool" "bool")] [decl [var "a" 205 "default" addr, var "b" 207 "default" addr]
    (run (member (ident "L" 111 "type(library L)") "ctx" 53
    "function () view returns (address,address)") [] "tuple(address,address)"), ret (binary (equal
    (ident "a" 205 "address") (member (ident "msg" (-15) "msg") "sender" 0 "address") "address")
    "&&" (equal (ident "b" 207 "address") (conv (toType addrName "type(address)") [(ident "this"
    (-28) "contract C")] "address") "address") "bool")], fn "overload" 245 "public" "pure" [u "x"
    227, var "y" 229 "default" (elem "int" "int256")] [u "" 232] [ret (binary (binary (run (member
    (ident "x" 227 U) "o" 65 "function (uint256) pure returns (uint256)") [] U) "*" (num 10) U) "+"
    (run (member (ident "y" 229 "int256") "o" 75 "function (int256) pure returns (uint256)") [] U)
    U)], fn "native" 274 "public" "nonpayable" [] [u "" 248] [eval (run (member (ident "xs" 135
    "uint256[] storage ref") "push" 0 "function (uint256[] storage pointer,uint256)") [num 3]
    "tuple()"), eval (run (member (ident "xs" 135 "uint256[] storage ref") "push" 94
    "function (uint256[] storage pointer,uint256,uint256)") [num 4, num 5] "tuple()"), ret (binary
    (binary (index (ident "xs" 135 "uint256[] storage ref") (num 0) U) "*" (num 10) U) "+" (index
    (ident "xs" 135 "uint256[] storage ref") (num 1) U) U)], fn "order" 287 "public" "nonpayable"
    [] [u "" 277] [ret (run (member (run (ident "i" 146 "function () returns (uint256)") [] U) "j"
    110 "function (uint256,uint256) pure returns (uint256)") [(run (ident "i" 146
    "function () returns (uint256)") [] U)] U)]],
contract "contract" "D" 314 [
  usingList "M.o" 123 uint, fn "o" 301 "public" "pure" [u "" 293] [u "" 296] [ret (num 9)], fn
    "listed" 313 "public" "pure" [u "x" 303] [u "" 306] [ret (run (member (ident "x" 303 U) "o" 123
    "function (uint256) pure returns (uint256)") [] U)]]])]

/-- The header `scripts/solc-ast.mjs` writes, for the pipeline `viaIR`. -/
def header (viaIR : Bool) : Json := .mkObj [
  ("solcVersion", .str "0.8.38+commit.1835d247.Emscripten.clang"), ("solkeyCommit", .str "unknown"),
  ("sourceSha256", .str "02f5121ba64f282b855814e44375399675175024b30f35c33e9b557607221594"),
  ("source", .str "LibraryCalls.sol"), ("provenanceVersion", 1),
  ("compilerFile", .str "soljson-v0.8.38+commit.1835d247.js"),
  ("compilerSha256", .str "6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390"),
  ("validationStage", .str "analysis"), ("acceptedPragmas", list [list pragma]),
  ("settings", .mkObj [("viaIR", viaIR), ("evmVersion", .str "osaka"),
    ("optimizer", .mkObj [("enabled", false), ("runs", 200)]), ("libraries", .mkObj []),
    ("remappings", list []),
    ("outputSelection", .mkObj [("*", .mkObj [("", list [.str "ast"])])])])]

end Tree

open Lean Elab Command in
/-- `solc_import` of the fixture, which it reads from a file: a temporary one. -/
def importUnit (viaIR : Bool) (name : Lean.Name) : CommandElabM Unit := do
  let text := (Json.mkObj [("header", Tree.header viaIR), ("ast", Tree.unit)]).compress
  IO.FS.withTempFile fun _ file => do
    IO.FS.writeFile file text
    let digest := (Frontend.fnv1a64 text.toUTF8).toNat
    elabCommand (← `(solc_import $(quote file.toString) hash $(quote digest)
      as $(mkIdent name) testing))

run_cmd importUnit true `Solidity.HuntLibraryCalls.ViaIR.C
run_cmd importUnit true `Solidity.HuntLibraryCalls.ViaIR.D
run_cmd importUnit false `Solidity.HuntLibraryCalls.Legacy.C
/-! ## The import (`solc_import`) -/

section Import

open scoped Solidity.Scoped

/-- The program succeeds from the initial state. -/
def runs {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Bool := (Prog.run (State.init C) P).isOk

/-- The initial state with distinct, nonzero addresses for the contract (7) and the sender (2). -/
def distinct (C : Contract) : State C [] :=
  { State.init C with tx := { selfAddress := ⟨7, rfl⟩, msgSender := ⟨2, rfl⟩ } }

/-- The functions of the contract `C`, in order. -/
def ofC : List String := ["i", "memoryArg", "storageArg", "context", "overload", "native", "order"]

/-- The three reports have a row for each function of `C` and of `D`, and every row is elaborated. -/
theorem imported : ViaIR.C.report.map (·.name) = ofC ∧ Legacy.C.report.map (·.name) = ofC ∧
    ViaIR.D.report.map (·.name) = ["o", "listed"] ∧
    (ViaIR.C.report ++ ViaIR.D.report ++ Legacy.C.report).all (·.status == .elaborated) = true := by
  decide +kernel

/-! ### Finding 1: a `public` library function works on the caller's memory -/

/-- Actual: `memoryArg()` returns 7 (solc: 0). -/
theorem memory_shared_viaIR : runs (sol[ViaIR.C]{ uint r = memoryArg(); assert(r == 7); }) := by
  decide +kernel
theorem memory_shared_legacy : runs (sol[Legacy.C]{ uint r = memoryArg(); assert(r == 7); }) := by
  decide +kernel
/-- solc's answer fails in the model. -/
theorem not_solc : (Prog.run (State.init ViaIR.C) (sol[ViaIR.C]{
    uint r = memoryArg(); assert(r == 0); })).halt? = some .panic := by decide +kernel

local instance : InContract := ⟨ViaIR.C⟩
/-- Actual: the calculus derives it, from every state. -/
theorem calculus : ⊢ dl!{ ⟨ uint r = memoryArg(); ⟩ r == 7 } := by sol_prove

/-! ### What agrees with solc -/

/-- (1) `put` assigns its own storage pointer: `s` keeps 1, `t` gets 7. -/
theorem storage_pointer : runs (sol[ViaIR.C]{ uint r = storageArg(); assert(r == 17); }) := by
  decide +kernel
/-- (3) `msg.sender` and `address(this)` in `L.ctx` are the caller's, where the two differ. -/
theorem context_kept : (Prog.run (distinct ViaIR.C)
    (sol[ViaIR.C]{ bool r = context(); assert(r); })).isOk := by decide +kernel
/-- (4) `x.o()` is `L.o(uint)`, 3 at 2, and `y.o()` is `L.o(int)`, 2 everywhere. -/
theorem overload_resolved : runs (sol[ViaIR.C]{ uint r = overload(2, 2); assert(r == 32); }) := by
  decide +kernel
/-- (6) `xs.push(3)` is the builtin, `xs.push(4, 5)` is `L.push`. -/
theorem builtin_name : runs (sol[ViaIR.C]{ uint r = native(); assert(r == 39); }) := by
  decide +kernel
/-- (7) Via IR the receiver runs first, once.  (Legacy: `RedTeam/Frontend/AttachedCallLegacy`.) -/
theorem receiver_once : runs (sol[ViaIR.C]{ uint r = order(); assert(r == 12 && n == 2); }) := by
  decide +kernel
/-- (5) `using {M.o} for uint` binds `M.o` alone, not `L.o` nor the contract's own `o`. -/
theorem listed_function : runs (sol[ViaIR.D]{ uint r = listed(1); assert(r == 5); }) := by
  decide +kernel

end Import

/-! ## The source semantics (`Solidity/Source`) -/

namespace Text

open Solidity.Examples.RedTeam.Source Solidity.Source
open Solidity.Roadmap (Outcome Pipeline)

/-- The checked parser reads `src` and the source elaborator refuses it. -/
def refused (src : String) : Bool :=
  match Frontend.Checked.parse src.toUTF8.toList with
  | .error _ => false
  | .ok u => (elaborate (resolveUnit { pipeline := .viaIR } u)).isNone

/-- `C` deploys and `calls` return `results`, under both pipelines. -/
def returns (src : String) (calls : List Call) (results : List Nat) : Bool :=
  [Pipeline.legacy, .viaIR].all (run · src "C" calls == some (.success [] :: results.map ret))

/-- `C` with `members` and `function g(params) { try call returns (uint r) { return r; } … }`. -/
def attempt (members params call : String) : String :=
  "contract C { " ++ members ++ " function g(" ++ params ++ ") public returns (uint) { try " ++
  call ++ " returns (uint r) { return r; } catch Error(string memory) { return 0; } } }"

/-! ### Finding 2: a member that is not unique -/

def onContract : String :=
  "interface I { function f() external returns (uint); }
   library L { function f(I) public pure returns (uint) { return 41; } }" ++
  attempt "using L for I;" "I x" "x.f()"
def onAddress : String :=
  "library L { function transfer(address payable, uint a) public pure returns (uint) {
     return a; } }" ++
  attempt "using L for address payable;" "address payable x" "x.transfer(41)"
def onArray : String :=
  "library L { function push(uint[] storage, uint a) public pure returns (uint) { return a; } }" ++
  attempt "using L for uint[]; uint[] a;" "" "a.push(41)"
def onStruct : String :=
  "library L { struct T { uint f; }
     function f(T storage) public pure returns (uint) { return 41; } }" ++
  attempt "using L for L.T; L.T s;" "" "s.f()"

/-- The functions the model may call for `x.f(…)` in `C`, where `x : σ`: those of the bound
libraries, and those of the contract `σ` names. -/
def candidates (src : String) (σ : STy) (f : String) (args : List STy) :
    List Source.Decl × List Source.Decl :=
  match Frontend.Checked.parse src.toUTF8.data.toList with
  | .error _ => ([], [])
  | .ok u =>
    let E := (resolveUnit { pipeline := .viaIR } u).env
    let Γ : Source.Ctx := { env := E, scope := some "C", locals := [("x", σ)] }
    (Γ.libraryOverloads (.ident "x") f (σ :: args), match σ with
      | .contract dn => extOverloads E Γ.isBase Γ.mapFree dn f args
      | _ => [])

/-- Two functions fit `x.f()`, `L.f` and `I.f`, and the rule of the model asks only that the
library's be unique. -/
theorem contract_candidates :
    let c := candidates onContract (.contract ⟨none, "I"⟩) "f" []
    (c.1.map (·.scope), c.2.map (·.scope)) = ([some "L"], [some "I"]) := by decide +kernel
/-- `L.transfer` is the target although `address payable` has its own `transfer`. -/
theorem address_candidates :
    ((candidates onAddress (.address true) "transfer" [.int IntTy.u256]).1.map (·.scope)) =
      [some "L"] ∧ addressMemberStatus "transfer" = some (.admitted "sendTransfer") := by
  decide +kernel

#guard returns onContract [⟨"g(address)", 0, [3]⟩] [41]
#guard returns onAddress [⟨"g(address)", 0, [3]⟩] [41]
#guard returns onArray [⟨"g()", 0, []⟩] [41]
#guard returns onStruct [⟨"g()", 0, []⟩] [41]

/-! ### Finding 3: a library calls itself externally -/

def throughThis : String :=
  "library L {
     function f(uint a) external pure returns (uint) { return a + 1; }
     function k(uint a) public returns (uint) { return this.f(a); } }" ++
  attempt "function f(uint a) external pure returns (uint) { return a + 70; }" "" "L.k(1)"
def throughName : String :=
  "library L {
     function f(uint a) external pure returns (uint) { return a + 1; }
     function k(uint a) public returns (uint) {
       try L.f(a) returns (uint r) { return r; } catch Error(string memory) { return 0; } } }" ++
  attempt "" "" "L.k(1)"

#guard returns throughThis [⟨"g()", 0, []⟩] [71]
#guard returns throughName [⟨"g()", 0, []⟩] [2]

/-! ### What agrees with solc -/

/-- (1), (2) The library writes the caller's storage; its revert undoes the write. -/
def storageRef : String :=
  "library L { struct T { uint v; }
     function p(T storage a, uint x) public returns (uint) {
       a.v = x; require(x < 9, \"big\"); return a.v; } }
   contract C { using L for L.T; L.T s;
     function g(uint x) public returns (uint) {
       try s.p(x) returns (uint r) { return r; }
       catch Error(string memory) { return 100 + s.v; } } }"
#guard returns storageRef [⟨"g(uint256)", 0, [3]⟩, ⟨"g(uint256)", 0, [9]⟩] [3, 103]

/-- (3) A `public` library function keeps the caller's `msg.sender` and `this`. -/
def context : String :=
  "library L { function s() public view returns (address, address) {
     return (msg.sender, address(this)); } }
   contract C { function g() public returns (bool) {
     try L.s() returns (address a, address b) { return a == msg.sender && b == address(this); }
     catch Error(string memory) { return false; } } }"
#guard returns context [⟨"g()", 0, []⟩] [1]
-- (3) solc accepts `msg.value` here; the model refuses it.
#guard refused ("library L { function s() public view returns (uint) { return msg.value; } }" ++
  attempt "" "" "L.s()")

/-- (4) Overloads of the bound argument, and its conversion under `using L for *`. -/
def overloads : String → String → String := fun params call =>
  "library L { function o(uint) public pure returns (uint) { return 1; }
     function o(uint8) public pure returns (uint) { return 2; }
     function o(int) public pure returns (uint) { return 3; }
     function w(uint a) public pure returns (uint) { return a; } }" ++
  attempt "using L for *;" params call
#guard returns (overloads "uint x" "x.o()") [⟨"g(uint256)", 0, [5]⟩] [1]
#guard returns (overloads "int x" "x.o()") [⟨"g(int256)", 0, [5]⟩] [3]
#guard returns (overloads "uint8 x" "x.w()") [⟨"g(uint8)", 0, [5]⟩] [5]
-- solc: "not unique": `uint8` converts to `uint`.
#guard refused (overloads "uint8 x" "x.o()")

def one := "library L { function f(uint a) public pure returns (uint) { return a + 1; } }"
-- (4) solc: "not found": `using L for uint` binds `uint` alone.
#guard refused (one ++ attempt "using L for uint;" "uint8 x" "x.f()")
-- (5) A list of functions is accepted by solc; the model refuses a call through it.
#guard refused (one ++ attempt "using {L.f} for uint;" "uint x" "x.f()")

-- (1) solc accepts a library call outside `try`, internal or `public`; the model refuses both.
#guard ["internal", "public"].all fun visibility => refused <|
  "library L { function f(uint a) " ++ visibility ++ " pure returns (uint) { return a; } }" ++
  "contract C { function g(uint x) public returns (uint) { return L.f(x); } }"

/-- (7) The receiver runs once and first; `i()` counts. -/
def order : String :=
  "library L { function j(uint a, uint b) public pure returns (uint) { return a * 10 + b; } }" ++
  attempt "using L for uint; uint n; function i() internal returns (uint) { n = n + 1; return n; }"
    "" "i().j(i())"
#guard returns order [⟨"g()", 0, []⟩, ⟨"g()", 0, []⟩] [12, 34]

-- (8) solc: "not found": the directive of `B` is not inherited.
#guard refused (one ++ "contract B { using L for uint; }" ++
    (attempt "" "uint x" "x.f()").replace "contract C" "contract C is B")
-- (8) It binds the body of `B`'s own function, run in `C`.
#guard returns (one ++ (attempt "using L for uint;" "uint x" "x.f()").replace "contract C"
    "contract B" ++ "contract C is B { }") [⟨"g(uint256)", 0, [5]⟩] [6]
-- Control: with the directive in `C` the same call is accepted.
#guard returns (one ++ "contract B { }" ++ (attempt "using L for uint;" "uint x" "x.f()").replace
    "contract C" "contract C is B") [⟨"g(uint256)", 0, [5]⟩] [6]

end Text

open Lean Elab Command in
run_elab do
  for target in [``imported, ``memory_shared_viaIR, ``memory_shared_legacy, ``not_solc, ``calculus,
      ``storage_pointer, ``context_kept, ``overload_resolved, ``builtin_name, ``receiver_once,
      ``listed_function, ``Text.contract_candidates, ``Text.address_candidates] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntLibraryCalls
