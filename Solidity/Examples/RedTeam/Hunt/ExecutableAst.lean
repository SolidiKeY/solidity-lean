import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Semantics.RunFuel
import Solidity.Syntax.Splice
import Solidity.Tools.DirectRuntime

/-!
# Executable-reader hunt: an attached `push` was read as the array's own

**Finding (repaired).** The statement step of `Solidity/Frontend/ExecutableAst/Shared/Translate.lean`
selects the array builtins `push` and `pop` by the member's *name* only. solc records in
`referencedDeclaration` that a call is a library function attached by `using L for uint[]`; an overload
`push(uint[] storage, address)` is chosen for an address argument, which the builtin of a `uint[]`
does not take. In the model an address is a `uint`, so the elaborator accepts the builtin, and
`DirectRuntime.check` answered `proved` for `f` below.

**Repair.** `Shared.validateMetadata`, which `Shared.function` runs on each function that it has
decoded, refuses a `push` or `pop` callee that is not `Frontend.nativeMember`, the guard of the other
solc reader (`Frontend.isPushCall`). The statement step itself is unchanged.

**Outside source.** solc 0.8.38+commit.1835d247 (`soljson`, sha256 `6c74ffba…4312d390`) accepts

    pragma solidity 0.8.38;
    library L { function push(uint[] storage a, address) internal { a.push(77); a.push(78); } }
    using L for uint[];
    contract W {
      uint[] arr;
      function f() public { uint n = arr.length; arr.push(msg.sender); assert(arr.length == n + 1); }
      function g() public { uint n = arr.length; arr.push(1); assert(arr.length == n + 1); }
    }

and `f()` ends in `Panic(0x01)` on `@ethereumjs/evm` (Cancun, legacy and via IR, optimizer off):
two elements were pushed, not one. `g()`, the control with the builtin, succeeds.

**Witness.** The compiled checks at the end: `f` is refused with the guard's message and gets the
verdict `unsupported`; an attached `pop` is refused with the same message; the builtin `push` and `pop` are still read and
`g` is still `proved`. Why the guard is needed: `kernel_reading` is the statement step's reading of
solc's `arr.push(msg.sender)`, the builtin `push`, whatever declaration the callee names. `W_body` says
that `readBody` is the body of the contract `W`; `model_run` and `calculus` are the model's answer for
it, `solc_run` and `solc_refuted` the answer when `f` calls the function that solc calls (`Resolved`).
No soundness theorem was refuted: the calculus is right about the program that it is given.

## The other points

The functions of `P` below try shadowed names and a name used before its declaration (`shadow`), the
three `for` shapes, tuples with empty places and overlapping targets, increments as values, a
storage reference beside a memory copy, `unchecked` blocks and the arithmetic after them, named
returns, and one node kind that the reader does not know (`inlineAssembly`). Each is refused, or
its run in the model has the outcome listed in `expected`. The runs' outcomes were read off solc's
code on the EVM; the refusals (`.refused`, `.unread`) are the importer's own. An `Outcome` tells returning from failing only: every model error, fuel exhaustion included,
counts as `reverts`. These are compiled checks of
these functions from the fresh state, no general claim; the `assert`s fix the values.
Limits: struct locals are refused (`structRefs`, `structCopy`), so the aliasing runs for an array
only (`arrayRefs`). `outcome` elaborates a call of the function read; the obligations that
`DirectRuntime` builds from it are covered by its verdicts (`verdicts`), which decide neither
`arrayRefs` nor `checkedAfter`. A field that the reader does not know is ignored, not refused
(`futureField`); the finding above is the only case found where such a field changed the meaning.

    contract P {
      struct S { uint a; }
      S s; uint x; uint[] arr; mapping(uint => uint) mp;
      function shadow() public {
        x = 7; uint y = x; uint x = 5; { uint x = x + 1; y += x; } assert(y == 13 && x ==
        5); }
      function noCondition() public pure {
        uint i; for (;;) { i++; if (i == 3) break; } assert(i == 3); }
      function noUpdate() public pure {
        uint i = 9; uint r; for (uint i = 1; i < 4;) { r += i; i++; } assert(i == 9 && r ==
        6); }
      function headDeclaration() public pure {
        uint i = 1; uint r; for (uint i = i; i < 4; i++) { if (i == 2) continue; r += i; }
        assert(i == 1 && r == 4); }
      function emptyPlaces() public pure {
        uint a; uint b; (a, ) = (1, 2); (, b) = (3, 4); assert(a == 1 && b == 4); }
      function overlap() public pure {
        uint a = 1; uint b = 2; (a, b) = (b, a); assert(a == 2 && b == 1); (a, a) = (8, 9);
        assert(a == 8); }
      function overlapIndex() public { (x, mp[x]) = (1, 2); }
      function postfix() public pure { uint i = 1; uint j = i++; }
      function prefix_() public pure { uint i = 1; uint j = ++i; }
      function structRefs() public { S storage p = s; }
      function structCopy() public view { S memory m = s; }
      function arrayRefs() public {
        arr.push(1); uint[] storage p = arr; uint[] memory m = arr; p[0] = 2; assert(m[0] ==
        1 && arr[0] == 2); }
      function wraps() public pure {
        uint8 a = 255; uint r; unchecked { a++; r = r - 1; } assert(a == 0 && r > 5); }
      function checkedAfter() public pure { uint8 a = 255; unchecked { a++; a--; } a++; }
      function explicitReturn() public pure returns (uint r) {
        r = 5; if (r == 5) return r + 1; r = 7; }
      function fallsThrough() public pure returns (uint r) { { uint r = 4; r++; } r += 2; }
      function inlineAssembly() public pure { assembly { } }
    }

`W.ast` and `P.ast` are solc's ASTs of the two contracts (`solc --ast-compact-json W.sol`, then
`P.sol`), written in the notation below without the keys that do not matter to the reader here
(positions, most `id`s, lvalue flags, …). That they agree with solc's output, and the EVM results,
were checked when this file was written; nothing in the repository rechecks them.
-/

namespace Solidity.HuntExecutableAst

open Lean Solidity.Semantics
open Solidity.Frontend.ExecutableAst
open scoped Solidity.Scoped

/-! ## solc's nodes -/

def node (kind : String) (fields : List (String × Json)) : Json :=
  .mkObj (("nodeType", .str kind) :: fields)
def T (identifier spelling : String) : Json :=
  .mkObj [("typeIdentifier", .str identifier), ("typeString", .str spelling)]
def typed (kind : String) (ty : Json) (fields : List (String × Json)) : Json :=
  node kind (("typeDescriptions", ty) :: fields)
def list (js : List Json) : Json := .arr js.toArray
def int (i : Int) : Json := .num (.fromInt i)
def opt (key : String) : Option Json → List (String × Json)
  | some j => [(key, j)]
  | none => []

def u := T "t_uint256" "uint256"
def u8 := T "t_uint8" "uint8"
def b := T "t_bool" "bool"
def unit := T "t_tuple$__$" "tuple()"
def k (n : Nat) := T s!"t_rational_{n}_by_1" s!"int_const {n}"
def arrPtr := T "t_array$_t_uint256_$dyn_storage_ptr"
  "uint256[]"
def arrTy := T "t_array$_t_uint256_$dyn_storage"
  "uint256[]"
def arrRef := T "t_array$_t_uint256_$dyn_storage"
  "uint256[] storage ref"
def attachedPushTy := T "t_function_internal_nonpayable$_t_array$_t_uint256_$dyn_storage_ptr_$_t_address_$returns$__$attached_to$_t_array$_t_uint256_$dyn_storage_ptr_$"
  "function (uint256[] storage pointer,address)"
def addr := T "t_address"
  "address"
def msgTy := T "t_magic_message"
  "msg"
def pushTy := T "t_function_arraypush_nonpayable$_t_array$_t_uint256_$dyn_storage_ptr_$_t_uint256_$returns$__$attached_to$_t_array$_t_uint256_$dyn_storage_ptr_$"
  "function (uint256[] storage pointer,uint256)"
def structPtr := T "t_struct$_S_$4_storage_ptr"
  "struct P.S"
def structTy := T "t_struct$_S_$4_storage"
  "struct P.S"
def mapTy := T "t_mapping$_t_uint256_$_t_uint256_$"
  "mapping(uint256 => uint256)"
def leftHole := T "t_tuple$_t_uint256_$__$"
  "tuple(uint256,)"
def pair12 := T "t_tuple$_t_rational_1_by_1_$_t_rational_2_by_1_$"
  "tuple(int_const 1,int_const 2)"
def rightHole := T "t_tuple$__$_t_uint256_$"
  "tuple(,uint256)"
def pair34 := T "t_tuple$_t_rational_3_by_1_$_t_rational_4_by_1_$"
  "tuple(int_const 3,int_const 4)"
def pairTy := T "t_tuple$_t_uint256_$_t_uint256_$"
  "tuple(uint256,uint256)"
def pair89 := T "t_tuple$_t_rational_8_by_1_$_t_rational_9_by_1_$"
  "tuple(int_const 8,int_const 9)"
def structRef := T "t_struct$_S_$4_storage"
  "struct P.S storage ref"
def structMem := T "t_struct$_S_$4_memory_ptr"
  "struct P.S"
def arrMemPtr := T "t_array$_t_uint256_$dyn_memory_ptr"
  "uint256[]"
def arrLocal := T "t_array$_t_uint256_$dyn_storage_ptr"
  "uint256[] storage pointer"
def arrMem := T "t_array$_t_uint256_$dyn_memory_ptr"
  "uint256[] memory"

def nm (x : String) (declaration : Int) (ty : Json) :=
  typed "Identifier" ty [("name", .str x), ("referencedDeclaration", int declaration)]
def num (n : Nat) := typed "Literal" (k n) [("kind", .str "number"), ("value", .str (toString n))]
def bin (op : String) (l r common ty : Json) := typed "BinaryOperation" ty
  [("operator", .str op), ("leftExpression", l), ("rightExpression", r), ("commonType", common)]
def un (op : String) (isPrefix : Bool) (e ty : Json) := typed "UnaryOperation" ty
  [("operator", .str op), ("prefix", .bool isPrefix), ("subExpression", e)]
def mem (e : Json) (f : String) (declaration : Option Int) (ty : Json) := typed "MemberAccess" ty
  ([("expression", e), ("memberName", .str f)] ++
    opt "referencedDeclaration" (declaration.map int))
def idx (a i ty : Json) := typed "IndexAccess" ty [("baseExpression", a), ("indexExpression", i)]
def asg (op : String) (l r ty : Json) := typed "Assignment" ty
  [("operator", .str op), ("leftHandSide", l), ("rightHandSide", r)]
def tup (es : List Json) (ty : Json) := typed "TupleExpression" ty
  [("components", list es), ("isInlineArray", .bool false)]
def call (f : Json) (args : List Json) (ty : Json) := typed "FunctionCall" ty
  [("expression", f), ("arguments", list args), ("kind", .str "functionCall"),
    ("names", list []), ("tryCall", .bool false)]
def check (e : Json) := call (nm "assert" (-3)
  (T "t_function_assert_pure$_t_bool_$returns$__$" "function (bool) pure")) [e] unit

def el (name : String) (ty : Json) := typed "ElementaryTypeName" ty [("name", .str name)]
def arrOf (base ty : Json) := typed "ArrayTypeName" ty [("baseType", base)]
def mapOf (key value ty : Json) := typed "Mapping" ty [("keyType", key), ("valueType", value)]
def usr (name : String) (id : Int) (ty : Json) := typed "UserDefinedTypeName" ty
  [("referencedDeclaration", int id), ("pathNode", node "IdentifierPath"
    [("name", .str name), ("referencedDeclaration", int id)])]
def var (x : String) (typeName : Json) (location : String) (ty : Json) (isState := false) :=
  typed "VariableDeclaration" ty [("name", .str x), ("typeName", typeName),
    ("storageLocation", .str location), ("stateVariable", .bool isState),
    ("constant", .bool false), ("mutability", .str "mutable")]
def uvar (x : String) := var x (el "uint" u) "default" u
def state (x : String) (typeName ty : Json) := var x typeName "default" ty true

def ex (e : Json) := node "ExpressionStatement" [("expression", e)]
def dec (vars : List Json) (init : Option Json) := node "VariableDeclarationStatement"
  (("declarations", list vars) :: opt "initialValue" init)
def blk (ss : List Json) := node "Block" [("statements", list ss)]
def unchk (ss : List Json) := node "UncheckedBlock" [("statements", list ss)]
def ite (c t : Json) := node "IfStatement" [("condition", c), ("trueBody", t)]
def loop (init cond step : Option Json) (body : Json) := node "ForStatement"
  (("body", body) :: opt "initializationExpression" init ++ opt "condition" cond ++
    opt "loopExpression" step)
def brk := node "Break" []
def cont := node "Continue" []
def ret (e : Json) := node "Return" [("expression", e)]
def asm := node "InlineAssembly" []

def fn (name : String) (id : Int) (mutability : String) (rets body : List Json) :=
  node "FunctionDefinition" [("name", .str name), ("id", int id), ("kind", .str "function"),
    ("visibility", .str "public"), ("stateMutability", .str mutability), ("modifiers", list []),
    ("parameters", node "ParameterList" [("parameters", list [])]),
    ("returnParameters", node "ParameterList" [("parameters", list rets)]), ("body", blk body)]
def struct (name : String) (id : Int) (members : List Json) :=
  node "StructDefinition" [("name", .str name), ("id", int id), ("members", list members)]
def contractNode (name : String) (id : Int) (nodes : List Json) := node "ContractDefinition"
  [("name", .str name), ("id", int id), ("contractKind", .str "contract"),
    ("baseContracts", list []), ("nodes", list nodes)]

/-! ## The finding -/

def popTy := T "t_function_arraypop_nonpayable$_t_array$_t_uint256_$dyn_storage_ptr_$returns$__$attached_to$_t_array$_t_uint256_$dyn_storage_ptr_$"
  "function (uint256[] storage pointer)"
def receiver := nm "arr" 30 arrRef
def sender := mem (nm "msg" (-15) msgTy) "sender" none addr

/-- solc's statement `arr.push(msg.sender);`, but for the declaration that its callee names. -/
def pushCall (callee : Option Int) : Json :=
  ex (call (mem receiver "push" callee attachedPushTy) [sender] unit)

/-- solc's body of `f`. -/
def fBody (callee : Option Int) : List Json := [
  dec [(uvar "n")] (some (mem receiver "length" none u)),
  pushCall callee,
  ex (check (bin "==" (mem receiver "length" none u) (bin "+" (nm "n" 34 u) (num 1)
    u u) u b))]

def W.ast : Json := contractNode "W" 80 [
  state "arr" (arrOf (el "uint" u) arrPtr) arrTy,
  fn "f" 55 "nonpayable" [] (fBody (some 22)),
  fn "g" 79 "nonpayable" [] [
    dec [(uvar "n")] (some (mem receiver "length" none u)),
    ex (call (mem receiver "push" none pushTy) [num 1] unit),
    ex (check (bin "==" (mem receiver "length" none u) (bin "+" (nm "n" 59 u) (num 1)
      u u) u b))]]

def W : Contract := contract!{
  uint[] arr;
  function f() { uint n = arr.length; arr.push(msg.sender); assert(arr.length == n + 1); }
}

/-- The same contract with the call resolved as solc resolves it. -/
def Resolved : Contract := contract!{
  uint[] arr;
  function push_address(address a) { arr.push(77); arr.push(78); }
  function f() { uint n = arr.length; push_address(msg.sender); assert(arr.length == n + 1); }
}

def readBody : List RawStmt :=
  [.decl (.named "uint") "n" (some (.field (.name "arr") "length")),
   .call (.field (.name "arr") "push") [.env .msgSender],
   .assert (.binop .eqB (.field (.name "arr") "length") (.binop .add (.name "n") (.num 1)))]

/-- An expression reader that reads the receiver as `array` and the argument as `value`. -/
def reads (array value : RawExpr) (j : Json) : Except String RawExpr :=
  .ok (if Frontend.J.kind j == "Identifier" then array else value)

/-- The statement step alone: a call of any declaration named `push`, solc's library function 22
included, is read as the builtin `push` of what the receiver and the argument are read as. -/
theorem kernel_reading (declaration : Int) (array value : RawExpr) (stmts types) :
    ControlTuple.statementsStep (reads array value) stmts types (pushCall (some declaration)) =
      .ok [.call (.field array "push") [value]] := by
  -- evaluated by the kernel when the theorem is added; the elaborator's `rfl` gives up earlier
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, read) := (← goal.getType).eq? | throwError "not an equation"
    goal.assign (← Lean.Meta.mkEqRefl read)

theorem W_body : W.funs.map (fun f => (f.1, f.2.body)) = [("f", readBody)] := by rfl

/-- The model: the program so read runs through its `assert`. -/
theorem model_run : (Prog.run (State.init W) (sol[W]{ f(); })).isOk = true := by decide +kernel

/-- solc: the function that it calls pushes twice, and the `assert` panics. -/
theorem solc_run :
    (Prog.run (State.init Resolved) (sol[Resolved]{ f(); })).halt? = some .panic := by
  decide +kernel

/-- The model: by the calculus the program so read does not panic, from any state. That it ends normally is
checked from the initial state only (`model_run`). -/
theorem calculus : ⊨ᶠ dl[W]{ [ f(); ] true } := by sol_auto

/-- solc: the corresponding sequent of `Resolved`, with solc's callee, is false. -/
theorem solc_refuted : ¬ (⊨ᶠ dl[Resolved]{ [ f(); ] true }) := fun h =>
  Modality.afterRunTR_not_panic (h (State.init _)) (by decide +kernel)

/-! ## The other points -/

def P.ast : Json := contractNode "P" 430 [
  struct "S" 4 [(uvar "a")],
  state "s" (usr "S" 4 structPtr) structTy,
  state "x" (el "uint" u) u,
  state "arr" (arrOf (el "uint" u) arrPtr) arrTy,
  state "mp" (mapOf (el "uint" u) (el "uint" u) mapTy) mapTy,
  fn "shadow" 53 "nonpayable" [] [
    ex (asg "=" (nm "x" 9 u) (num 7) u),
    dec [(uvar "y")] (some (nm "x" 9 u)),
    dec [(uvar "x")] (some (num 5)),
    blk [dec [(uvar "x")] (some (bin "+" (nm "x" 28 u) (num 1) u u)), ex (asg "+=" (nm "y" 24 u)
      (nm "x" 32 u) u)],
    ex (check (bin "&&" (bin "==" (nm "y" 24 u) (num 13) u b) (bin "==" (nm "x" 28 u) (num 5) u b)
      b b))],
  fn "noCondition" 76 "pure" [] [
    dec [(uvar "i")] none,
    loop none none none (blk [ex (un "++" false (nm "i" 57 u) u), ite (bin "==" (nm "i" 57 u) (num
      3) u b) (brk)]),
    ex (check (bin "==" (nm "i" 57 u) (num 3) u b))],
  fn "noUpdate" 113 "pure" [] [
    dec [(uvar "i")] (some (num 9)),
    dec [(uvar "r")] none,
    loop (some (dec [(uvar "i")] (some (num 1)))) (some ((bin "<" (nm "i" 87 u) (num 4) u b)))
      none (blk [ex (asg "+=" (nm "r" 84 u) (nm "i" 87 u) u), ex (un "++" false (nm "i" 87 u)
      u)]),
    ex (check (bin "&&" (bin "==" (nm "i" 80 u) (num 9) u b) (bin "==" (nm "r" 84 u) (num 6) u b)
      b b))],
  fn "headDeclaration" 155 "pure" [] [
    dec [(uvar "i")] (some (num 1)),
    dec [(uvar "r")] none,
    loop (some (dec [(uvar "i")] (some (nm "i" 117 u)))) (some ((bin "<" (nm "i" 124 u) (num 4) u
      b))) (some (ex (un "++" false (nm "i" 124 u) u))) (blk [ite (bin "==" (nm "i" 124 u) (num 2)
      u b) (cont), ex (asg "+=" (nm "r" 121 u) (nm "i" 124 u) u)]),
    ex (check (bin "&&" (bin "==" (nm "i" 117 u) (num 1) u b) (bin "==" (nm "r" 121 u) (num 4) u
      b) b b))],
  fn "emptyPlaces" 189 "pure" [] [
    dec [(uvar "a")] none,
    dec [(uvar "b")] none,
    ex (asg "=" (tup [(nm "a" 159 u), .null] leftHole) (tup [(num 1), (num 2)] pair12) unit),
    ex (asg "=" (tup [.null, (nm "b" 162 u)] rightHole) (tup [(num 3), (num 4)] pair34) unit),
    ex (check (bin "&&" (bin "==" (nm "a" 159 u) (num 1) u b) (bin "==" (nm "b" 162 u) (num 4) u
      b) b b))],
  fn "overlap" 233 "pure" [] [
    dec [(uvar "a")] (some (num 1)),
    dec [(uvar "b")] (some (num 2)),
    ex (asg "=" (tup [(nm "a" 193 u), (nm "b" 197 u)] pairTy) (tup [(nm "b" 197 u), (nm "a" 193
      u)] pairTy) unit),
    ex (check (bin "&&" (bin "==" (nm "a" 193 u) (num 2) u b) (bin "==" (nm "b" 197 u) (num 1) u
      b) b b)),
    ex (asg "=" (tup [(nm "a" 193 u), (nm "a" 193 u)] pairTy) (tup [(num 8), (num 9)] pair89)
      unit),
    ex (check (bin "==" (nm "a" 193 u) (num 8) u b))],
  fn "overlapIndex" 247 "nonpayable" [] [
    ex (asg "=" (tup [(nm "x" 9 u), (idx (nm "mp" 16 mapTy) (nm "x" 9 u) u)] pairTy) (tup [(num
      1), (num 2)] pair12) unit)],
  fn "postfix" 260 "pure" [] [
    dec [(uvar "i")] (some (num 1)),
    dec [(uvar "j")] (some (un "++" false (nm "i" 251 u) u))],
  fn "prefix_" 273 "pure" [] [
    dec [(uvar "i")] (some (num 1)),
    dec [(uvar "j")] (some (un "++" true (nm "i" 264 u) u))],
  fn "structRefs" 282 "nonpayable" [] [
    dec [(var "p" (usr "S" 4 structPtr) "storage" structPtr)] (some (nm "s" 7 structRef))],
  fn "structCopy" 291 "view" [] [
    dec [(var "m" (usr "S" 4 structPtr) "memory" structMem)] (some (nm "s" 7 structRef))],
  fn "arrayRefs" 335 "nonpayable" [] [
    ex (call (mem (nm "arr" 12 arrRef) "push" none pushTy) [(num 1)] unit),
    dec [(var "p" (arrOf (el "uint" u) arrPtr) "storage" arrPtr)] (some (nm "arr" 12 arrRef)),
    dec [(var "m" (arrOf (el "uint" u) arrPtr) "memory" arrMemPtr)] (some (nm "arr" 12 arrRef)),
    ex (asg "=" (idx (nm "p" 304 arrLocal) (num 0) u) (num 2) u),
    ex (check (bin "&&" (bin "==" (idx (nm "m" 311 arrMem) (num 0) u) (num 1) u b) (bin "==" (idx
      (nm "arr" 12 arrRef) (num 0) u) (num 2) u b) b b))],
  fn "wraps" 366 "pure" [] [
    dec [(var "a" (el "uint8" u8) "default" u8)] (some (num 255)),
    dec [(uvar "r")] none,
    unchk [ex (un "++" false (nm "a" 339 u8) u8), ex (asg "=" (nm "r" 343 u) (bin "-" (nm "r" 343
      u) (num 1) u u) u)],
    ex (check (bin "&&" (bin "==" (nm "a" 339 u8) (num 0) u8 b) (bin ">" (nm "r" 343 u) (num 5) u
      b) b b))],
  fn "checkedAfter" 384 "pure" [] [
    dec [(var "a" (el "uint8" u8) "default" u8)] (some (num 255)),
    unchk [ex (un "++" false (nm "a" 370 u8) u8), ex (un "--" false (nm "a" 370 u8) u8)],
    ex (un "++" false (nm "a" 370 u8) u8)],
  fn "explicitReturn" 406 "pure" [(uvar "r")] [
    ex (asg "=" (nm "r" 387 u) (num 5) u),
    ite (bin "==" (nm "r" 387 u) (num 5) u b) (ret (bin "+" (nm "r" 387 u) (num 1) u u)),
    ex (asg "=" (nm "r" 387 u) (num 7) u)],
  fn "fallsThrough" 424 "pure" [(uvar "r")] [
    blk [dec [(uvar "r")] (some (num 4)), ex (un "++" false (nm "r" 412 u) u)],
    ex (asg "+=" (nm "r" 409 u) (num 2) u)],
  fn "inlineAssembly" 429 "pure" [] [
    asm]]

/-! ## Compiled checks of the production reader -/

/-- What a function without parameters does in the fresh state: the reader's refusal, the
elaborator's, a failure, or the value of its `uint` return (`0` if it has none). -/
inductive Outcome where
  | unread (reason : String)
  | refused (reason : String)
  | reverts
  | returns (value : Int)
  deriving BEq, Repr

def firstLocal {C : Contract} {H : HTy} : (Γ : Ctx) → TEnv C H Γ → Int
  | .val .uint :: _, (v, _) => v.1
  | _, _ => 0

def outcome (contract : Json) (name : String) : Except String Outcome := do
  let base ← Shared.contract Shared.executableReader contract
  let nodes ← contract.getObjValAs? (Array Json) "nodes"
  let some source := nodes.find? fun j => (j.getObjValAs? String "name").toOption == some name
    | throw s!"no function {name}"
  match Shared.function Shared.executableReader source contract.compress with
  | .error reason => return .unread reason
  | .ok (_, d) =>
    let C := { base with funs := [(name, d)] }
    let run := if d.rets.isEmpty then RawStmt.call (.name name) []
      else .decl (.named "uint") "result" (some (.call name []))
    match elabProgS C [run] with
    | .error reason => return .refused reason
    | .ok ⟨Γ, program⟩ => match program.runF 1000 (State.init C) with
      | .error _ => return .reverts
      | .ok out => return .returns (firstLocal Γ out.st.env)

/-- solc's code: every function of `P` succeeds, `explicitReturn` with 6 and `fallsThrough` with 2,
but `checkedAfter`, which ends in `Panic(0x11)`. The model's outcome for it is `.reverts`, which shows
neither that reason nor which of its increments failed. -/
def expected : List (String × Outcome) := [
  ("shadow", .returns 0),
  ("noCondition", .returns 0), ("noUpdate", .returns 0), ("headDeclaration", .returns 0),
  ("emptyPlaces", .returns 0), ("overlap", .returns 0),
  ("overlapIndex", .refused "mp[x]: a tuple's target that reads x, another"),
  ("postfix", .unread "unary operator"), ("prefix_", .unread "unary operator"),
  ("structRefs", .unread "compact verifier: unsupported type declaration"),
  ("structCopy", .unread "compact verifier: unsupported type declaration"),
  ("arrayRefs", .returns 0),
  ("wraps", .returns 0), ("checkedAfter", .reverts),
  ("explicitReturn", .returns 6), ("fallsThrough", .returns 2),
  ("inlineAssembly", .unread "compact verifier: unsupported statement")]

run_elab do
  for (name, wanted) in expected do
    let actual ← ofExcept (outcome P.ast name)
    unless actual == wanted do throwError "{name}: {repr actual}, expected {repr wanted}"

/-- The verifier's verdicts on the functions of `P`, in their order. -/
def verdicts : List String := [
  "proved", "proved", "proved", "proved", "proved", "proved", "unsupported", "unsupported",
  "unsupported", "unsupported", "unsupported", "pending", "proved", "pending", "proved", "proved",
  "unsupported"]

def statuses (contract : Json) : Except String (List String) := do
  let rows ← Tools.DirectRuntime.check (.mkObj [("contract", contract)])
  (← rows.getArr?).toList.mapM (·.getObjValAs? String "status")

run_elab do
  let actual ← ofExcept (statuses P.ast)
  unless actual == verdicts do throwError "verdicts for P: {actual}"

-- An unknown statement kind is refused; an unknown field is ignored.
run_elab do
  if (Shared.executableStatements (node "FutureStatement" [])).isOk then
    throwError "an unknown statement kind is read"
  let read ← ofExcept (Shared.executableStatements (brk.setObjVal! "futureField" (.bool true)))
  unless read matches [.brk] do throwError "an unknown field: {repr read}"

/-- The production reader's result for a function `f` of `W` with this body. -/
def readF (body : List Json) : Except String (List RawStmt) := do
  let (_, d) ← Shared.function Shared.executableReader (fn "f" 55 "nonpayable" [] body) W.ast.compress
  return d.body

def popCall (callee : Option Int) : Json := ex (call (mem receiver "pop" callee popTy) [] unit)

-- The production reader reads the roots of `W`, refuses a callee with a declaration of its own, and
-- reads the builtins: no declaration, or a negative one.
run_elab do
  let base ← ofExcept (Shared.contract Shared.executableReader W.ast)
  unless base.vars == W.vars do throwError "roots of W: {repr base.vars}"
  for (name, body) in [("push", fBody (some 22)), ("pop", [popCall (some 22)]),
      ("push", [unchk [ite (nm "b" 1 b) (blk [pushCall (some 22)])]])] do
    match readF body with
    | .error reason =>
      unless reason == s!"compact verifier: member call `{name}` is not the array builtin" do
        throwError "attached {name}: {reason}"
    | .ok read => throwError "attached {name} is read: {repr read}"
  for callee in [none, some (-1)] do
    let push ← ofExcept (readF (fBody callee))
    unless reprStr push == reprStr readBody do throwError "builtin push: {repr push}"
    let pop ← ofExcept (readF [popCall callee])
    unless pop matches [.call (.field (.name "arr") "pop") []] do throwError "builtin pop: {repr pop}"
  let verdict ← ofExcept (statuses W.ast)
  unless verdict == ["unsupported", "proved"] do throwError "verdicts for f and g: {verdict}"

open Elab Command in
run_elab do
  for target in [``kernel_reading, ``W_body, ``model_run, ``solc_run,
      ``calculus, ``solc_refuted] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntExecutableAst
