import Solidity.Tools.DirectRuntime

/-!
# Mutation kills: the direct runtime behind the page

Theorems on `loopAnnotated` and `RequestGoalCapture.retryRequired?`, and compiled runs
(`#guard`, not kernel facts) of `check`, `checkWithGoals` and `checkString`: each fails under
some one-step change of `Tools/DirectRuntime.lean`. The requests are hand-written solc-shaped
syntax trees, not compiler output; a run says nothing of other requests.
-/

namespace Solidity.Examples.MutationKills.DirectRuntime

open Lean Solidity Solidity.Tools Solidity.Tools.DirectRuntime

/-! ### Loop annotations -/

/-- In each loop form, a loop is unannotated exactly when its specification holds at most
the lowering's `break` flag. -/
theorem loopAnnotated_eq_false (a : RawLoopSpec) :
    ∀ s ∈ [RawStmt.whileLoop a (.bool true) [], .forLoop a [] none [] [], .doWhile a [] (.bool true),
      .loop a (.bool true) []], loopAnnotated s = false ↔ a = { brk := a.brk } := by
  obtain ⟨inv, dec, unwind, brk, qinv⟩ := a
  simp [loopAnnotated, and_assoc]
  grind


/-! ### `retryRequired?` -/

variable (g : RequestGoalCapture)
/-- A retry's own capture asks for no further retry. -/
theorem retry_refused (h : g.retry = true) : g.retryRequired? = none := by
  simp [RequestGoalCapture.retryRequired?, h]
/-- Nor does a capture that records an earlier result. -/
theorem prior_refused (h : g.priorResult.isSome) : g.retryRequired? = none := by
  simp [RequestGoalCapture.retryRequired?, h]

/-- The answer on a first evaluation's capture, by its status: `none` for another function's
declaration and for a status that is no verdict of the checker. -/
theorem retryRequired_first {r : Json} {s x : String} {d : FunDecl} (hr : g.retry = false)
    (hp : g.priorResult = none) (hres : g.result = some r)
    (hs : r.getObjValAs? String "status" = .ok s) (hf : g.contract.funs = [(x, d)]) :
    g.retryRequired? = if x = g.functionName then
      if s = "proved" ∨ s = "refuted" then some false
      else if s = "pending" then some (hasAnnotatedLoop d.body) else none
    else none := by
  simp only [RequestGoalCapture.retryRequired?, hr, hp, hres, hs, hf, Except.toOption,
    Option.bind_eq_bind, Option.bind_some, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, if_false, bne_iff_ne, ne_eq, ite_not]
  split
  · split <;> simp_all
  · rfl

/-! ### Requests as solc-shaped syntax trees, written by hand -/

def typed (ty : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("typeDescriptions", Json.mkObj [("typeString", ty)]) :: fields)

def num (n : Nat) : Json :=
  typed s!"int_const {n}" [("nodeType", "Literal"), ("kind", "number"), ("value", toString n)]

def var (x : String) : Json :=
  typed "uint256" [("nodeType", "Identifier"), ("name", x), ("referencedDeclaration", (3 : Int))]

def decl (x : String) : Json :=
  let ty := typed "uint256" [("nodeType", "ElementaryTypeName"), ("name", "uint256")]
  typed "uint256" [("nodeType", "VariableDeclaration"), ("id", (3 : Int)), ("name", x),
    ("storageLocation", "default"), ("mutability", "mutable"), ("typeName", ty)]

def ret (e : Json) : Json := Json.mkObj [("nodeType", "Return"), ("expression", e)]

def params (xs : List String) : Json :=
  Json.mkObj [("nodeType", "ParameterList"), ("parameters", Json.arr (xs.map decl).toArray)]

/-- `function name(uint256 ps) visibility pure returns (uint256 result) { body }`
under the comment `doc`. -/
def fn (id : Int) (name doc : String) (body : List Json) (visibility : String := "public")
    (ps : List String := ["value"]) : Json :=
  Json.mkObj [("nodeType", "FunctionDefinition"), ("id", id), ("name", name), ("kind", "function"),
    ("visibility", visibility), ("stateMutability", "pure"),
    ("documentation", Json.mkObj [("text", doc)]), ("parameters", params ps),
    ("returnParameters", params ["result"]),
    ("body", Json.mkObj [("nodeType", "Block"), ("statements", Json.arr body.toArray)])]

def contract (nodes : List Json) (doc : String := "") : Json :=
  Json.mkObj [("nodeType", "ContractDefinition"), ("contractKind", "contract"), ("name", "C"),
    ("id", (100 : Int)), ("documentation", Json.mkObj [("text", doc)]), ("nodes", Json.arr nodes.toArray)]

def request (nodes : List Json) (extra : List (String × Json) := []) (doc : String := "") : Json :=
  Json.mkObj (("contract", contract nodes doc) :: extra)

/-- The named fields of every row, or the error. -/
def rows (fields : List String) (r : Json) : Except String (List (List String)) := do
  (← (← Tools.DirectRuntime.check r).getArr?).toList.mapM fun row =>
    pure (fields.map fun f => match row.getObjVal? f with
      | .ok (.str s) => s | .ok j => j.compress | .error _ => "-")

def bin (ty op : String) (a b : Json) : Json :=
  typed ty [("nodeType", "BinaryOperation"), ("operator", op), ("leftExpression", a),
    ("rightExpression", b), ("commonType", Json.mkObj [("typeString", "uint256")])]

/-- `f(args);` for the builtin `f`. -/
def call (f : String) (args : List Json) : Json :=
  let callee := typed "function" [("nodeType", "Identifier"), ("name", f), ("referencedDeclaration", (-3 : Int))]
  Json.mkObj [("nodeType", "ExpressionStatement"), ("expression", typed "tuple()"
    [("nodeType", "FunctionCall"), ("kind", "functionCall"), ("expression", callee), ("arguments", Json.arr args.toArray)])]

/-- `msg.value`. -/
def msgValue : Json :=
  let magic := Json.mkObj [("typeString", "msg"), ("typeIdentifier", "t_magic_message")]
  typed "uint256" [("nodeType", "MemberAccess"), ("memberName", "value"), ("expression",
    Json.mkObj [("nodeType", "Identifier"), ("name", "msg"), ("referencedDeclaration", (-15 : Int)), ("typeDescriptions", magic)])]

/-- `while (result < 2) { result++; }` under loop clauses, one of them quantified:
the first evaluation of a true contract is `pending`. -/
def loop : Json :=
  let step := typed "uint256" [("nodeType", "UnaryOperation"), ("operator", "++"), ("prefix", false), ("subExpression", var "result")]
  Json.mkObj [("nodeType", "WhileStatement"), ("condition", bin "bool" "<" (var "result") (num 2)),
    ("loopSpec", toJson ["invariant result <= 2", "invariant \\forall uint q; q < result -> q < 2", "decreases 2 - result"]),
    ("body", Json.mkObj [("nodeType", "Block"), ("statements",
      Json.arr #[Json.mkObj [("nodeType", "ExpressionStatement"), ("expression", step)]])])]

/-- Every capture: its function, identity, retry flag, first status, status and
`retryRequired?`. -/
def captures (r : Json) : Option (List (String × Int × Bool × Option String × Option String × Option Bool)) := do
  let status (j : Json) := (j.getObjValAs? String "status").toOption
  let (_, goals) ← (checkWithGoals r).toOption
  pure (goals.toList.map fun g => (g.functionName, g.sourceId, g.retry, g.priorResult.bind status,
    g.result.bind status, g.retryRequired?))

def error? (r : Json) : Option String :=
  match Tools.DirectRuntime.check r with | .error e => some e | .ok _ => none

def same : Json := fn 1 "same" "@custom:key ensures \\result == value" [ret (var "value")]
def wrong : Json := fn 2 "wrong" "@custom:key ensures \\result == 0" [ret (var "value")]
def skipped : Json := fn 3 "skipped" "@custom:key box\n@custom:key skip" [ret (var "value")]
def boxed : Json := fn 4 "boxed" "@custom:key box" [call "revert" []]
def plain : Json := fn 5 "plain" "" [call "revert" []] "external"
def hidden : Json := fn 6 "hidden" "" [ret (num 1)] "internal"
def odd : Json := fn 7 "odd" "" [Json.mkObj [("nodeType", "InlineAssembly")]]
def openGoal : Json := fn 8 "openGoal"
  "@custom:key ensures (value + 1) * (value + 1) == value * value + 2 * value + 1" [ret (var "value")]
def looped : Json := fn 9 "looped" "@custom:key ensures \\result == 2" [loop]
def loopedWrong : Json := fn 10 "loopedWrong" "@custom:key ensures \\result == 1" [loop]

/-! ### Rows -/

#guard (rows ["function", "sourceId", "status", "reason", "tag", "verification", "reading"]
    (request [same, wrong, skipped, boxed, plain, hidden, odd, openGoal, looped])).toOption == some [
  ["same", "1", "proved", "", "specified", "direct", "solc"],
  ["wrong", "2", "refuted", "counterexample found", "specified", "direct", "solc"],
  ["skipped", "3", "skipped", "tagged `@custom:key skip`", "box", "direct", "solc"],
  ["boxed", "4", "proved", "", "box", "direct", "solc"],
  ["plain", "5", "refuted", "counterexample found", "diamond", "direct", "solc"],
  ["odd", "7", "unsupported", "compact verifier: unsupported statement", "diamond", "direct", "solc"],
  ["openGoal", "8", "pending", "checker did not decide", "specified", "direct", "solc"],
  ["looped", "9", "proved", "", "specified", "direct", "solc"]]

#guard (rows ["function", "tag"] (request [plain] [] "@custom:key invariant 1 == 1")).toOption ==
  some [["plain", "specified"]]

#guard (rows ["function", "status"] (request [same, plain, hidden] [("listing", true)])).toOption ==
  some [["same", "ready"], ["plain", "ready"]]

#guard (rows ["function"] (request [same, plain] [("sourceId", (5 : Int))])).toOption == some [["plain"]]

/-- The counterexample's arguments: name, value and parameter position. -/
def arguments (r : Json) : Except String (List (List String)) := do
  let [row] := (← (← Tools.DirectRuntime.check r).getArr?).toList | throw "rows"
  (← (← row.getObjVal? "counterexample").getObjValAs? (List Json) "arguments").mapM fun a =>
    return [← a.getObjValAs? String "modelName", ← a.getObjValAs? String "value", toString (← a.getObjValAs? Nat "paramIndex")]

#guard (arguments (request [fn 1 "second" "@custom:key ensures \\result == a"
    [ret (var "b")] "public" ["a", "b"]])).toOption == some [["a", "0", "0"], ["b", "1", "1"]]

/-! ### Refusals -/

#guard error? (request [hidden]) == some "no selected functions"
#guard error? (request [same, fn 1 "again" "" []]) == some "duplicate function identity"
#guard error? (request [fn 0 "zero" "" []]) == some "invalid function identity"
#guard error? (request [same, fn 2 "typo" "@custom:key ensure 1 == 1" []]) == some "unknown `@custom:key` directive `ensure`"
#guard error? (request [same] [("function", (1 : Int))]) == some "invalid function selector"
#guard error? (request [same] [("sourceId", "1")]) == some "invalid sourceId selector"
#guard error? (request [same] [("listing", "true")]) == some "invalid listing flag"

#guard checkString (request [hidden]).compress == "{\"gap\":\"no selected functions\"}"
#guard ((Json.parse (checkString (request [same]).compress)).bind (·.getObjVal? "results")).isOk

/-! ### Captures and retries -/

#guard captures (request [same, skipped, odd, openGoal, looped, loopedWrong]) == some [
  ("same", 1, false, none, some "proved", some false),
  ("openGoal", 8, false, none, some "pending", some false),
  ("looped", 9, false, none, some "pending", some true),
  ("looped", 9, true, some "pending", some "proved", none),
  ("loopedWrong", 10, false, none, some "refuted", some false)]

#guard captures (request [same, plain] [("listing", true)]) == some [
  ("same", 1, false, none, none, none), ("plain", 5, false, none, none, none)]

-- Refuted by a call that sends ether: the entry premise says nothing of `msg.value`.
#guard (rows ["status"] (request [fn 1 "paid" "" [call "assert" [bin "bool" "==" msgValue (num 0)]]])).toOption == some [["refuted"]]

end Solidity.Examples.MutationKills.DirectRuntime

/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.loopAnnotated_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.loopAnnotated_eq_false
/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.retry_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.retry_refused
/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.prior_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.prior_refused
/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.retryRequired_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.retryRequired_first
