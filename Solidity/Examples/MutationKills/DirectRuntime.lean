import Solidity.Tools.DirectRuntime

/-!
# Mutation kills: the direct runtime behind the page

Theorems on `loopAnnotated` and `RequestGoalCapture.retryRequired?`, and compiled runs
(`#guard`, not kernel facts) of `check`, `checkWithGoals`, `checkString` and the private
`prepareLeaf`: each fails under the changes of `Tools/DirectRuntime.lean` its comment names.
The requests are hand-written solc-shaped syntax trees, not compiler output; a run says
nothing of other requests.
-/

namespace Solidity.Examples.MutationKills.DirectRuntime

open Lean Solidity Solidity.Tools Solidity.Tools.DirectRuntime

/-! ### Loop annotations -/

/-- In each loop form, a loop is unannotated exactly when its specification holds at most
the lowering's `break` flag. Mutants: `doWhile`, or the lowered `loop`, is never annotated. -/
theorem loopAnnotated_eq_false (a : RawLoopSpec) (c : RawExpr) (o : Option RawExpr) (i u b : List RawStmt) :
    ∀ s ∈ [RawStmt.whileLoop a c b, .forLoop a i o u b, .doWhile a b c, .loop a c b],
      loopAnnotated s = false ↔ a = { brk := a.brk } := by
  obtain ⟨inv, dec, unwind, brk, qinv⟩ := a
  simp [loopAnnotated, and_assoc]
  grind

/-! ### `retryRequired?` -/

variable (g : RequestGoalCapture)

/-- A retry's own capture asks for no further retry. Mutant: the retry flag is not read. -/
theorem retry_refused (h : g.retry = true) : g.retryRequired? = none := by
  simp [RequestGoalCapture.retryRequired?, h]

/-- Nor does a capture that records an earlier result. Mutant: it is not read. -/
theorem prior_refused (h : g.priorResult.isSome) : g.retryRequired? = none := by
  simp [RequestGoalCapture.retryRequired?, h]

/-- The answer on a first evaluation's capture of a contract with one function, by its status:
`none` for another function's declaration and for a status that is not one of these three.
Mutants: a decided result asks for a retry; `pending` always or never does; another status
answers `false`; the function's name is not compared. -/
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

/-- The named fields of every row (`-` where missing), or the error. -/
def rows (fields : List String) (r : Json) : Except String (List (List String)) := do
  (← (← Tools.DirectRuntime.check r).getArr?).toList.mapM fun row =>
    pure (fields.map fun f => match row.getObjVal? f with
      | .ok (.str s) => s | .ok j => j.compress | .error _ => "-")

def bin (ty op : String) (a b : Json) : Json :=
  typed ty [("nodeType", "BinaryOperation"), ("operator", op), ("leftExpression", a),
    ("rightExpression", b), ("commonType", Json.mkObj [("typeString", "uint256")])]

/-- `while (result < bound) { result++; }` under the loop clauses `spec`. -/
def loop (bound : Nat) (spec : List String) : Json :=
  let step := typed "uint256" [("nodeType", "UnaryOperation"), ("operator", "++"),
    ("prefix", false), ("subExpression", var "result")]
  Json.mkObj [("nodeType", "WhileStatement"), ("condition", bin "bool" "<" (var "result") (num bound)),
    ("loopSpec", toJson spec), ("body", Json.mkObj [("nodeType", "Block"), ("statements",
      Json.arr #[Json.mkObj [("nodeType", "ExpressionStatement"), ("expression", step)]])])]

/-- Two rounds; with the quantified clause the first evaluation of a true contract is `pending`. -/
def short : Json :=
  loop 2 ["invariant result <= 2", "invariant \\forall uint q; q < result -> q < 2", "decreases 2 - result"]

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
def boxed : Json := fn 2 "boxed" "@custom:key box" [ret (num 1)]
def plain : Json := fn 3 "plain" "" [ret (num 1)]
def hidden : Json := fn 4 "hidden" "" [ret (num 1)] "internal"
def odd : Json := fn 5 "odd" "" [Json.mkObj [("nodeType", "InlineAssembly")]]
def openGoal : Json := fn 6 "openGoal"
  "@custom:key ensures (value + 1) * (value + 1) == value * value + 2 * value + 1" [ret (var "value")]
def looped : Json := fn 7 "looped" "@custom:key ensures \\result == 2" [short]
def loopedWrong : Json := fn 8 "loopedWrong" "@custom:key ensures \\result == 1" [short]

/-! ### Rows -/

-- Mutants: an unsupported row loses its reason; `box` and `diamond` tags are swapped; only a
-- contract invariant makes a row `specified`.
#guard (rows ["function", "status", "reason", "tag"] (request [same, boxed, plain, odd])).toOption == some [
  ["same", "proved", "", "specified"], ["boxed", "proved", "", "box"], ["plain", "proved", "", "diamond"],
  ["odd", "unsupported", "compact verifier: unsupported statement", "diamond"]]

-- Mutant: the tag forgets the contract invariant.
#guard (rows ["function", "tag"] (request [plain] [] "@custom:key invariant 1 == 1")).toOption ==
  some [["plain", "specified"]]

/-- The counterexample's arguments: name, value and parameter position. -/
def arguments (r : Json) : Except String (List (List String)) := do
  let [row] := (← (← Tools.DirectRuntime.check r).getArr?).toList | throw "rows"
  (← (← row.getObjVal? "counterexample").getObjValAs? (List Json) "arguments").mapM fun a =>
    return [← a.getObjValAs? String "modelName", ← a.getObjValAs? String "value", toString (← a.getObjValAs? Nat "paramIndex")]

-- Mutant: `paramIndex` is off by one.
#guard (arguments (request [fn 1 "second" "@custom:key ensures \\result == a"
    [ret (var "b")] "public" ["a", "b"]])).toOption == some [["a", "0", "0"], ["b", "1", "1"]]

/-! ### Refusals -/

-- Mutants: a selector or the listing flag of the wrong type is ignored.
#guard error? (request [same] [("function", (1 : Int))]) == some "invalid function selector"
#guard error? (request [same] [("sourceId", "1")]) == some "invalid sourceId selector"
#guard error? (request [same] [("listing", "true")]) == some "invalid listing flag"

-- Mutants: `checkString` answers an error with no rows, or with an empty reason.
#guard checkString (request [hidden]).compress == "{\"gap\":\"no selected functions\"}"

/-! ### Captures and retries -/

-- Mutants: a pending function without a loop, or a refuted one with an annotated loop, is retried.
#guard captures (request [openGoal, looped, loopedWrong]) == some [
  ("openGoal", 6, false, none, some "pending", some false),
  ("looped", 7, false, none, some "pending", some true),
  ("looped", 7, true, some "pending", some "proved", none),
  ("loopedWrong", 8, false, none, some "refuted", some false)]

-- A loop of 1000 rounds is proved from its invariant at the first evaluation. Mutant:
-- `compiledResult` runs without fuel, and the result is `pending`.
#guard captures (request [fn 9 "long" "@custom:key ensures \\result == 1000"
    [loop 1000 ["invariant result <= 1000", "decreases 1000 - result"]]]) ==
  some [("long", 9, false, none, some "proved", some false)]

/-! ### Leaf preparation -/

local macro "runtimePrepare" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.prepareLeaf)
local macro "runtimeFormula" : term => return mkIdent (mkPrivateNameCore
  `Solidity.Tools.DirectRuntime `Solidity.Tools.DirectRuntime.Stronger.formula)

def bare : Contract := { vars := [] }

-- The premise `wt(storage)` is dropped, which only strengthens the leaf. Mutant: it is kept.
#guard runtimeFormula (runtimePrepare 2 (.imp (Fml.wt bare) (.tt : Fml bare []))) matches .tt

end Solidity.Examples.MutationKills.DirectRuntime

/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.loopAnnotated_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.loopAnnotated_eq_false
/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.retry_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.retry_refused
/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.prior_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.prior_refused
/-- info: 'Solidity.Examples.MutationKills.DirectRuntime.retryRequired_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.DirectRuntime.retryRequired_first
