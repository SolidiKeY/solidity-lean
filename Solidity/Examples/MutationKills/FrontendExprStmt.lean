import Solidity.Frontend.SolcJson.Body

/-!
# Mutation kills: the frontend's expression and statement readers

Each theorem or `#guard` below states a fact about a reader of `Frontend/SolcJson/Body.lean`
that one small change of the reader (a mutant) breaks, where no module or test that was run
against the mutant refuted it, beside a few positive controls.  The docstrings and comments
name the change.  The nodes are built by hand:
some have a shape solc does not emit, so a check is about the reader and not about a program.

`pureExpr`, `inertTypeExpression`, `tupleValue`, `tupleAssignmentLeaves` and the readers of
the two `mutual` blocks (`expr` to `call`, `stmt` to `loopSpec`) are `partial`: the kernel
cannot unfold them, and no theorem that depends on their code is provable.  Their checks, and those
of `explicitTupleAssignment` (it calls `expr`), are `#guard`, evaluated and not proved.
-/

namespace Solidity.MutationKillsFrontendExprStmt

open Lean (Json toJson)
open Solidity.Frontend

/-! ## Theorems -/

/-- `compound` holds exactly of a binary operation, a conditional and an assignment, the nodes
whose text, once read, `operand` always puts in parentheses.  Mutants: `compound` without one of the three. -/
theorem compound_iff (j : Json) : compound j = true ↔
    J.kind j = "BinaryOperation" ∨ J.kind j = "Conditional" ∨ J.kind j = "Assignment" := by
  simp [compound]

private theorem guard_eq_some {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

private theorem some_of_getD {α : Type} {o : Option (List α)} {a : α} {l : List α}
    (h : o.getD [] = a :: l) : o = some (a :: l) := by
  cases o <;> simp_all

/-- Opens a successful `Option` reader at `h`: one hypothesis per step it took. -/
local macro "read_ok" h:ident : tactic => `(tactic|
  repeat' first
    | contradiction
    | exact ($h).2.elim
    | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq, exists_const, Bool.and_eq_true,
        beq_iff_eq] at $h:ident
    | (obtain ⟨_, _, h'⟩ := $h:ident; have $h:ident := h'; clear h')
    | split at $h:ident)

/-- What `valueCall?` reads is `(bool d, ) = r.call{value: v}("")`: the declared type, the one
option name, the member, the empty data, and which part is the receiver and which the amount.
The reader also checks node kinds, the literal's kind and that the member is native; that is not
stated here.
Mutants: any data, any option name, any declared type. -/
theorem valueCall?_sound {j d r v : Json} (h : valueCall? j = some (d, r, v)) :
    ∃ call opts m a, (J.arr? j "declarations").map (·.toList) = some [d, .null] ∧
      J.tyStr d = "bool" ∧ J.opt j "initialValue" = some call ∧
      J.opt call "expression" = some opts ∧
      (J.arr? opts "names").map (·.toList) = some [.str "value"] ∧
      (J.arr? opts "options").map (·.toList) = some [v] ∧
      J.opt opts "expression" = some m ∧ J.opt m "expression" = some r ∧
      J.str? m "memberName" = some "call" ∧
      (J.arr? call "arguments").map (·.toList) = some [a] ∧ J.str? a "value" = some "" := by
  unfold valueCall? at h
  read_ok h
  rename_i d' ds _ call hcall opts hopts m hm hd _ hn _ hk _ a ha hlit _ v' hv r' hr e
  obtain ⟨rfl, rfl⟩ := h
  subst e
  exact ⟨call, opts, m, a, some_of_getD ds, hd.2, hcall, hopts, some_of_getD hn, hv, hm, hr,
    hk.2, some_of_getD ha, hlit.2⟩

/-! ## Nodes of solc's AST, with the fields the readers look at -/

private def node (kind type : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("nodeType", .str kind),
    ("typeDescriptions", Json.mkObj [("typeString", .str type)])] ++ fields)

private def arr (xs : List Json) : Json := .arr xs.toArray

private def var (x : String) (type : String := "uint256") (id : Int := 1) : Json :=
  node "Identifier" type [("name", .str x), ("referencedDeclaration", toJson id)]

private def num (v : String) : Json :=
  node "Literal" ("int_const " ++ v) [("kind", .str "number"), ("value", .str v)]

private def un (op : String) (a : Json) (type : String := "uint256") : Json :=
  node "UnaryOperation" type
    [("operator", .str op), ("prefix", .bool true), ("subExpression", a)]

private def bin (op : String) (a b : Json) (type : String := "uint256") : Json :=
  node "BinaryOperation" type
    [("operator", .str op), ("leftExpression", a), ("rightExpression", b)]

private def cond (c a b : Json) (type : String := "uint256") : Json :=
  node "Conditional" type [("condition", c), ("trueExpression", a), ("falseExpression", b)]

private def index (a i : Json) (type : String := "uint256") : Json :=
  node "IndexAccess" type [("baseExpression", a), ("indexExpression", i)]

private def member (e : Json) (m : String) (type : String := "uint256") (id : Int := 1) : Json :=
  node "MemberAccess" type
    [("expression", e), ("memberName", .str m), ("referencedDeclaration", toJson id)]

private def app (f : Json) (args : List Json) (type : String := "uint256")
    (kind : String := "functionCall") : Json :=
  node "FunctionCall" type [("kind", .str kind), ("expression", f), ("arguments", arr args)]

private def named (names : List String) (call : Json) : Json :=
  call.setObjVal! "names" (arr (names.map Json.str))

private def tup (cs : List Json) (type : String := "tuple()") : Json :=
  node "TupleExpression" type [("components", arr cs)]

private def param (n : String) (type : String := "uint256") : Json :=
  node "VariableDeclaration" type [("name", .str n), ("storageLocation", .str "default"),
    ("typeName", node "ElementaryTypeName" type [("name", .str type)])]

private def declared (kind n : String) (id : Int) : Json :=
  node kind "" [("name", .str n), ("id", toJson id), ("visibility", .str "public"),
    ("parameters", node "ParameterList" "" [("parameters", arr [param "p", param "q"])])]

private def loop (clauses : List Json) : Json := node "ForStatement" "" [("loopSpec", arr clauses)]

private def x := var "x"
private def y := var "y" (id := 2)
private def b := var "b" "bool" 3
/-- A call `f()`, which may have an effect. -/
private def f := app (var "f" "function () returns (uint256)" 8) []
private def g := var "g" "function (uint256,uint256)" 9
private def error := var "Er" "function (uint256,uint256) pure returns (error)" 12

private def abi (m : String) : Json :=
  member (var "abi" "abi" (-1)) m "function () pure returns (bytes memory)" (-1)

/-- `g` and `Er` declared with the parameters `p` and `q`. -/
private def scope : PState where
  declarations := [declared "FunctionDefinition" "g" 9, declared "ErrorDefinition" "Er" 12]
  renderedErrors := [declared "ErrorDefinition" "Er" 12]
  funParams := [(9, ["p", "q"])]

/-- What a reader returns in `s`, or why it refuses. -/
private def read {α : Type} (m : PM α) (s : PState := scope) : Except String α :=
  (m.run' s).mapError Gap.msg

private def reads {α : Type} [BEq α] (m : PM α) (a : α) (s : PState := scope) : Bool :=
  match read m s with
  | .ok r => r == a
  | .error _ => false

private def refuses {α : Type} (m : PM α) (msg : String) : Bool :=
  match read m with
  | .ok _ => false
  | .error e => e == msg

/-! ## `pureExpr` -/

-- the right operand and the last arm count.  Mutants: either one ignored
#guard pureExpr (bin "+" x y) && !pureExpr (bin "+" x f)
#guard pureExpr (cond b x y) && !pureExpr (cond b x f)

/-! ## `operand` -/

-- `(x + y) * …` and `(-x) ** …`.  Mutants: either pair of parentheses dropped
#guard reads (operand (bin "+" x y) false) "(«x» + «y»)"
#guard reads (operand (un "-" x) true) "(-«x»)" && reads (operand (un "-" x) false) "-«x»"

/-! ## `expr` -/

-- Mutant: the receiver's parentheses dropped, `x + y.m`
#guard reads (expr (member (bin "+" x y) "m")) "(«x» + «y»).«m»"
-- Mutant: a literal shifted at no declared width
#guard reads (expr (bin "<<" (num "1") x "uint8")) "uint8(1) << «x»"
-- Mutants: the width lost by a conditional of two literals, by an element of an inline array
#guard reads (expr (cond b (num "1") (num "2") "uint8")) "uint8(«b» ? 1 : 2)"
#guard reads (expr ((tup [num "1", x] "uint8[2] memory").setObjVal! "isInlineArray" (.bool true)))
  "[uint8(1), uint8(«x»)]"
-- Mutants: each refusal replaced by a text
#guard refuses (expr (node "Literal" "bool" [("kind", .str "bool"), ("value", .str "")]))
  "a malformed boolean literal"
#guard refuses (expr (tup [x, y])) "a tuple"

/-! ## `call` -/

-- Mutants: effects in the arguments, or in the condition, ignored, though solc's legacy pipeline
-- evaluates the arguments before the callee
#guard refuses (call (app (cond b g g) [f])) condCalleeMsg
#guard refuses (call (app (cond f g g) [x])) condCalleeMsg
#guard !refuses (call (app (cond b g g) [x])) condCalleeMsg
-- Mutant: the receiver of an attached function passed last, `x.g(y)` read as `g(y, x)`
#guard reads (call (app (member x "g" "function (uint256,uint256)" 9) [y])) "«g»(«x», «y»)"
  { scope with freeFunctions := [9], names := [(9, "g")] }
-- Mutant: a named argument left out filled by another
#guard refuses (call (named ["q", "r"] (app g [x, y]))) "the named arguments leave out `p`"
-- Mutant: `abi.encodeCall(g, (x))` accepted for a `g` of two parameters
#guard refuses (call (app (abi "encodeCall") [g, tup [x]]))
  "abi.encodeCall: argument tuple disagrees with its declaration"
-- Mutants: an unknown kind read as an ordinary call; a conversion of two arguments
-- read as its first argument, unconverted
#guard refuses (call (app g [x, y] (kind := "other"))) "a call of kind `other`"
#guard refuses (call (app (node "ElementaryTypeNameExpression" "type(uint8)") [x, y]
  (kind := "typeConversion"))) "a conversion of several arguments"

/-! ## `valueCall?` -/

private def ok : Json := param "ok" "bool"
private def sent : Json := node "FunctionCall" "tuple(bool,bytes memory)"
  [("arguments", arr [node "Literal" "literal_string \"\""
      [("kind", .str "string"), ("value", .str "")]]),
   ("expression", node "FunctionCallOptions" ""
      [("names", arr [.str "value"]), ("options", arr [y]),
       ("expression", member x "call" "function (bytes memory) payable" (-1))])]

-- `valueCall?_sound` is not vacuous: `(bool ok, ) = x.call{value: y}("")`
#guard valueCall? (node "VariableDeclarationStatement" ""
  [("declarations", arr [ok, .null]), ("initialValue", sent)]) == some (ok, x, y)

/-! ## `inertTypeExpression` -/

private def structs : List Json := [node "StructDefinition" "" [("id", toJson (6 : Int))]]
private def structName := var "S" "type(struct C.S storage pointer)" 6

#guard inertTypeExpression structs structName
-- Mutant: a value of the struct taken for its type
#guard !inertTypeExpression structs (var "s" "struct C.S storage ref" 6)
-- Mutants: the member's owner, the array's length not looked at
#guard !inertTypeExpression structs (member f "S" "type(struct C.S storage pointer)" 6)
#guard inertTypeExpression structs (index structName (num "3") "type(struct C.S memory[3] memory)")
#guard !inertTypeExpression structs (index structName f "type(struct C.S memory[3] memory)")

/-! ## Tuples -/

private def noTuple : String := "a tuple assigned from neither a tuple, nor a call of a function \
  of this contract, nor `(bool ok, ) = a.call{value: v}(\"\")`"
private def element (type : String) : Json := app (index (var "fs") x type) [y]

-- Mutants: any value accepted; an external function value accepted
#guard refuses (tupleValue x) noTuple
#guard reads (tupleValue (element "function (uint256) returns (uint256,uint256)")) "«fs»[«x»](«y»)"
#guard refuses (tupleValue (element "function (uint256) external returns (uint256,uint256)"))
  noTuple
-- Mutants: the values or the targets reversed, the two sides swapped, a discarded subtuple's
-- leaves dropped
#guard reads (explicitTupleAssignment (tup [tup [x, y], .null]) (tup [tup [y, x], tup [num "3"]]))
  "(«x», «y», ) = («y», «x», 3)"
#guard reads (explicitTupleAssignment (tup [x, .null]) (tup [y, tup [num "1", num "2"]]))
  "(«x», , ) = («y», 1, 2)"
-- Mutant: one leaf written with no spare component, `(x) = (y)`
#guard reads (explicitTupleAssignment x y) "(«x», ) = («y», 0)"
-- Mutants: each refusal dropped
#guard refuses (explicitTupleAssignment (tup [x, y]) (tup [x, y, x]))
  "nested tuple shapes disagree"
#guard refuses (explicitTupleAssignment (tup [x, y]) (tup [f, y]))
  "a nested tuple leaf with evaluation effects or failing reads"
#guard refuses (explicitTupleAssignment (tup [x, tup [x, y]]) (tup [x, y]))
  "a nested tuple target without an explicit tuple value"

/-! ## Statements -/

-- Mutant: a block's locals stay in scope after it
private def declaresZ : Json := node "Block" "" [("statements", arr
  [node "VariableDeclarationStatement" "" [("declarations", arr [param "z"])]])]
#guard ((block declaresZ).run scope).toOption.map (·.2.specLocals.length) == some 0
-- Mutant: `localStmt` loses the captures of the enclosing statement
#guard (((localStmt (node "Break" "")).run { pre := #["p"] }).toOption.map
  fun (ss, s) => (ss, s.pre)) == some (["break"], #["p"])
-- Mutant: a custom error's arity not looked at
#guard refuses (stmt1 (node "RevertStatement" "" [("errorCall", app error [x])]))
  "custom error argument arity disagrees with declaration"

/-! ## `loopSpec` -/

-- Mutant: the clauses reversed
#guard reads (loopSpec (loop ["invariant b", "decreases x"]))
  "/// @custom:key invariant b\n/// @custom:key decreases x\n"
-- Mutants: each refusal dropped
#guard refuses (loopSpec (loop ["invariant \\forall uint i \\in s(0; x; 1); b"]))
  "filtered finite membership in a loop clause is not yet supported"
#guard refuses (loopSpec (loop ["invariant \\old(x) == x"]))
  "the loop clause `invariant \\old(x) == x`: the specification language"
#guard refuses (loopSpec (loop [toJson (1 : Nat)])) "a loop clause that is not text"

end Solidity.MutationKillsFrontendExprStmt

/-- info: 'Solidity.MutationKillsFrontendExprStmt.compound_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsFrontendExprStmt.compound_iff
/--
info: 'Solidity.MutationKillsFrontendExprStmt.valueCall?_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Solidity.MutationKillsFrontendExprStmt.valueCall?_sound
