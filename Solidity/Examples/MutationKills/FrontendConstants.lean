import Solidity.Frontend.SolcJson.Body

/-!
# Mutation kills: solc JSON fields, rationals and constants

Checks of the value readers of `Frontend/SolcJson/Body.lean`. The mutant comments name
one-change mutants that fail the adjacent check after surviving a selected slice of dependent
modules (protocol: `docs/audits/direction-tools/mutation-run/`). For the three rational
mutants that refuse more inputs, a proof script broke first. The H15126 controls also check
the callee kinds and the outer array dimension. Most checks pair a refused input with an
accepted neighbour.
Checks that `decide +kernel` does not settle are evaluated `#guard`s, not theorems.
-/

namespace Solidity.Examples.MutationKills.FrontendConstants
open Lean (Json)
open Solidity.Frontend

private def node (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("nodeType", .str kind) :: fields)
private def ref (id : Int) : String × Json := ("referencedDeclaration", .num id)
private def typed (type : String) (j : Json := node "Literal") : Json :=
  j.setObjVal! "typeDescriptions" (Json.mkObj [("typeString", .str type)])
private def view (q : Option Q) : Option (Int × Nat) := q.map fun q => (q.num, q.den)

/-! ## JSON fields -/

/-- `function` names an operator's callee only on an operator node.
Mutant: the kind check is dropped. -/
theorem operatorFunction_kind : J.operatorFunction? (node "Identifier" [("function", .num 7)]) = none ∧
    J.operatorFunction? (node "UnaryOperation" [("function", .num 7)]) = some 7 := by decide +kernel

/-- A type node's own reference comes before its path's.
Mutants: the two are swapped; only the path is read. -/
theorem typeRef_direct :
    J.typeRef? (node "UserDefinedTypeName" [ref 7, ("pathNode", node "IdentifierPath" [ref 11])]) = some 7 ∧
    J.typeRef? (node "UserDefinedTypeName" [ref 7]) = some 7 := by decide +kernel

/-! ## Rationals -/

-- Mutants: zero is not read before the exponent bound; the bound is 4095.
#guard view (parseRational "0e5000") == some (0, 1) && (parseRational "1e4097").isNone
#guard view (parseRational "1e4096") == some (10 ^ 4096, 1)
-- Mutant: a capital exponent mark is refused.
#guard view (parseRational "2E3") == some (2000, 1) && (parseRational "2x3").isNone

/-! ## Constant types and values -/

-- Mutant: only `int_const` counts, so a fraction has no constant type.
#guard constTy (typed "int_const 1") && constTy (typed "rational_const 1 / 2") && !constTy (typed "int256")

/-! ## Bounds of `type(T)` -/

private def typeCall (arguments : List Json) (callee : Json := node "Identifier" [("name", .str "type")])
    (kind : String := "FunctionCall") : Json :=
  node kind [("expression", callee), ("arguments", .arr arguments.toArray)]
private def tyArg (name : String) : Json :=
  node "ElementaryTypeNameExpression" [("typeName", node "ElementaryTypeName" [("name", .str name)])]
private def bound (name member : String) : Option Int := typeBound? [] (typeCall [tyArg name]) member

-- Mutants: any member is accepted; the signed maximum is off by one; `uint` has another width.
#guard bound "uint8" "name" == none
#guard bound "int8" "min" == some (-128) && bound "int8" "max" == some 127
#guard bound "uint256" "max" == some (2 ^ 256 - 1) && bound "uint" "max" == bound "uint256" "max"
-- Mutants: each part of the width check, and the integer-type check, is dropped.
#guard bound "uint264" "max" == none && bound "uint12" "max" == none && bound "uint0" "max" == none
#guard bound "bool" "max" == none
-- Mutants: the argument count, node kind or callee name is ignored.
#guard typeBound? [] (typeCall [tyArg "uint8", tyArg "uint8"]) "max" == none
#guard typeBound? [] (typeCall [tyArg "uint8"] (kind := "Conditional")) "max" == none
#guard typeBound? [] (typeCall [tyArg "uint8"] (node "Identifier" [("name", .str "f")])) "max" == none
-- H15126 (T04): accept the direct `type` identifier and refuse a member carrying the same name.
#guard bound "uint8" "max" == some 255 &&
  typeBound? [] (typeCall [tyArg "uint8"] (node "MemberAccess" [("name", .str "type")])) "max" == none
-- Mutants: the enum branches are swapped; the enum maximum is off by one.
#guard ["min", "max"].map (typeBound? [(7, 2)] (typeCall [node "Identifier" [ref 7]])) == [some 0, some 2]

/-! ## Array lengths -/

-- Mutant: the closing bracket is not required.
#guard solcArrayLength? (typed "uint256[2][3]" (node "ArrayTypeName")) == some 3 &&
  solcArrayLength? (typed "uint256[3" (node "ArrayTypeName")) == none
-- H15126: array metadata on a literal does not make it an array type node.
#guard solcArrayLength? (typed "uint256[2][3]" (node "Literal")) == none
-- H15126: only the outer fixed array contributes a dimension.
#guard solcArrayLength? (typed "mapping(uint256 => uint256[3])" (node "Mapping")) == none &&
  solcArrayLength? (typed "mapping(uint256 => uint256[3])" (node "ArrayTypeName")) == none
#guard solcArrayLength? (typed "mapping(uint256 => uint256[3])[2]" (node "ArrayTypeName")) == some 2 &&
  solcArrayLength? (typed "uint256[3][]" (node "ArrayTypeName")) == none
-- A synthetic ABI type index without a literal value exercises the metadata path.
#guard (abiTyText [] (typed "type(uint256[3] memory)" (node "IndexAccess"
  [("baseExpression", tyArg "uint256"), ("indexExpression", node "Identifier" [("name", .str "N")])]))).toOption ==
    some "uint256[3]"
#guard solcArrayLength? (typed "uint256[3] memory" (node "IndexAccess")) == none

/-! ## Compiler code -/

private def contract (kind : String := "ContractDefinition") : Json := node kind [("id", .num 5)]
/-- `type(C)`, with each part replaceable. -/
private def typeC (head : Json := node "Identifier" [ref (-27)]) (kind : String := "FunctionCall")
    (args : List Json := [node "Identifier" [ref 5]]) : Json := typeCall args head kind
/-- The code read from `owner.member`, where contract 5 has creation code `c0` and runtime code `ff`. -/
private def code (member : String) (owner : Json := typeC) (declarations : List Json := [contract])
    (kind : String := "MemberAccess") (wrap : Json → Json := id) : Option String :=
  staticCompilerBytes? declarations [(5, ("c0", "ff"))]
    (wrap (node kind [("memberName", .str member), ("expression", owner)]))

-- Mutants: branches swapped; any member; the parentheses kept.
#guard code "creationCode" == some "c0" && code "name" == none
#guard code "runtimeCode" (wrap := fun j => node "TupleExpression" [("components", .arr #[j])]) == some "ff"
-- Mutants: the node or owner kind, the callee identity, or the argument count is ignored.
#guard code "runtimeCode" (kind := "Identifier") == none
#guard code "runtimeCode" (typeC (kind := "Conditional")) == none
-- H15126 (B09): the builtin reference works on a direct identifier only.
#guard code "runtimeCode" == some "ff" &&
  code "runtimeCode" (typeC (node "MemberAccess" [ref (-27)])) == none
#guard code "runtimeCode" (typeC (node "Identifier" [ref (-28)])) == none
#guard code "runtimeCode" (typeC (args := [node "Identifier" [ref 5], node "Identifier" [ref 5]])) == none
-- Mutants: the declaration or its kind is not checked.
#guard code "runtimeCode" (declarations := []) == none
#guard code "runtimeCode" (declarations := [contract "StructDefinition"]) == none

/-! ## Literal bytes -/

/-- An odd digit count or a digit past `f` is refused.
Mutants: either is accepted; one hex digit suffices. -/
theorem validHexBytes_controls : validHexBytes "aBcF" = true ∧ validHexBytes "aBc" = false ∧
    validHexBytes "ag" = false := by decide +kernel

private def text (kind : String) (fields : List (String × Json)) : Option String :=
  (byteLiteralText kind (Json.mkObj fields)).toOption

-- Mutant: the digit check is dropped, and the `_` that `hexBytes?` skips reaches the output.
#guard text "string" [("hexValue", .str "61_62")] == none
-- Mutant: the UTF-8 check is dropped.
#guard text "unicodeString" [("hexValue", .str "ff")] == none && text "string" [("hexValue", .str "ff")] == some "hex\"ff\""
-- Mutant: text and bytes are compared by length only.
#guard text "string" [("hexValue", .str "61"), ("value", .str "a")] == some "hex\"61\"" &&
  text "string" [("hexValue", .str "61"), ("value", .str "b")] == none
-- Mutants: a hex literal needs no bytes; a missing value reads as empty.
#guard text "hexString" [("value", .str "a")] == none && text "string" [("value", .str "a")] == some "\"a\""
#guard text "string" [] == none

/-! ## Exact-width hex arguments -/

private def tuple (inline : Bool) (components : List Json) : Json :=
  node "TupleExpression" [("isInlineArray", .bool inline), ("components", .arr components.toArray)]

-- Mutants: an inline array is unwrapped; the first of two components is taken.
#guard abiUnparen? 2 (tuple false [.null]) == some .null &&
  abiUnparen? 2 (tuple true [.null]) == some (tuple true [.null]) &&
  abiUnparen? 2 (tuple false [.null, .null]) == none

private def hexArg (width : Nat) (digits : String) (kind := "number") (nodeKind := "Literal") : Option Nat :=
  (abiHexLiteral? width (typed "int_const 1"
    (node nodeKind [("kind", .str kind), ("value", .str ("0x" ++ digits))]))).map (·.val)

-- Mutant: the width bound is 33.
#guard hexArg 32 ("".pushn 'f' 64) == some (2 ^ 256 - 1) && hexArg 33 ("".pushn 'f' 66) == none
-- Mutants: the literal kind or the node kind is ignored.
#guard hexArg 1 "ab" == some 171 && hexArg 1 "ab" (kind := "hexString") == none &&
  hexArg 1 "ab" (nodeKind := "Identifier") == none

/-! ## Accepted inputs that solc never writes

Each input below has a malformed part that the reader does not refuse. -/

/-- A subdenomination that is a number is ignored, and the answer is that of `value` alone (`none`
where `value` is absent or does not parse), although an unknown name is refused
(`Examples/FrontendValidation/ConstValTotal.lean`). Mutant: it is refused too. -/
theorem constLiteral_number_unit (j : Json) (n : Lean.JsonNumber)
    (h : J.opt j "subdenomination" = some (.num n)) :
    ConstVal.constLiteral j = (J.str? j "value").bind parseRational := by
  simp only [ConstVal.constLiteral, h]
  cases J.str? j "value" <;> simp [bind, Option.bind]
  split <;> simp_all

-- Hex without digits, a point without a fraction, and separators anywhere.
#guard view (parseRational "0x") == some (0, 1) && view (parseRational "1.") == some (1, 1) &&
  view (parseRational "_1__0_") == some (10, 1)
-- A width with a leading zero; separators alone.
#guard bound "uint08" "max" == some 255 && staticCompilerLength? "_" == some 0

/-- info: 'Solidity.Examples.MutationKills.FrontendConstants.operatorFunction_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operatorFunction_kind
/-- info: 'Solidity.Examples.MutationKills.FrontendConstants.typeRef_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms typeRef_direct
/-- info: 'Solidity.Examples.MutationKills.FrontendConstants.validHexBytes_controls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms validHexBytes_controls
/-- info: 'Solidity.Examples.MutationKills.FrontendConstants.constLiteral_number_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constLiteral_number_unit

end Solidity.Examples.MutationKills.FrontendConstants
