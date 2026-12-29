import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Frontend.SolcJson.CallMetadataControls
import Solidity.Frontend.SolcJson.CallMetadataPath
import Solidity.Frontend.SolcJson.Contract
import Solidity.Frontend.SolcJson.TryPanicSourceCaller

/-!
# Mutation kills: call metadata and finite dispatch

Outside the last section, each theorem and most `#guard`s state a value of a validator of
`Goals/FrontendValidation.lean` (call metadata, literal readers, callee tests,
`FiniteDispatch.parseType`, `parseCallable`, `candidate`), or of `FiniteDispatch.inspectCall`,
that changes under a one-change mutant of that definition, although the modules naming the
definition still checked under it (protocol: `docs/audits/direction-tools/mutation-run/`);
the other `#guard`s are positive controls.
A `#guard` runs the definition; it is used where the kernel cannot reduce it (opaque string
functions, `partial` definitions and the equality test on `Json`). The JSON is synthetic,
or an edited copy of the pinned fixture.

The last section records two defects of the originals, unchanged here.
-/

namespace Solidity.Examples.MutationKills.FrontendCallMetadata
open Lean (Json toJson)
open Solidity.Frontend
open Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str

section CallMetadata
open CallMetadata CallMetadata.Controls CallMetadata.Data

/-- An `ast` without readable provenance is refused as a profile, not as a call. -/
theorem unreadable_provenance_refusal :
    (readProfile (Json.mkObj [("ast", .null)])).map (fun _ => ()) = .error .profile := by rfl

/-- Square brackets nest inside the parameter list. -/
theorem array_parameter_qualifiers :
    outerQualifiers? "function (uint256[] memory) external" = some ["function", "external"] := by rfl

/-- A second group of types must follow the word `returns`. -/
theorem second_group_needs_returns :
    outerQualifiers? "function () external payable (uint256)" = none := by rfl

/-- The mutability may follow `external`. -/
theorem external_first_qualifiers :
    outerQualifiers? "function () external view" = some ["function", "external", "view"] := by rfl

/-- `nonpayable` is no qualifier of a function type string. -/
theorem nonpayable_qualifier_refused :
    outerQualifiers? "function () nonpayable external" = none := by rfl

/-- A `modifier` type has no function envelope. -/
theorem modifier_type_refused : outerQualifiers? "modifier (uint256) external" = none := by rfl

private def field (j : Json) (key : String) : Json := (j.getObjVal? key).toOption.getD .null

private def fixtureFor (evm : String) : Json :=
  let header := field legacyFixture "header"
  set legacyFixture "header" (set header "settings" (set (field header "settings") "evmVersion" (.str evm)))

/-- `STATICCALL` starts at Byzantium: two of the targets before it have none. -/
theorem static_targets :
    ["tangerineWhistle", "spuriousDragon", "byzantium"].map
      (fun evm => (profile (fixtureFor evm)).bind staticTarget?) =
    [some false, some false, some true] := by rfl

private def decl : Json := legacyDeclarations.getD 2 .null

private def run (declaration call : Json) : Except Refusal (Bool × Nat × Int) :=
  summary (profile legacyFixture) [declaration] call

private def withDeclaration (key value : String) : Json := set decl key (.str value)
private def withCallee (key : String) (value : Json) : Json :=
  set legacyCall_id "expression" (set callee key value)
private def accepted : Except Refusal (Bool × Nat × Int) := .ok (true, 35, 8)

/-- Edits of the fixture call: another node type, another kind, a callee that is no member access
and one argument too many are refused; site 0 is accepted. -/
theorem call_shapes :
    [run decl (set legacyCall_id "nodeType" (.str "FunctionCallOptions")),
     run decl (set legacyCall_id "kind" (.str "typeConversion")),
     run decl (withCallee "nodeType" (.str "FunctionCallOptions")),
     run decl (set legacyCall_id "arguments" (.arr #[.null, .null])),
     run decl (set legacyCall_id "id" (toJson (0 : Int)))] =
    [.error .callShape, .error .callShape, .error .callShape, .error .arity, .ok (true, 0, 8)] := by rfl

/-- Edits of the fixture declaration: a modifier, a constructor, an empty name, `internal` and a
negative identity are refused; `public` is accepted. -/
theorem declaration_shapes :
    [run (withDeclaration "nodeType" "ModifierDefinition") legacyCall_id,
     run (withDeclaration "kind" "constructor") legacyCall_id,
     run (withDeclaration "name" "") (withCallee "memberName" (.str "")),
     run (withDeclaration "visibility" "internal") legacyCall_id,
     run (withDeclaration "visibility" "public") legacyCall_id,
     run (set decl "id" (toJson (-1 : Int))) (withCallee "referencedDeclaration" (toJson (-1 : Int)))] =
    [.error .functionKind, .error .functionKind, .error .name, .error .visibility, accepted,
     .error .declaration] := by rfl

/-- Edits of the fixture: `constant` as mutability, and `nonpayable` against a `view` and a `payable`
callee type, are refused. -/
theorem mutability_disagreements :
    [run (withDeclaration "stateMutability" "constant")
       (withCalleeType "function (uint256) external returns (uint256)"),
     run (withDeclaration "stateMutability" "nonpayable")
       (withCalleeType "function (uint256) view external returns (uint256)"),
     run (withDeclaration "stateMutability" "nonpayable")
       (withCalleeType "function (uint256) payable external returns (uint256)")] =
    [.error .mutability, .error .mutability, .error .mutability] := by rfl

end CallMetadata

section TryPanic

private def numeral (nodeType value : String) : Json :=
  Json.mkObj [("nodeType", .str nodeType), ("kind", .str "number"), ("value", .str value)]

private def maxWord : String := "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"

/-- The largest word is a Yul literal. -/
theorem largest_yul_literal :
    (TryPanicSourcePlan.literal? (numeral "YulLiteral" maxWord)).map (·.val) = some (2 ^ 256 - 1) := by decide +kernel

/-- The largest word is an argument literal. -/
theorem largest_argument :
    (TryPanicSourceCaller.argument? (numeral "Literal" maxWord)).map (·.val) = some (2 ^ 256 - 1) := by decide +kernel

end TryPanic

section Callees

private def node (nodeType type : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("nodeType", .str nodeType),
    ("typeDescriptions", Json.mkObj [("typeString", .str type)])] ++ fields)
private def name (text : String) (id : Int := 1) : Json :=
  node "Identifier" "" [("name", .str text), ("referencedDeclaration", toJson id)]
private def member (type : String) (receiver : Json) (nodeType : String := "MemberAccess") : Json :=
  node nodeType type [("expression", receiver)]
private def paren (inner : Json) : Json := node "TupleExpression" "" [("components", .arr #[inner])]

#guard [name "Base", name "this", name "super", name "Other" 2].map
  (fun receiver => isBaseMember [1] (member "" receiver)) == [true, false, false, false]

/-- An `IdentifierPath` receiver is no base, and a `FunctionCallOptions` callee no base member. -/
theorem base_member_kinds :
    isBaseMember [1] (member "" (node "IdentifierPath" "" [("referencedDeclaration", toJson (1 : Int))])) = false ∧
    isBaseMember [1] (member "" (name "Base") "FunctionCallOptions") = false := by constructor <;> rfl

#guard isExternalMember (member "function () external" (node "Identifier" "contract C"))
#guard !isExternalMember (member "function () external" (node "Identifier" "struct C.S memory"))
#guard !isExternalMember (member "function ()" (node "Identifier" "library L"))
#guard !isExternalMember (node "Identifier" "function () external")

#guard isValueCallee (node "IndexAccess" "function ()")
#guard isValueCallee (member "function ()" (node "Identifier" "struct C.S memory"))
#guard !isValueCallee (member "function ()" (node "Identifier" "struct C.S[] memory"))
#guard !isValueCallee (node "IndexAccess" "uint256")

#guard isSuperMember (paren (member "" (paren (name "super"))))
#guard isSuperMember (member "" (paren (name "super")))
#guard !isSuperMember (member "" (name "this"))

private def effect : Json := node "FunctionCall" "" [("kind", .str "functionCall")]
#guard !condCalleeOk (node "FunctionCall" "" [("expression", name "f"), ("arguments", .arr #[effect])])

private def conditional (nodeType : String := "Conditional") : Json := node nodeType ""
  [("condition", name "c"), ("trueExpression", name "f"), ("falseExpression", name "g")]
private def called (callee : Json) (nodeType : String := "FunctionCall") : Json :=
  node nodeType "" [("expression", callee)]
#guard condCallee? (called (conditional)) == some (name "c", called (name "f"), called (name "g"))
#guard (condCallee? (called (conditional) "ExpressionStatement")).isNone
#guard (condCallee? (called (conditional "IndexAccess"))).isNone

end Callees

section Dispatch
open FiniteDispatch

#guard ["uint12", "uint08", "bytes1[] memory", "struct memory"].all fun s => (parseType 2 s).isNone
#guard parseType 2 "uint256[] storage pointer" == some (.storageArray (.word false 31))
#guard parseType 2 "struct C.S storage pointer" == some (.nominal "C.S" true)
#guard parseType 2 "int256" == some (.word true 31)
#guard parseType 2 "address" == some .address
#guard parseCallable 2 "function (address) external returns (bool)" == some (true, ⟨[.address], [.bool]⟩)
#guard parseCallable 2 "function (address)" == some (false, ⟨[.address], []⟩)

private def param (type : String) (location : String := "default") : Json :=
  node "VariableDeclaration" type [("storageLocation", .str location),
    ("typeName", node "ElementaryTypeName" "" [("name", .str type)])]
private def function (parameter : Json) (fields : List (String × Json) := []) : Json :=
  node "FunctionDefinition" "" ([("id", toJson (7 : Int)), ("name", .str "f"),
    ("parameters", Json.mkObj [("parameters", .arr #[parameter])]),
    ("returnParameters", Json.mkObj [("parameters", .arr #[])])] ++ fields)

private def scalar : Candidate := candidate [] 7 "f_1" (function (param "address"))
#guard scalar.source == some ⟨[.address], []⟩
private def erased : Candidate := candidate [] 7 "f" (function
  (node "VariableDeclaration" "C.Price" [("typeName", node "ElementaryTypeName" "" [("name", .str "uint256")])]))
#guard erased.source == none && erased.native == some ⟨[.word false 31], []⟩
#guard scalar.sourceName == "f" && scalar.modelName == "f_1" && scalar.visibility == ""
#guard (candidate [] 7 "f" (function (param "mapping(uint256 => uint256)" "storage"))).reference

/-- Dispatch of one call through a variable of type `type`: its targets and
the number of calls it leaves unresolved. -/
private def dispatch (type : String) (target : Candidate) (overrides : List Candidate := []) :
    List Int × Nat :=
  let holder := node "VariableDeclaration" type [("id", toJson (9 : Int))]
  let result := inspectCall [holder] (target :: overrides)
    (overrides.map fun other => (target.id, other.id)) (called (node "Identifier" type
    [("referencedDeclaration", toJson (9 : Int))]))
  (result.targets, result.unresolved.length)

private def external : Candidate :=
  { id := 7, sourceName := "f", kind := "function", modelName := "f", visibility := "public",
    reference := false, source := some ⟨[.word false 31], []⟩, native := some ⟨[.word false 31], []⟩ }
#guard dispatch "function (uint256) external" external == ([7], 0)
#guard dispatch "function (address) external" external == ([], 1)
#guard dispatch "function (uint256) external" { external with native := none } == ([], 1)
#guard dispatch "function (uint256) external" { external with visibility := "internal" } == ([], 1)
#guard dispatch "function (uint256)" { external with kind := "getter", getter := true } == ([], 0)

-- An overridden candidate is checked itself, not only the function that overrides it.
#guard dispatch "function (address) external" { external with source := some ⟨[.address], []⟩ }
  [{ external with id := 8, source := some ⟨[.address], []⟩ }] == ([7, 8], 0)
#guard dispatch "function (address) external" external
  [{ external with id := 8, source := some ⟨[.address], []⟩ }] == ([], 1)
#guard dispatch "function (uint256) external" { external with visibility := "internal" }
  [{ external with id := 8 }] == ([], 1)

end Dispatch

section Defects
open FiniteDispatch

/-! The theorem and the last three guards hold of the originals; a repair should make them fail. -/

private def library : Json := node "Identifier" "type(library L)" [("name", .str "L")]

/-- An internal member whose parameter is an external function passes the test for an
external callee: `isExternalMember` looks for ` external` anywhere in the type, not in its
outer qualifiers (compare `CallMetadata.outerQualifiers?`). -/
theorem internal_member_with_callback_is_external :
    isExternalMember (member "function (function () external)" library) = true := by
  have starts : "function (function () external)".startsWith "function " = true :=
    (startsWith_mk _ _).trans rfl
  have parts : ("function (function () external)".splitOn " external").length = 2 := by
    simp (decide := true) [String.splitOn, String.splitOnAux]
  have type : J.tyStr (member "function (function () external)" library) =
      "function (function () external)" := rfl
  have receiver : "type(library L)".startsWith "struct " = false := (startsWith_mk _ _).trans rfl
  have kind : (J.kind (member "function (function () external)" library) == "MemberAccess") = true := rfl
  have expression : J.opt (member "function (function () external)" library) "expression" =
      some library := rfl
  have receiverType : J.tyStr library = "type(library L)" := rfl
  simp only [isExternalMember, type, kind, expression, starts, parts, Option.any, receiverType, receiver]
  rfl

/-- Dispatch of a call of type `type` to a function whose one parameter is the struct
`struct` in `location`. -/
private def named (struct location type : String) : List Int × Nat :=
  dispatch type (candidate [] 7 "f" (function (param ("struct " ++ struct) location)))

#guard named "C.S" "memory" "function (struct C.S memory)" == ([7], 0)
#guard named "C.S" "memory" "function (struct C.S storage pointer)" == ([], 0)

-- `sourceComponent` reads the end of the struct name `C.Sstorage` as its location: a function
-- of a `C.Sstorage memory` is a target of a call that passes a `C.S storage`, ...
#guard named "C.Sstorage" "memory" "function (struct C.S storage pointer)" == ([7], 0)
-- ... and is dropped, with nothing left unresolved, from the call that passes its own type.
#guard named "C.Sstorage" "memory" "function (struct C.Sstorage memory)" == ([], 0)
-- A struct name ending in `ref` gets no location at all, and its function is dropped too.
#guard named "C.Sref" "memory" "function (struct C.Sref memory)" == ([], 0)

end Defects

/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.unreadable_provenance_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unreadable_provenance_refusal
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.array_parameter_qualifiers' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms array_parameter_qualifiers
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.second_group_needs_returns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms second_group_needs_returns
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.external_first_qualifiers' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms external_first_qualifiers
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.nonpayable_qualifier_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms nonpayable_qualifier_refused
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.modifier_type_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms modifier_type_refused
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.static_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms static_targets
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.call_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_shapes
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.declaration_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaration_shapes
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.mutability_disagreements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mutability_disagreements
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.largest_yul_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms largest_yul_literal
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.largest_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms largest_argument
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.base_member_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_member_kinds
/-- info: 'Solidity.Examples.MutationKills.FrontendCallMetadata.internal_member_with_callback_is_external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms internal_member_with_callback_is_external

end Solidity.Examples.MutationKills.FrontendCallMetadata
