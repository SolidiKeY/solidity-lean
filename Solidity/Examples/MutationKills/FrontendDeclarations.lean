import Solidity.Frontend.SolcJson.Contract

/-!
# Mutation kills: readers of solc declarations

The mutation checks state values of readers in `Frontend/SolcJson/Contract.lean` or
`Frontend/SolcJson/Getters.lean` that changes under a one-change mutant of it, although the
modules rechecked under that mutant still passed. The mutant of the order of the declarations
is the exception: under it `Examples/Tactics/Inheritance.lean` ran out of memory without
naming a failure. The theorems are checked by the kernel. The `#guard`s evaluate
compiled code, mostly because the reader splits strings or walks JSON through a `partial`
function, which the kernel does not reduce. The inputs are hand-written JSON, not solc
output, and each check concerns the inputs it names only.

The `writingCall` controls also check the callee's outer mutability using
`writingCall_of_view_word` and JSON regressions for nested function types.
-/

namespace Solidity.Examples.MutationKills.FrontendDeclarations

open Lean Frontend

/-! ## JSON builders -/

private def node (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("nodeType", .str kind) :: fields)
private def num (n : Int) : Json := toJson n
private def typed (t : String) : Json := Json.mkObj [("typeString", .str t)]
private def params (ps : List Json) : Json := Json.mkObj [("parameters", .arr ps.toArray)]
private def doc (s : String) : Json := Json.mkObj [("text", .str s)]
private def elem (n : String) : Json := node "ElementaryTypeName" [("name", .str n)]
private def user (n : Int) : Json :=
  node "UserDefinedTypeName" [("referencedDeclaration", num n)]
private def map (k v : Json) : Json := node "Mapping" [("keyType", k), ("valueType", v)]
private def lit (v : String) : Json := node "Literal"
  [("kind", .str "number"), ("value", .str v), ("typeDescriptions", typed s!"int_const {v}")]
private def field (n : String) (t : Json) : Json :=
  Json.mkObj [("name", .str n), ("typeName", t)]

/-- An enum 1, a contract 2, and a struct 3 whose getter
omits its array and its mapping keyed by the enum. -/
private def decls : List Json := [
  node "EnumDefinition" [("id", num 1)],
  node "ContractDefinition" [("id", num 2)],
  node "StructDefinition" [("id", num 3), ("members",
    .arr #[field "x" (elem "uint"), field "ys" (node "ArrayTypeName" [("baseType", elem "uint")]),
      field "m" (map (user 1) (elem "uint"))])]]

/-! ## Specification tags -/

-- A tag may follow a tab.
#guard tagWord? "\t@custom:key box" == some ("@custom:key", " box")
-- A hyphen belongs to the tag.
#guard tagWord? "@custom:key-x box" == some ("@custom:key-x", " box")
-- A tag starts with a letter.
#guard tagWord? "@1 box" == none
-- `ensures` needs a formula.
#guard (keyClause "ensures").isOk == false
-- `skip` takes no argument.
#guard (keyClause "skip now").isOk == false

private def spec : KeyClause := { kind := "invariant", text := "a" }
private def fn (kind vis text : String) : Json := node "FunctionDefinition"
  [("kind", .str kind), ("visibility", .str vis), ("documentation", doc text)]

-- Only an `assignable` clause is a ledger frame.
#guard !ledgerAssignable { kind := "ensures", text := "net(a) == 0" }
-- Spaces before the parenthesis of `net` do not matter.
#guard ledgerAssignable { kind := "assignable", text := "net (a)" }

/-- A precondition alone makes a specification. -/
theorem isSpecified_requires (t : String) :
    isSpecified [{ kind := "requires", text := t }] = true := by
  simp [isSpecified]

/-- A frame alone does not. -/
theorem isSpecified_assignable (t : String) :
    isSpecified [{ kind := "assignable", text := t }] = false := by
  simp [isSpecified]

-- `skip` wins over the clauses of the contract.
#guard (tagOf [spec] (fn "function" "public" "@custom:key skip")).toOption == some .skip
-- A constructor has an obligation whatever its visibility.
#guard (tagOf [] (fn "constructor" "internal" "")).toOption == some .diamond
-- The clauses of the contract win over `box`.
#guard (tagOf [spec] (fn "function" "public" "@custom:key box")).toOption == some .specified

/-! ## Payments and external calls -/

private def send (declaration : Int) : Json := node "MemberAccess"
  [("memberName", .str "send"), ("referencedDeclaration", num declaration)]
private def call (callee : Json) : Json := node "FunctionCall" [("expression", callee)]
private def ext (type : String) : Json := node "MemberAccess"
  [("memberName", .str "f"), ("typeDescriptions", typed type)]

-- Call options do not hide the callee.
#guard nativePaymentCallee (node "FunctionCallOptions" [("expression", send (-1))])
-- The type identity alone marks a native transfer.
#guard nativePaymentCallee (node "Identifier" [("typeDescriptions", Json.mkObj
  [("typeIdentifier", .str "t_function_transfer_nonpayable$_t_uint256_$returns$__$")])])
-- A declared function named `send` is no payment.
#guard !nativePaymentCallee (send 7)
-- Naming `send` without calling it pays nothing.
#guard !nativePayment (send (-1))
-- A `try` whose callee is not known to be `view` or `pure` may write.
#guard writingCall (node "TryStatement" [])
-- A call to a `view` function does not.
#guard !writingCall (call (ext "function () view external"))
-- Naming either low-level call counts as writing.
#guard writingCall (node "MemberAccess" [("memberName", .str "delegatecall")])
#guard writingCall (node "MemberAccess" [("memberName", .str "call")])

/-- A read-only callee type keeps the importer from flagging the root call
as writing. The remaining nodes contain no candidate writing site.
The historical theorem name keeps the existing axiom pin. -/
theorem writingCall_of_view_word {f e : Json} {rest : List Json}
    (hn : J.nodes f = f :: rest) (hf : J.kind f = "FunctionCall")
    (he : J.opt f "expression" = some e)
    (readOnly : callTypeReadOnly (J.tyStr e) = true)
    (hr : ∀ n ∈ rest, J.kind n ≠ "TryStatement" ∧ J.kind n ≠ "FunctionCall" ∧
      (J.str? n "memberName").getD "" ∉ ["call", "delegatecall"]) :
    writingCall f = false := by
  unfold writingCall
  rw [hn, List.any_cons, Bool.or_eq_false_iff]
  refine ⟨by simp [hf, he, readOnly], List.any_eq_false.mpr fun n h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr n h
  simp_all

/-- The JSON of a call `x.f(1)` whose callee has this type string. `writingCall` reads the string;
the argument need not fit the type. -/
private def memberCall (type : String) : Json := node "FunctionCall"
  [("expression", node "MemberAccess" [("memberName", .str "f"),
      ("expression", node "Identifier" [("name", .str "x")]),
      ("typeDescriptions", typed type)]),
    ("arguments", .arr #[lit "1"])]

/-- Use a function-value callee so only the `TryStatement` branch can flag the call. -/
private def tryCall (type : String) : Json :=
  node "TryStatement" [("externalCall",
    call (node "Identifier" [("typeDescriptions", typed type)]))]

-- A callback or returned function can be read-only even when the callee itself may write.
#guard writingCall (memberCall "function (function () view external) external")
#guard writingCall (memberCall "function () external returns (function () view external)")
#guard writingCall (tryCall "function (function () view external) external")
#guard writingCall (memberCall "function (uint256) external")

-- The outer qualifier decides both for direct calls and for try.
#guard !writingCall (memberCall "function () pure external")
#guard !writingCall (tryCall "function (function () external) view external")
#guard !writingCall (tryCall "function () pure external returns (function () external)")

-- solc's library delegate-call types can omit the visibility marker.
#guard !writingCall (node "TryStatement" [("externalCall",
  memberCall "function (uint256,bool) view returns (uint256)")])

-- An unbalanced type cannot establish read-only mutability.
#guard writingCall (memberCall "function () view external returns (uint256")
#guard writingCall (tryCall "function () view external returns (uint256")

/-! ## Reachability and inheritance -/

private def graph (f : Int) : List Int := if f = 1 then [2, 3] else if f = 3 then [4] else []

/-- `reach` fails when its bound has run out. -/
theorem reach_out_of_fuel (calls : Int → List Int) (path done : List Int) (f : Int) :
    (reach calls 0 path done f).toOption = none := rfl

/-- The error of a read that fails. -/
private def failure {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

/-- `checkedReach` refuses a cycle as one, here a declaration that inherits itself; without
the check the bound would run out instead. -/
theorem checkedReach_cycle : failure (checkedReach (fun i => .ok [i]) 3 [] [] 1) =
    some "cyclic inheritance or override metadata" := by decide +kernel

/-- It fails when its bound runs out. -/
theorem checkedReach_out_of_fuel : failure (checkedReach (fun i => .ok (graph i)) 2 [] [] 1) =
    some "inheritance metadata traversal exceeded its bound" := by decide +kernel

/-- A string for the metadata field is an error, not an empty list. -/
theorem metadataIds_not_array :
    (metadataIds (Json.mkObj [("k", .str "1")]) "k").toOption = none := by decide +kernel

/-- So is a string among the entries. -/
theorem metadataIds_bad_entry :
    (metadataIds (Json.mkObj [("k", .arr #[num 1, .str "2"])]) "k").toOption = none := by
  decide +kernel

private def over (id : Int) (bases : List Int) : Json :=
  Json.mkObj [("id", num id), ("b", toJson bases)]
private def aliases (all implementations : List Json) : Option (List (Int × Int)) :=
  (overrideAliases all implementations "b").toOption

/-- An implementation is no alias of itself. -/
theorem overrideAliases_strict :
    aliases [over 1 [], over 2 [1]] [over 2 [1]] = some [(1, 2)] := by decide +kernel

/-- The aliases keep the order of the implementations, so the first one wins. -/
theorem overrideAliases_order :
    aliases [over 1 [], over 2 [1], over 3 [1]] [over 3 [1], over 2 [1]] =
      some [(1, 3), (1, 2)] := by decide +kernel

/-- Here the declaration of base 1 is missing, an error. -/
theorem overrideAliases_missing : aliases [over 2 [1]] [over 2 [1]] = none := by
  decide +kernel

private def contract (id : Int) (bases order : List Int) : Json := node "ContractDefinition"
  [("id", num id),
    ("baseContracts", toJson (bases.map fun b =>
      Json.mkObj [("baseName", Json.mkObj [("referencedDeclaration", num b)])])),
    ("linearizedBaseContracts", toJson order)]

/-- An order that does not start with the contract itself is refused as malformed.
Without that test the later comparison still refuses it, as a disagreement. -/
theorem contractLineage_wrong_head :
    (match contractLineage [contract 1 [] [1], contract 2 [1] [1, 2]]
        (contract 2 [1] [1, 2]) with
      | .ok _ => ""
      | .error message => message) =
      "missing or malformed Solc C3 linearization; regenerate this fixture" := by
  decide +kernel

/-! ## Storage tuples and initializers -/

private def ret (type location name : String) : Json := node "VariableDeclaration"
  [("name", .str name), ("storageLocation", .str location), ("typeName", elem type)]
/-- `storageTuplePlan?` of a function returning a storage `uint` and the literal `v : t`. -/
private def tuple (visibility : String) (virtual : Bool) (name t v text : String) :
    Option (Nat × List String × List String) :=
  (storageTuplePlan? [] (node "FunctionDefinition"
    [("visibility", .str visibility), ("virtual", .bool virtual), ("documentation", doc text),
      ("returnParameters", params [ret "uint" "storage" name, ret t "default" ""]),
      ("body", node "Block" [("statements", .arr #[node "Return" [("expression",
        node "TupleExpression" [("components",
          .arr #[node "Identifier" [], lit v])])]])])])).map
    fun p => (p.index, p.types, p.literals)

-- The accepted cases: the refusals below change one argument each.
#guard (tuple "internal" false "" "uint8" "1" "").isSome
#guard (tuple "internal" false "" "int8" "127" "").isSome
-- A public function has a runtime frame.
#guard (tuple "public" false "" "uint8" "1" "").isNone
-- A virtual function may be overridden.
#guard (tuple "internal" true "" "uint8" "1" "").isNone
-- 128 is no `int8`.
#guard (tuple "internal" false "" "int8" "128" "").isNone
-- A named result.
#guard (tuple "internal" false "r" "uint8" "1" "").isNone
-- A documented function may carry clauses.
#guard (tuple "internal" false "" "uint8" "1" "note").isNone

private def var (id : Int) (fields : List (String × Json)) : Json :=
  node "VariableDeclaration" (("id", num id) :: fields)
private def rendered (kept : List (String × String × Json)) :
    Option (List (String × Option String)) :=
  (renderInitializers kept default [] [] (fun _ => []) (fun _ => []) true).toOption.map
    (·.map (·.2))

-- Declarations keep their order.
#guard rendered [("a", "uint", var 1 []), ("b", "uint", var 2 [])] ==
  some [("uint «a»;", none), ("uint «b»;", none)]
-- A transient variable has no initializer.
#guard (rendered [("a", "uint",
  var 1 [("storageLocation", .str "transient"), ("value", lit "1")])]).isNone

/-! ## Signatures and source functions -/

/-- A payable address has the ABI name `address`. -/
theorem sourceAbiType_payable (n : Nat) :
    sourceAbiType [] (n + 1) (elem "address payable") = some "address" := rfl

/-- An internal function type has no ABI name. -/
theorem sourceAbiType_internal_function :
    sourceAbiType [] 3 (node "FunctionTypeName" [("visibility", .str "internal")]) = none := by
  decide +kernel

-- A fixed array keeps its length.
#guard sourceAbiType [] 3 (node "ArrayTypeName" [("baseType", elem "uint"),
  ("length", lit "3"), ("typeDescriptions", typed "uint256[3]")]) == some "uint256[3]"

/-- Contract 2 has the ABI name `address`. -/
theorem sourceAbiType_contract : sourceAbiType decls 3 (user 2) = some "address" := by
  decide +kernel

-- No space separates the parameters.
#guard sourceAbiSignature [] (node "FunctionDefinition" [("name", .str "f"),
  ("parameters", params [field "" (elem "uint"), field "" (elem "bool")])]) ==
    some "f(uint256,bool)"

private def source (key value : String) : Option SourceFunction :=
  (sourceFunction [] (node "FunctionDefinition" [(key, .str value)]) .selected false).toOption

-- The mutability is read as written.
#guard (source "stateMutability" "view").any (·.mutability matches .viewFn)
#guard (source "stateMutability" "payable").any (·.mutability matches .payable)
-- And so is the visibility.
#guard (source "visibility" "private").any (·.callable matches .local .privateFn)
-- `receive` is not the fallback.
#guard (source "kind" "receive").any (·.callable matches .receive _)

/-! ## Public getters -/

-- Every mapping key is a parameter, also the third.
#guard (publicGetterPlan [] [] [] (var 9 [("typeName", map (elem "uint") (map (elem "bool")
  (map (elem "address") (elem "uint"))))]) "m").toOption.any
  (·.abiParams == ["uint256", "bool", "address"])
-- A declaration without an identity is refused.
#guard (publicGetterPlan [] [] [] (node "VariableDeclaration" [("typeName", elem "uint")])
  "m").toOption.isNone

/-- The enum key of this mapping makes its signature nominal. -/
theorem getterNominalSignature_key :
    getterNominalSignature decls 3 (map (user 1) (elem "uint")) = true := by decide +kernel

/-- The enum key of struct 3 does not count, as the getter omits that field. -/
theorem getterNominalSignature_omitted :
    getterNominalSignature decls 4 (user 3) = false := by decide +kernel

/-- When the bound runs out the signature counts as nominal, the cautious answer. -/
theorem getterNominalSignature_zero (ds : List Json) (t : Json) :
    getterNominalSignature ds 0 t = true := rfl

private def identity : Option SourceFunction := (publicGetterIdentity
  (Json.mkObj [("name", .str "m"), ("functionSelector", .str "01020304")])
  { inputs := [{ name := "k", type := "uint", sourceName := "k", abiType := "uint256" }]
    first := { name := "r", type := "uint", value := "m[k]" } }).toOption

-- A getter is a `view` function.
#guard identity.any (·.mutability matches .viewFn)
-- Its identity keeps the selector solc wrote, here not the hash of the signature.
#guard identity.any fun f => f.callable matches .getter 0x01020304

end Solidity.Examples.MutationKills.FrontendDeclarations

/-- info: 'Solidity.Examples.MutationKills.FrontendDeclarations.isSpecified_requires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.isSpecified_requires
/-- info: 'Solidity.Examples.MutationKills.FrontendDeclarations.isSpecified_assignable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.isSpecified_assignable
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.writingCall_of_view_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.writingCall_of_view_word
/-- info: 'Solidity.Examples.MutationKills.FrontendDeclarations.reach_out_of_fuel' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.reach_out_of_fuel
/-- info: 'Solidity.Examples.MutationKills.FrontendDeclarations.checkedReach_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.checkedReach_cycle
/-- info: 'Solidity.Examples.MutationKills.FrontendDeclarations.checkedReach_out_of_fuel' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.checkedReach_out_of_fuel
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.metadataIds_not_array' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.metadataIds_not_array
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.metadataIds_bad_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.metadataIds_bad_entry
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.overrideAliases_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.overrideAliases_strict
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.overrideAliases_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.overrideAliases_order
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.overrideAliases_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.overrideAliases_missing
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.contractLineage_wrong_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.contractLineage_wrong_head
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_payable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_payable
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_internal_function' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_internal_function
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_contract
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.getterNominalSignature_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.getterNominalSignature_key
/--
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.getterNominalSignature_omitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.getterNominalSignature_omitted
/-- info: 'Solidity.Examples.MutationKills.FrontendDeclarations.getterNominalSignature_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.getterNominalSignature_zero
