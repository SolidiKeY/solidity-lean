import Solidity.Frontend.SolcJson.Contract

/-!
# Mutation kills: readers of solc declarations

Each check states a value of a reader of `Frontend/SolcJson/Contract.lean` or
`Frontend/SolcJson/Getters.lean` that changes under a one-change mutant of it (named by
its number in the run), although the modules rechecked under that mutant still passed.
F50 is the exception: under it `Examples/Tactics/Inheritance.lean` ran out of memory
without naming a failure. The theorems are checked by the kernel. The `#guard`s evaluate
compiled code, mostly because the reader splits strings or walks JSON through a `partial`
function, which the kernel does not reduce. The inputs are hand-written JSON, not solc
output, and each check concerns the inputs it names only.

`writingCall_of_view_word` is a defect of the original, not a mutant: a word `view` or
`pure` in the callee's type, such as that of a callback parameter, hides a writing call.
The flag it computes is reported by the importer; no verdict is known to depend on it.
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
private def array (t : Json) : Json := node "ArrayTypeName" [("baseType", t)]
private def lit (v : String) : Json := node "Literal"
  [("kind", .str "number"), ("value", .str v), ("typeDescriptions", typed s!"int_const {v}")]
private def field (n : String) (t : Json) : Json :=
  Json.mkObj [("name", .str n), ("typeName", t)]

/-- An enum 1, a contract 2, a struct 3 of two scalars, and a struct 4 whose getter
omits its array and its mapping keyed by the enum. -/
private def decls : List Json := [
  node "EnumDefinition" [("id", num 1), ("members",
    .arr #[Json.mkObj [("name", .str "A")], Json.mkObj [("name", .str "B")]])],
  node "ContractDefinition" [("id", num 2)],
  node "StructDefinition" [("id", num 3), ("members",
    .arr #[field "a" (elem "bool"), field "b" (elem "uint")])],
  node "StructDefinition" [("id", num 4), ("members",
    .arr #[field "x" (elem "uint"), field "ys" (array (elem "uint")),
      field "m" (map (user 1) (elem "uint"))])]]

/-! ## Specification tags -/

-- F01: a tag may follow a tab.
#guard tagWord? "\t@custom:key box" == some ("@custom:key", " box")
-- F02: a hyphen belongs to the tag.
#guard tagWord? "@custom:key-x box" == some ("@custom:key-x", " box")
-- F03: a tag starts with a letter.
#guard tagWord? "@1 box" == none
-- F05: `ensures` needs a formula.
#guard (keyClause "ensures").isOk == false
-- F06: `skip` takes no argument.
#guard (keyClause "skip now").isOk == false

private def spec : KeyClause := { kind := "invariant", text := "a" }
private def fn (kind vis text : String) : Json := node "FunctionDefinition"
  [("kind", .str kind), ("visibility", .str vis), ("documentation", doc text)]

-- F11: only an `assignable` clause is a ledger frame.
#guard !ledgerAssignable { kind := "ensures", text := "net(a) == 0" }
-- F12: spaces before the parenthesis of `net` do not matter.
#guard ledgerAssignable { kind := "assignable", text := "net (a)" }

/-- F13: a precondition alone makes a specification. -/
theorem isSpecified_requires (t : String) :
    isSpecified [{ kind := "requires", text := t }] = true := by
  simp [isSpecified]

/-- F14: a frame alone does not. -/
theorem isSpecified_assignable (t : String) :
    isSpecified [{ kind := "assignable", text := t }] = false := by
  simp [isSpecified]

-- F15: `skip` wins over the clauses of the contract.
#guard (tagOf [spec] (fn "function" "public" "@custom:key skip")).toOption == some .skip
-- F17: a constructor has an obligation whatever its visibility.
#guard (tagOf [] (fn "constructor" "internal" "")).toOption == some .diamond
-- F19: the clauses of the contract win over `box`.
#guard (tagOf [spec] (fn "function" "public" "@custom:key box")).toOption == some .specified

/-! ## Payments and external calls -/

private def send (declaration : Int) : Json := node "MemberAccess"
  [("memberName", .str "send"), ("referencedDeclaration", num declaration)]
private def call (callee : Json) : Json := node "FunctionCall" [("expression", callee)]
private def ext (type : String) : Json := node "MemberAccess"
  [("memberName", .str "f"), ("typeDescriptions", typed type)]

-- F20: call options do not hide the callee.
#guard nativePaymentCallee (node "FunctionCallOptions" [("expression", send (-1))])
-- F21: the type identity alone marks a native transfer.
#guard nativePaymentCallee (node "Identifier" [("typeDescriptions", Json.mkObj
  [("typeIdentifier", .str "t_function_transfer_nonpayable$_t_uint256_$returns$__$")])])
-- F22: a declared function named `send` is no payment.
#guard !nativePaymentCallee (send 7)
-- F24: naming `send` without calling it pays nothing.
#guard !nativePayment (send (-1))
-- F25: a `try` whose callee is not known to be `view` or `pure` may write.
#guard writingCall (node "TryStatement" [])
-- F26: so may an external call.
#guard writingCall (call (ext "function (uint256) external"))
-- F27: a call to a `view` function does not.
#guard !writingCall (call (ext "function () view external"))
-- F28, F29: naming either low-level call counts as writing.
#guard writingCall (node "MemberAccess" [("memberName", .str "delegatecall")])
#guard writingCall (node "MemberAccess" [("memberName", .str "call")])

/-- **Defect of `writingCall`.** An external call reads as non-writing as soon as the word
`view` or `pure` occurs in the callee's type: the mutability is not told apart from that
of a function type among the parameters or results. The last hypothesis says that the
receiver and the arguments hold no call of their own. -/
theorem writingCall_of_view_word {f e : Json} {rest : List Json} {w : String}
    (hn : J.nodes f = f :: rest) (hf : J.kind f = "FunctionCall")
    (he : J.opt f "expression" = some e)
    (hw : w = "view" ∨ w = "pure") (hv : w ∈ (J.tyStr e).splitOn " ")
    (hr : ∀ n ∈ rest, J.kind n ≠ "TryStatement" ∧ J.kind n ≠ "FunctionCall" ∧
      (J.str? n "memberName").getD "" ∉ ["call", "delegatecall"]) :
    writingCall f = false := by
  have hv' : ((J.tyStr e).splitOn " ").any (fun w => w == "pure" || w == "view") = true :=
    List.any_eq_true.mpr ⟨w, hv, by rcases hw with rfl | rfl <;> decide⟩
  unfold writingCall
  rw [hn, List.any_cons, Bool.or_eq_false_iff]
  refine ⟨by simp [hf, he, hv', -List.any_eq_true], List.any_eq_false.mpr fun n h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr n h
  simp_all

/-- `x.f(1)` for a callee of the given type. -/
private def memberCall (type : String) : Json := node "FunctionCall"
  [("expression", node "MemberAccess" [("memberName", .str "f"),
      ("expression", node "Identifier" [("name", .str "x")]),
      ("typeDescriptions", typed type)]),
    ("arguments", .arr #[lit "1"])]

-- The first two callees are not `view` themselves, so their calls may write like the third.
#guard !writingCall (memberCall "function (function () view external) external")
#guard !writingCall (memberCall "function () external returns (function () view external)")
#guard writingCall (memberCall "function (uint256) external")
-- The `try` clause tests the same words.
#guard !writingCall (node "TryStatement" [("externalCall",
  memberCall "function (function () view external) external")])

/-! ## Reachability and inheritance -/

private def graph (f : Int) : List Int := if f = 1 then [2, 3] else if f = 3 then [4] else []

/-- F32: `reach` fails when its bound has run out. -/
theorem reach_out_of_fuel (calls : Int → List Int) (path done : List Int) (f : Int) :
    (reach calls 0 path done f).toOption = none := rfl

/-- F33: `checkedReach` refuses a cycle, here a declaration that inherits itself. -/
theorem checkedReach_cycle :
    (checkedReach (fun i => .ok [i]) 3 [] [] 1).toOption = none := by decide +kernel

/-- F34: it fails when its bound runs out. -/
theorem checkedReach_out_of_fuel :
    (checkedReach (fun i => .ok (graph i)) 2 [] [] 1).toOption = none := by decide +kernel

/-- F36: a string for the metadata field is an error, not an empty list. -/
theorem metadataIds_not_array :
    (metadataIds (Json.mkObj [("k", .str "1")]) "k").toOption = none := by decide +kernel

/-- F37: so is a string among the entries. -/
theorem metadataIds_bad_entry :
    (metadataIds (Json.mkObj [("k", .arr #[num 1, .str "2"])]) "k").toOption = none := by
  decide +kernel

private def over (id : Int) (bases : List Int) : Json :=
  Json.mkObj [("id", num id), ("b", toJson bases)]
private def aliases (all implementations : List Json) : Option (List (Int × Int)) :=
  (overrideAliases all implementations "b").toOption

/-- F38: an implementation is no alias of itself. -/
theorem overrideAliases_strict :
    aliases [over 1 [], over 2 [1]] [over 2 [1]] = some [(1, 2)] := by decide +kernel

/-- F39: the aliases keep the order of the implementations, so the first one wins. -/
theorem overrideAliases_order :
    aliases [over 1 [], over 2 [1], over 3 [1]] [over 3 [1], over 2 [1]] =
      some [(1, 3), (1, 2)] := by decide +kernel

/-- F40: here the declaration of base 1 is missing, an error. -/
theorem overrideAliases_missing : aliases [over 2 [1]] [over 2 [1]] = none := by
  decide +kernel

private def contract (id : Int) (bases order : List Int) : Json := node "ContractDefinition"
  [("id", num id),
    ("baseContracts", toJson (bases.map fun b =>
      Json.mkObj [("baseName", Json.mkObj [("referencedDeclaration", num b)])])),
    ("linearizedBaseContracts", toJson order)]

/-- F42: an order that does not start with the contract itself is refused as malformed.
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
private def tuple (visibility : String) (virtual : Bool) (name : String) (before : List Json)
    (t v text : String) : Option (Nat × List String × List String) :=
  (storageTuplePlan? [] (node "FunctionDefinition"
    [("visibility", .str visibility), ("virtual", .bool virtual), ("documentation", doc text),
      ("returnParameters", params [ret "uint" "storage" name, ret t "default" ""]),
      ("body", node "Block" [("statements", .arr (before ++ [node "Return" [("expression",
        node "TupleExpression" [("components",
          .arr #[node "Identifier" [], lit v])])]]).toArray)])])).map
    fun p => (p.index, p.types, p.literals)

-- The accepted case: the refusals below change one argument each.
#guard (tuple "internal" false "" [] "uint8" "1" "").isSome
#guard (tuple "internal" false "" [] "int8" "127" "").isSome
-- F44: a public function has a runtime frame.
#guard (tuple "public" false "" [] "uint8" "1" "").isNone
-- F45: a virtual function may be overridden.
#guard (tuple "internal" true "" [] "uint8" "1" "").isNone
-- F46: a second `return`.
#guard (tuple "internal" false "" [node "Return" []] "uint8" "1" "").isNone
-- F47: 128 is no `int8`.
#guard (tuple "internal" false "" [] "int8" "128" "").isNone
-- F48: a named result.
#guard (tuple "internal" false "r" [] "uint8" "1" "").isNone
-- F49: a documented function may carry clauses.
#guard (tuple "internal" false "" [] "uint8" "1" "note").isNone

private def var (id : Int) (fields : List (String × Json)) : Json :=
  node "VariableDeclaration" (("id", num id) :: fields)
private def rendered (kept : List (String × String × Json))
    (immutables : List (Int × (String × Json))) : Option (List (String × Option String)) :=
  (renderInitializers kept default [] immutables (fun _ => []) (fun _ => []) true).toOption.map
    (·.map (·.2))

-- F50: declarations keep their order.
#guard rendered [("a", "uint", var 1 []), ("b", "uint", var 2 [])] [] ==
  some [("uint «a»;", none), ("uint «b»;", none)]
-- F51: a transient variable has no initializer.
#guard (rendered [("a", "uint",
  var 1 [("storageLocation", .str "transient"), ("value", lit "1")])] []).isNone
-- F52: an immutable that is not yet fixed reads as the default, not as its value 1.
#guard rendered [("a", "uint", var 1 [("value", node "Identifier" [("name", .str "k"),
    ("referencedDeclaration", num 5), ("typeDescriptions", typed "uint256")])])]
  [(5, "uint", lit "1")] == some [("uint «a»;", some "«a» = uint(0)")]

/-! ## Signatures and source functions -/

/-- F55: a payable address has the ABI name `address`. -/
theorem sourceAbiType_payable (n : Nat) :
    sourceAbiType [] (n + 1) (elem "address payable") = some "address" := rfl

/-- F57: struct 3 is the parenthesized tuple of its members. -/
theorem sourceAbiType_struct : sourceAbiType decls 3 (user 3) = some "(bool,uint256)" := by
  decide +kernel

/-- F58: an internal function type has no ABI name. -/
theorem sourceAbiType_internal_function :
    sourceAbiType [] 3 (node "FunctionTypeName" [("visibility", .str "internal")]) = none := by
  decide +kernel

-- F59: a fixed array keeps its length.
#guard sourceAbiType [] 3 (node "ArrayTypeName" [("baseType", elem "uint"),
  ("length", lit "3"), ("typeDescriptions", typed "uint256[3]")]) == some "uint256[3]"

/-- F60: contract 2 has the ABI name `address`. -/
theorem sourceAbiType_contract : sourceAbiType decls 3 (user 2) = some "address" := by
  decide +kernel

-- F61: no space separates the parameters.
#guard sourceAbiSignature [] (node "FunctionDefinition" [("name", .str "f"),
  ("parameters", params [field "" (elem "uint"), field "" (elem "bool")])]) ==
    some "f(uint256,bool)"

private def source (key value : String) : Option SourceFunction :=
  (sourceFunction [] (node "FunctionDefinition" [(key, .str value)]) .selected false).toOption

-- F63, F64: the mutability is read as written.
#guard (source "stateMutability" "view").any (·.mutability matches .viewFn)
#guard (source "stateMutability" "payable").any (·.mutability matches .payable)
-- F65, F66: and so is the visibility.
#guard (source "visibility" "private").any (·.callable matches .local .privateFn)
#guard (source "visibility" "external").any (·.callable matches .abi .externalFn _ _)
-- F67: `receive` is not the fallback.
#guard (source "kind" "receive").any (·.callable matches .receive _)

/-! ## Public getters -/

private def getter (type : Json) : Option GetterPlan :=
  (publicGetterPlan [] decls [] (var 9 [("typeName", type)]) "m").toOption

-- F68: every mapping key is a parameter, also the third.
#guard (getter (map (elem "uint") (map (elem "bool") (map (elem "address") (elem "uint"))))).any
  (·.abiParams == ["uint256", "bool", "address"])
-- F69: an array index is checked against the length.
#guard (getter (array (elem "uint"))).any
  (·.guards == ["require(«solcGetterArg9_0» < m.length)"])
-- F70: an enum key is checked against the number of members.
#guard (getter (map (user 1) (elem "uint"))).any
  (·.guards == ["require(«solcGetterArg9_0» < 2)"])
-- F71: the array of struct 4 is omitted, so the struct has a getter.
#guard (getter (user 4)).isSome
-- F72: a declaration without an identity is refused.
#guard (publicGetterPlan [] [] [] (node "VariableDeclaration" [("typeName", elem "uint")])
  "m").toOption.isNone

/-- F73: the enum key of this mapping makes its signature nominal. -/
theorem getterNominalSignature_key :
    getterNominalSignature decls 3 (map (user 1) (elem "uint")) = true := by decide +kernel

/-- F75: the enum key of struct 4 does not count, as the getter omits that field. -/
theorem getterNominalSignature_omitted :
    getterNominalSignature decls 4 (user 4) = false := by decide +kernel

/-- F76: when the bound runs out the signature counts as nominal, the cautious answer. -/
theorem getterNominalSignature_zero (ds : List Json) (t : Json) :
    getterNominalSignature ds 0 t = true := rfl

private def identity : Option SourceFunction := (publicGetterIdentity
  (Json.mkObj [("name", .str "m"), ("functionSelector", .str "01020304")])
  { inputs := [{ name := "k", type := "uint", sourceName := "k", abiType := "uint256" }]
    first := { name := "r", type := "uint", value := "m[k]" } }).toOption

-- F77: a getter is a `view` function.
#guard identity.any (·.mutability matches .viewFn)
-- F78: its signature lists its parameters.
#guard identity.any (·.signature == some "m(uint256)")
-- F79: it keeps the selector solc wrote, here not the hash of the signature.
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
info: 'Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_struct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendDeclarations.sourceAbiType_struct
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
