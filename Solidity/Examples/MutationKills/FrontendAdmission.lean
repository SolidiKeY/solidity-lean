import Solidity.Frontend.Admission.ExclusionFeatures
import Solidity.Frontend.Admission.RootObservations
import Solidity.Frontend.SolcJson.Admission

/-!
# Mutation kills: the admission layer

Except for the controls, parenthesized receiver regressions and last section, each theorem
or `#guard` states a fact about a
definition of `Frontend/Admission/` or about `Frontend.Admission.scan` that fails under a
one-change mutant of that definition, although the dependent modules selected for the mutation
run still checked under it (protocol of `docs/audits/direction-tools/mutation-run/`).  The
docstrings and comments name the change.

`scan` computes through `Json.compress`, which the kernel cannot unfold, so its facts are
evaluated by `#guard`, not proved.  The last section records out-of-profile features that
`scan` does not report.
-/

namespace Solidity.Examples.MutationKills.FrontendAdmission
open Solidity.Source Solidity.Language Solidity.Frontend.Admission

/-! ## Features of the source syntax -/

/-- The feature of each elementary type; the two address types share one.  Mutant: `bytes` is reported as `string`. -/
theorem elementary_tags (signed : Bool) (bits : Nat) (h) (n : Nat) (hn) (dims) :
    [Elem.address, .addressPayable, .bool, .string, .bytes, .int signed bits h,
      .fixedBytes n hn, .fixed signed dims].map elementaryFeature =
      [.addressTypes, .addressTypes, .boolType, .stringType, .dynamicBytesType, .integerTypes,
        .fixedBytesTypes, .fixedPoint] := rfl

/-- The type of a conversion head `uint(…)` is a field of its site.  Mutant: it is forgotten. -/
theorem conversion_head_field (e : Elem) (h : e ≠ .addressPayable) :
    elementaryFieldsAt (.elemType e h) = [e] := rfl

/-- Each data location has its own feature.  Mutant: `calldata` is reported as `memory`. -/
theorem location_tags : [DataLoc.memory, .storage, .calldata].map dataLocationFeature =
    [.memoryLocation, .storageLocation, .calldataLocation] := rfl

/-- Every compound assignment is one.  Mutant: it is reported as a plain assignment. -/
theorem compound_tag (op : AssignOp) (h : op ≠ .assign) :
    assignmentPayloadFeatures op = [.compoundAssignment] := by
  cases op <;> first | rfl | exact absurd rfl h

/-- An assignment site reports the feature of its operator, which only tells plain from compound
(`compound_tag`).  Mutant: `payloadFeaturesAt` forgets it. -/
theorem assignment_payload_site (op : AssignOp) (a b : Syn .expr) :
    payloadFeaturesAt (.assign op a b) = assignmentPayloadFeatures op := rfl

/-- Written visibilities are kept.  Mutants: `ctorVisibility` swaps its two answers;
`stateVisibility` reads `private` as `internal`. -/
theorem visibility_tags : [CtorVis.internal, .pub].map ctorVisibility = [.internal, .pub] ∧
    [StateVis.pub, .priv, .internal].map stateVisibility = [.pub, .priv, .internal] := ⟨rfl, rfl⟩

/-- `constant` and `immutable` differ.  Mutant: `immutable` is reported as `constant`. -/
theorem constness_tags : [Constness.constant, .immutable].map constnessFeature =
    [.constants, .immutables] := rfl

/-- All three coder pragmas are coder pragmas.  Mutant: `abicoder v2` is forgotten. -/
theorem coder_pragma_tags :
    [["abicoder", "v1"], ["abicoder", "v2"], ["experimental", "ABIEncoderV2"]].map pragmaFeature =
      List.replicate 3 .pragmaAbicoder := rfl

/-- The profile's acceptance test, the decision of `Feature.inProfile`. -/
def profile (f : Feature) : Bool := decide (f.scope = .model ∨ f.scope = .abstract)

/-- An intrinsic exclusion at any site of a unit is among the profile's refusals.
Mutants: `syntaxSubsetFeaturesAt` drops the exclusion features; `sourceSubsetRefusals` keeps
only the first refusal. -/
theorem excluded_site_refused (unit : Syn .unit) (site : SyntaxOccurrence) (e : Excl)
    (sub : Syn.Sub site ⟨.unit, unit⟩) (excluded : site.2.excl = some e) :
    (site, exclusionFeature e) ∈ sourceSubsetRefusals unit profile :=
  (syntaxFieldRefusals_iff unit syntaxSubsetFeaturesAt profile ..).mpr
    ⟨sub, List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (root_exclusion_feature_covered site.2 e excluded)))), by cases e <;> rfl⟩

/-- `function unused() { unchecked { while (true) c.f{value: 1 >>> 2}(); } }`: the removed
operator `>>>` stands in a call option of a call in a loop in an unchecked block. -/
def deepUnit : Syn .unit :=
  .unit (.cons (.topPart (.function (.ident "unused") .nil none none .nil false none .nil
    (.some (.block (.cons (.uncheckedItem (.block (.cons (.stmtItem
      (.whileStmt (.lit (.bool true)) (.simpleStmt (.exprStmt
        (.call (.callOptions (.member (.ident "c") "f")
          (.namedArg "value" (.shift .shr (.lit (.num (.dec 1 0 0))) (.lit (.num (.dec 2 0 0))))) .nil)
          (.positional .nil)))))) .nil))) .nil))))) .nil)

/-- The profile refuses `deepUnit` for `>>>` alone.  Mutant: `syntaxSubsetFeaturesAt` drops
the exclusion features. -/
theorem deep_exclusion_refused :
    (sourceSubsetRefusals deepUnit profile).map Prod.snd = [.unsignedRightShift] := by decide

/-- Nested call options and unchecked blocks are reported.  Mutants: `constructorFeature?`
forgets call options; it reports an unchecked block as a plain one. -/
theorem deep_options_and_unchecked : .callOptions ∈ sourceStructuralSubset deepUnit ∧
    .uncheckedBlock ∈ sourceStructuralSubset deepUnit := by decide

/-! ## Observations of the resolved syntax

The policy theorems say that every collected observation is allowed, which a visitor that
skips a child also satisfies.  These equations say that the child is visited. -/

section Observations
variable {E : Env} {Γ : RCtx}

/-- Mutant: a library call has the status of an internal one. -/
theorem library_status (d : Decl) :
    (ObservationSite.libraryCall d).status = some (.admitted Feature.externalLibraryCalls.id) := rfl

/-- Each encoder has its own status.  Mutant: `encodePacked` has that of `encode`. -/
theorem abi_status : [AbiKind.encode, .encodePacked, .encodeWithSelector, .encodeWithSignature].map
    (fun k => (ObservationSite.abiEncode k).status) =
      [Feature.abiEncode, .abiEncodePacked, .abiEncodeWithSelector, .abiEncodeWithSignature].map
        (fun f => some (.admitted f.id)) := rfl

/-- Mutant: the second branch of `c ? a : b` is skipped. -/
theorem cond_observations {τ : STy} (c : RExpr E Γ .bool) (a b : RExpr E Γ τ) :
    observations (.cond c a b) = observations c ++ observations a ++ observations b := rfl

/-- Mutant: the `value` option of an external call is skipped. -/
theorem extCall_observations {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn))
    (d : Decl) (h : d.fnSig E = some (ps, rs)) (value : RExpr E Γ (.int IntTy.u256))
    (args : RConvArgs E Γ ps) :
    observations (.extCall target d h value args) =
      .externalCall d :: (observations target ++ observations value ++ convObservations args) := rfl

/-- Mutant: the location of `l++` is skipped. -/
theorem incDec_observations {τ : STy} (inc pre : Bool) (l : RLVal E Γ τ) :
    observations (.incDec inc pre l) = lvalObservations l := rfl

/-- Mutant: `argsObservations` stops after the first argument. -/
theorem args_observations {τ : STy} {τs : List STy} (e : RExpr E Γ τ) (es : RArgs E Γ τs) :
    argsObservations (.cons e es) = observations e ++ argsObservations es := rfl

/-- Mutant: `convObservations` stops after the first argument. -/
theorem conv_observations {σ τ : STy} {τs : List STy} (e : RExpr E Γ σ)
    (h : σ.implicit E.isBase E.mapFree τ = true) (es : RConvArgs E Γ τs) :
    convObservations (.cons e h es) = observations e ++ convObservations es := rfl

/-- Mutant: the key of a written mapping entry is skipped. -/
theorem mapping_lvalue_observations {τk τv : STy} (a : RExpr E Γ (.mapping τk τv))
    (k : RExpr E Γ τk) :
    lvalObservations (.indexMapping a k) = observations a ++ observations k := rfl

/-- Mutant: a written loop condition is skipped. -/
theorem optBool_observations (c : RExpr E Γ .bool) :
    optBoolObservations (.some c) = observations c := rfl

variable {R : List STy} {M : Bool}

/-- Mutant: the catch block of a `try` is skipped. -/
theorem tryCall_observations {k : SCtx} {Γ₁ Γ₂ : RCtx} {dn : DeclName} {ps rs : List STy}
    (target : RExpr E Γ (.contract dn)) (d : Decl) (h : d.fnSig E = some (ps, rs))
    (args : RConvArgs E Γ ps) (ok : RItems E R M k (rs.reverseAux Γ) Γ₁) (cbind : Bool)
    (cat : RItems E R M k (catchCtx cbind Γ) Γ₂) :
    stmtObservations (.tryCall target d h args ok cbind cat) =
      .externalCall d :: (observations target ++ convObservations args ++ itemsObservations ok ++
        itemsObservations cat) := rfl

/-- Mutant: the body of a `while` is skipped. -/
theorem while_observations {l u : Bool} {Γ₁ : RCtx} (c : RExpr E Γ .bool)
    (s : RStmt E R M ⟨true, u⟩ Γ Γ₁) :
    stmtObservations (.whileLoop (l := l) c s) = observations c ++ stmtObservations s := rfl

/-- Mutant: an unchecked block is skipped. -/
theorem unchecked_observations {l : Bool} {Γ₁ Γ₂ : RCtx} (b : RItems E R M ⟨l, true⟩ Γ Γ₁)
    (rest : RItems E R M ⟨l, false⟩ Γ Γ₂) :
    itemsObservations (.unchecked b rest) = itemsObservations b ++ itemsObservations rest := rfl

end Observations

/-! ## The scan of the solc AST -/

section Scan
open Lean (Json)
open Solidity.Frontend.Source

/-- An AST node with its kind, its solc type and further fields. -/
private def node (kind : String) (type : String := "")
    (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("nodeType", .str kind),
    ("typeDescriptions", Json.mkObj [("typeString", .str type)])] ++ fields)

/-- A resolved builtin: solc gives builtins negative declaration identities. -/
private def builtinNode (name type : String) : Json :=
  node "Identifier" type [("name", .str name), ("referencedDeclaration", .num (-1))]

private def member (base : Json) (name type : String) : Json :=
  node "MemberAccess" type [("memberName", .str name), ("expression", base)]

private def blockNumber : Json := member (builtinNode "block" "block") "number" "uint256"

private def provenance : Provenance := {
  compiler := .catalog0838, solkeyCommit := "", source := "", sourceSha256 := ""
  compilation := .historical, requestedCoder := .v2, gates := [] }

/-- The first refusal's name.  The AST lists the roots, so that it bounds their depth, and
the declarations that are no roots. -/
private def refusal (request : AdmissionRequest) (declared : List Json := []) :
    Option Lean.Name :=
  (scan (.arr (request.evaluatedRoots ++ request.declarationRoots ++ declared).toArray)
    provenance request).diagnostic?.map (·.name)

private def evaluated (roots : List Json) : AdmissionRequest :=
  { entry := .null, evaluatedRoots := roots }

private def block (kind : String) (statement : Json) : Json :=
  node kind "" [("statements", .arr #[statement])]

/-- `{ unchecked { e; } }` -/
private def deep (e : Json) : Json :=
  block "Block" (block "UncheckedBlock" (node "ExpressionStatement" "" [("expression", e)]))

/-- The declaration of a `uint256` with value `block.number` and identity 7. -/
private def constant : Json :=
  node "VariableDeclaration" "uint256"
    [("id", .num 7), ("storageLocation", .str "default"), ("value", blockNumber)]

private def readerDiagnostic : Diagnostic where
  kind := .invalidAst
  name := `reader
  reason := ""

-- Control: nothing is refused in an empty request.
#guard refusal (evaluated []) == none
-- Mutant: the declaration roots are not scanned.
#guard refusal { evaluated [] with declarationRoots := [deep blockNumber] } ==
  some `solidity.blockField.number
-- Mutant: an unresolved dispatch is ignored.
#guard refusal { evaluated [] with unresolvedDispatch := [blockNumber] } ==
  some `solidity.functionDispatch
-- Mutant: a repeated declaration identity is ignored.
#guard refusal (evaluated [constant, constant]) == some `solidity.duplicateDeclaration
-- Mutant: the reader's own diagnostics are ignored.
#guard refusal { evaluated [] with diagnostics := [readerDiagnostic] } == some `reader
-- As a declaration root, this constant has its value scanned when the request lists it and not
-- otherwise. Evaluated roots are scanned whole, listed or not.
-- Mutant: the listed identities are dropped.
#guard refusal { evaluated [] with declarationRoots := [constant] } == none
#guard refusal { evaluated [] with declarationRoots := [constant], constantIds := [7] } ==
  some `solidity.blockField.number
-- The value of a listed constant that a root only refers to is scanned too.
-- Mutant: the features of the referenced declarations are dropped.
#guard refusal { evaluated [node "Identifier" "uint256" [("name", .str "c"),
  ("referencedDeclaration", .num 7)]] with constantIds := [7] } [constant] ==
  some `solidity.blockField.number
-- Only the header of a declared modifier is scanned.  Mutant: `header` keeps its body.
#guard refusal { evaluated [] with
  declarationRoots := [node "ModifierDefinition" "" [("body", deep blockNumber)]] } == none
-- Mutant: `magicMember` forgets `delegatecall`.
#guard refusal (evaluated
  [deep (member (builtinNode "a" "address") "delegatecall" "function (bytes memory)")]) ==
  some `solidity.delegatecall
-- Mutant: `builtinFeatures` forgets `selfdestruct`.
#guard refusal (evaluated [deep (builtinNode "selfdestruct" "function (address payable)")]) ==
  some `solidity.selfdestruct

/-! ### Parenthesized magic-member receivers -/

/-- `(base)`, a one-component tuple. -/
private def grouped (base : Json) (type : String) : Json :=
  node "TupleExpression" type [("components", .arr #[base]), ("isInlineArray", .bool false)]

private def groupedMember (base name type : String) : Json :=
  member (grouped (builtinNode base base) base) name type

#guard refusal (evaluated [deep blockNumber]) == some `solidity.blockField.number
-- The scan reports the same exclusions through redundant parentheses.
#guard refusal (evaluated [deep (groupedMember "block" "number" "uint256")]) ==
  some `solidity.blockField.number
#guard refusal (evaluated [deep (groupedMember "msg" "data" "bytes calldata")]) ==
  some `solidity.rawCalldata
#guard refusal (evaluated [deep (groupedMember "tx" "origin" "address")]) ==
  some `solidity.txOrigin
-- Nested grouping must reach the same builtin identifier.
#guard refusal (evaluated [deep (member (grouped (grouped (builtinNode "block" "block")
  "block") "block") "number" "uint256")]) == some `solidity.blockField.number

-- Admission still records supported features through grouping.
#guard
  let roots := [groupedMember "block" "timestamp" "uint256",
    groupedMember "msg" "sender" "address", groupedMember "msg" "value" "uint256"]
  let result := scan (.arr roots.toArray) provenance (evaluated roots)
  result.diagnostic?.isNone && [.blockTimestamp, .msgSender, .msgValue].all result.features.contains
-- An inline array with one element is still an array.
#guard refusal (evaluated [member (node "TupleExpression" "block[1] memory"
  [("components", .arr #[builtinNode "block" "block"]), ("isInlineArray", .bool true)])
  "number" "uint256"]) == none
-- A declared value named block retains its own declaration identity.
#guard
  let type := "struct C.S storage ref"
  let receiver := node "Identifier" type [("name", .str "block"), ("referencedDeclaration", .num 8)]
  let declaration := node "VariableDeclaration" type
    [("id", .num 8), ("name", .str "block"), ("storageLocation", .str "storage")]
  refusal (evaluated [member (grouped receiver type) "number" "uint256"]) [declaration] == none

private def groupedDecode : Json :=
  groupedMember "abi" "decode" "function () pure"

-- Grouping preserves the legacy ABI-v1 diagnostic and the ABI-v2 feature.
#guard
  let v1 := { provenance with compilation := .analysed .legacy "", requestedCoder := .v1 }
  let result := scan (.arr #[groupedDecode]) v1 (evaluated [groupedDecode])
  result.diagnostic?.any fun d =>
    d.name == `solidity.abiCoderV1 && d.kind == .missingImplementation && d.feature == some .abiDecode
#guard
  let result := scan (.arr #[groupedDecode]) provenance (evaluated [groupedDecode])
  result.diagnostic?.isNone && result.features.contains .abiDecode

/-! ### Out-of-profile denomination

The denomination `years` has no tag in `scan`. Solc 0.8.38 rejects it, so this
guard uses a hand-built AST. -/

#guard refusal (evaluated [deep (node "Literal" "int_const 1"
  [("kind", "number"), ("value", "1"), ("subdenomination", "years")])]) == none

end Scan
end Solidity.Examples.MutationKills.FrontendAdmission

/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.elementary_tags' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.elementary_tags
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.conversion_head_field' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.conversion_head_field
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.location_tags' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.location_tags
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.compound_tag' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.compound_tag
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.assignment_payload_site' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.assignment_payload_site
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.visibility_tags' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.visibility_tags
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.constness_tags' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.constness_tags
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.coder_pragma_tags' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.coder_pragma_tags
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.excluded_site_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.excluded_site_refused
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.deep_exclusion_refused' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.deep_exclusion_refused
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.deep_options_and_unchecked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.deep_options_and_unchecked
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.library_status' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.library_status
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.abi_status' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.abi_status
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.cond_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.cond_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.extCall_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.extCall_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.incDec_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.incDec_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.args_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.args_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.conv_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.conv_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.mapping_lvalue_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.mapping_lvalue_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.optBool_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.optBool_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.tryCall_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.tryCall_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.while_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.while_observations
/-- info: 'Solidity.Examples.MutationKills.FrontendAdmission.unchecked_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FrontendAdmission.unchecked_observations
