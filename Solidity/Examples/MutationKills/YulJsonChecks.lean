import Solidity.Frontend.SolcJson.YulBuiltinUse

/-!
# Mutation kills: the Yul JSON checks

Each check states a property of a definition in `Frontend/SolcJson/Yul*.lean` that fails
under a one-change mutant of that definition, although the modules naming the definition
still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`). For `expressionAux`, `expression` and
`MetadataWords.check` an existing proof did fail, but no statement names the refusal
checked here. Most checks put a small JSON value that must be refused beside an accepted
neighbour. They are kernel-checked theorems where the kernel evaluates the definition, and
`#guard`s elsewhere, chiefly where it iterates over a `String`.
-/

namespace Solidity.Examples.MutationKills.YulJsonChecks
open Lean (Json)
open Solidity.Frontend Solidity.Frontend.YulJson
open Solidity.Yul

private def node (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("nodeType", .str kind) :: fields)
/-- A literal with its value under `key`: `value`, or `hexValue` for a string literal. -/
private def lit (kind key value : String) (type : String := "") : Json :=
  node "YulLiteral" [("type", .str type), ("kind", .str kind), (key, .str value)]
private def ident (name : String) (src : String := "0:0:0") : Json :=
  node "YulIdentifier" [("name", .str name), ("src", .str src)]
private def typed (name : String) (type : String := "") : Json :=
  node "YulTypedName" [("name", .str name), ("type", .str type)]
private def block (statements : Array Json) : Json :=
  node "YulBlock" [("statements", .arr statements)]
private def caseOf (value : Json) : Json :=
  node "YulCase" [("value", value), ("body", block #[])]
/-- The numeral `n` as a literal. -/
private def num (n : String) : Json := lit "number" "value" n
private def switch (cases : Array Json) : Json :=
  node "YulSwitch" [("expression", num "0"), ("cases", .arr cases)]
private def callee (name : String) (fields : List (String × Json)) : Json :=
  node "YulFunctionCall" (("functionName", ident name) :: fields)

/-! ## Field reading -/

/-- A string field must be present and hold a string. -/
theorem string_refuses :
    (string (Json.mkObj []) "a").isOk = false ∧ (string (Json.mkObj [("a", 1)]) "a").isOk = false ∧
    (string (Json.mkObj [("a", "")]) "a").isOk = true := by decide +kernel

/-- A number field must hold a number, not its spelling. -/
theorem natural_refuses :
    (natural (Json.mkObj []) "a").isOk = false ∧ (natural (Json.mkObj [("a", "0")]) "a").isOk = false ∧
    (natural (Json.mkObj [("a", 0)]) "a").isOk = true := by decide +kernel

/-- A boolean field must be present and hold a boolean. -/
theorem boolean_refuses :
    (boolean (Json.mkObj []) "a").isOk = false ∧ (boolean (Json.mkObj [("a", 0)]) "a").isOk = false ∧
    (boolean (Json.mkObj [("a", false)]) "a").isOk = true := by decide +kernel

/-- Only the empty type annotation is accepted. -/
theorem emptyAnnotation_refuses :
    (emptyAnnotation (Json.mkObj [("type", "uint256")])).isOk = false ∧
    (emptyAnnotation (Json.mkObj [("type", "")])).isOk = true := by decide +kernel

/-! ## Literals -/

/-- A string literal of 33 bytes has no word; one of 32 bytes has. -/
theorem finishLiteral_range :
    (finishLiteral (.hexStr (List.replicate 33 0))).isOk = false ∧
    (finishLiteral (.hexStr (List.replicate 32 0))).isOk = true := by decide +kernel

/-- `hexValue` holds hex digits only, without the separators of a hex string literal. -/
theorem literal_hexValue :
    (literal (lit "string" "hexValue" "ab_cd")).isOk = false ∧
    (literal (lit "string" "hexValue" "abcd")).isOk = true := by decide +kernel

/-- A boolean literal is spelled `true` or `false`. -/
theorem literal_bool :
    (literal (lit "bool" "value" "fals")).isOk = false ∧
    (literal (lit "bool" "value" "false")).isOk = true := by decide +kernel

/-- A literal carries no type annotation. -/
theorem literal_annotation :
    (literal (lit "number" "value" "1" "uint256")).isOk = false ∧
    (literal (num "1")).isOk = true := by decide +kernel

-- A call without an `arguments` field is not a call without arguments.
#guard !(expressionAux 1 (callee "f" [])).isOk &&
  (expressionAux 1 (callee "f" [("arguments", .arr #[])])).isOk

/-- `expression` decodes with exactly the supplied depth bound, and bound 0 decodes nothing. -/
theorem expression_bound (bound : Nat) (j : Json) :
    expression bound j = expressionAux bound j ∧ (expression 0 j).isOk = false := ⟨rfl, rfl⟩

/-! ## Names -/

-- Keywords and empty components are not names; a suffix is.
#guard !(identifierPath (ident "let")).isOk && !(identifierPath (ident "x..y")).isOk &&
  (identifierPath (ident "x.slot")).isOk

-- A callee has no suffix.
#guard !(functionName (ident "f.slot")).isOk && (functionName (ident "f")).isOk

private def noNames : ExprEnv [] [] 0 := { locals := [], functions := [], externals := [] }

-- An unknown name is a static refusal, after decoding succeeded.
#guard match checkExpression noNames 1 (ident "x") with
  | .error .staticExpression => true | _ => false
#guard (checkExpression noNames 1 (num "1")).isOk

/-- A declared name carries no type annotation. -/
theorem typedName_annotation :
    (typedName (typed "x" "uint256")).isOk = false ∧ (typedName (typed "x")).isOk = true := by
  decide +kernel

/-- One malformed declaration refuses the whole list. -/
theorem names_refuses :
    (names (Json.mkObj [("v", .arr #[typed "x", typed "let"])]) "v").isOk = false ∧
    (names (Json.mkObj [("v", .arr #[typed "x", typed "y"])]) "v").toOption = some ["x", "y"] := by
  decide +kernel

/-- An absent parameter list is empty; a malformed present one is refused. -/
theorem optionalNames_refuses :
    (optionalNames (Json.mkObj [("v", .null)]) "v").isOk = false ∧
    (optionalNames (Json.mkObj []) "v").toOption = some [] := by decide +kernel

/-! ## Statements -/

/-- Case labels are distinct as words: `true` and `1` clash. -/
theorem switch_duplicate :
    let yes := caseOf (lit "bool" "value" "true")
    (statementAux 3 (switch #[yes, caseOf (num "1")])).isOk = false ∧
    (statementAux 3 (switch #[yes, caseOf (num "2")])).isOk = true := by
  decide +kernel

/-- The default case is the last one. -/
theorem switch_default_last :
    (statementAux 3 (switch #[caseOf "default", caseOf (num "1")])).isOk = false ∧
    (statementAux 3 (switch #[caseOf (num "1"), caseOf "default"])).isOk = true := by
  decide +kernel

/-- Another node with a `statements` field is not a block. -/
theorem blockAux_kind :
    (blockAux 1 (node "YulCase" [("statements", .arr #[])])).isOk = false ∧
    (blockAux 1 (block #[])).isOk = true := by decide +kernel

/-- An unknown statement kind is refused. -/
theorem statementAux_kind :
    (statementAux 1 (node "YulComment" [])).isOk = false ∧
    (statementAux 1 (node "YulLeave" [])).isOk = true := by decide +kernel

private def functionOf (name : String) : Json :=
  node "YulFunctionDefinition" [("name", .str name), ("body", block #[])]

/-- A keyword cannot name a function. -/
theorem functionDefinition_name :
    (statementAux 2 (functionOf "let")).isOk = false ∧
    (statementAux 2 (functionOf "f")).isOk = true := by
  decide +kernel

private def expressionBlock (e : Json) : Json :=
  block #[node "YulExpressionStatement" [("expression", e)]]

-- A literal is no expression statement; the refusal names the shape, not the depth.
#guard match checkBlockShape 3 (expressionBlock (num "1")) with
  | .error .shape => true | _ => false
#guard (checkBlockShape 4 (expressionBlock (callee "f" [("arguments", .arr #[])]))).isOk

/-! ## Source spans, metadata and references -/

-- Every decimal digit is one.
#guard decimal "1234567890" == some 1234567890

-- A span has three components, and its file index is a number or `-1`.
#guard !(sourceSpan "4:2:x").isOk && !(sourceSpan "4:2:0:0").isOk && (sourceSpan "4:2:-1").isOk
#guard (sourceSpan "4:2:0").toOption == some ⟨4, 2, 0⟩

private def context : List ExternalType := [.storage true false, .memory]
private def table : DeclarationTable context :=
  ⟨[⟨7, "s", _, .here⟩, ⟨9, "m", _, .there .here⟩], by decide⟩
private def original : Names.Original := [("s", some 7), ("m", some 9)]

private def external (id : Nat) (src : String) (slot offset : Bool) (size : Nat)
    (suffix : List (String × Json)) : Json :=
  Json.mkObj ([("declaration", .num id), ("src", .str src), ("isSlot", .bool slot),
    ("isOffset", .bool offset), ("valueSize", .num size)] ++ suffix)
private def memoryRef (src : String) : Json := external 9 src false false 1 []
private def slotRef (src : String) : Json := external 7 src true false 1 [("suffix", "slot")]

#guard (reference table (memoryRef "4:2:0")).isOk && (reference table (slotRef "4:6:0")).isOk
-- `isSlot` and `isOffset` agree with the suffix, the value is one word, and the suffix is a string.
#guard !(reference table (external 9 "4:2:0" true false 1 [])).isOk
#guard !(reference table (external 9 "4:2:0" false true 1 [])).isOk
#guard !(reference table (external 9 "4:2:0" false false 2 [])).isOk
#guard !(reference table (external 9 "4:2:0" false false 1 [("suffix", .null)])).isOk

private def assembly (kind evm : String) (references : Array Json)
    (rest : List (String × Json)) : Json :=
  node kind ([("evmVersion", .str evm), ("externalReferences", .arr references)] ++ rest)
private def accepts (j : Json) : Bool := (metadata table j).isOk

#guard accepts (assembly "InlineAssembly" "osaka" #[memoryRef "4:2:0", memoryRef "9:2:0"]
  [("flags", .arr #["memory-safe"])])
-- Two references at one span, another node kind and another EVM version are refused.
#guard !accepts (assembly "InlineAssembly" "osaka" #[memoryRef "4:2:0", memoryRef "4:2:0"] [])
#guard !accepts (assembly "Assembly" "osaka" #[] [])
#guard !accepts (assembly "InlineAssembly" "cancun" #[] [])
-- The flags are an array with at most one `memory-safe`.
#guard !accepts (assembly "InlineAssembly" "osaka" #[] [("flags", "memory-safe")])
#guard !accepts (assembly "InlineAssembly" "osaka" #[]
  [("flags", .arr #["memory-safe", "memory-safe"])])

/-! ## Occurrences -/

/-- A declared name is not a reference position. -/
theorem isIdentifier_kind :
    Occurrences.isIdentifier (typed "x") = false ∧ Occurrences.isIdentifier (ident "x") = true := by
  decide +kernel

/-- The arguments of a call hold references, its callee does not. -/
theorem includeField_call :
    Occurrences.includeField (callee "f" []) "functionName" = false ∧
    Occurrences.includeField (callee "f" []) "arguments" = true := by decide +kernel

/-- All four parts of a loop hold references. -/
theorem includeField_loop :
    ∀ key ∈ ["pre", "condition", "post", "body"],
      Occurrences.includeField (node "YulForLoop" []) key = true := by decide +kernel

private def attach (name src : String) (write : Bool) : Option ReferenceAttachment.Error :=
  match reference table (slotRef "4:6:0") with
  | .error _ => none
  | .ok r => match ReferenceAttachment.check table original write (ident name src) r with
    | .error e => some e
    | .ok _ => none

-- A wrong span and a wrong suffix are told apart.
#guard match attach "s.slot" "5:6:0" false with | some .span => true | _ => false
#guard match attach "s.offset" "4:6:0" false with | some .suffix => true | _ => false
#guard (attach "s.slot" "4:6:0" true).isNone

private def cover (references : Array Json) : Option ReferenceCover.AllError :=
  match (references.toList.mapM (reference table)).toOption,
      (Occurrences.collect 5 (block #[node "YulAssignment"
        [("variableNames", .arr #[ident "s.slot" "4:6:0"]), ("value", ident "m" "14:1:0")]])).toOption with
  | some references, some collected =>
    match ReferenceCover.checkAll (original := original) collected references with
    | .error e => some e
    | .ok _ => none
  | _, _ => some (.at 99 .missing)

-- The assigned and the read position are both found.
#guard (cover #[slotRef "4:6:0", memoryRef "14:1:0"]).isNone
-- A reference without a position is missing, not ambiguous, and is reported at its own index.
#guard match cover #[slotRef "4:6:0", memoryRef "15:1:0"] with
  | some (.at 1 .missing) => true | _ => false

/-! ## Memory-safety annotations -/

/-- A tab is a blank, a carriage return separates words, and a newline ends a tag name. -/
theorem blanks : spaceTab 9 = true ∧ docWhitespace 13 = true ∧ tagSeparator 10 = true ∧
    tagSeparator 13 = false := by decide

private def safe (doc : String) : Bool := (checkMetadataSafety [] (some doc)).isOk

#guard safe "@solidity memory-safe-assembly" && safe "@param x y\n@solidity memory-safe-assembly"
-- A `@param` without a description ends the parse, so a later annotation grants nothing.
#guard !safe "@param x\n@solidity memory-safe-assembly"

private def parsed (src : String) : Option ScopedParse.Error :=
  match ScopedParse.check .closed .A [] [] none (bytes src) with
  | .error e => some e
  | .ok _ => none

-- A repeated flag is reported as such.
#guard (parsed "assembly (\"memory-safe\") { }").isNone
#guard match parsed "assembly (\"memory-safe\", \"memory-safe\") { }" with
  | some .duplicateMemorySafeFlag => true | _ => false
-- An unannotated block is refused as unsafe, not for its grammar.
#guard match MetadataWords.input? table original with
  | some input => match MetadataWords.check input [] [] none (bytes "assembly { }") with
    | .error (.safety _) => true
    | _ => false
  | none => false

-- Text that is no JSON is refused as JSON.
#guard match MetadataWords.input? table original with
  | some input => match ScopedJson.checkText input [] [] "{" with
    | .error (.json (.json _)) => true
    | _ => false
  | none => false

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.string_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms string_refuses
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.natural_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms natural_refuses
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.boolean_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boolean_refuses
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.emptyAnnotation_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emptyAnnotation_refuses
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.finishLiteral_range' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms finishLiteral_range
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.literal_hexValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms literal_hexValue
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.literal_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms literal_bool
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.literal_annotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms literal_annotation
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.expression_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms expression_bound
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.typedName_annotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms typedName_annotation
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.names_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms names_refuses
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.optionalNames_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms optionalNames_refuses
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.switch_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms switch_duplicate
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.switch_default_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms switch_default_last
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.blockAux_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms blockAux_kind
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.statementAux_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statementAux_kind
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.functionDefinition_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functionDefinition_name
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.isIdentifier_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isIdentifier_kind
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.includeField_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms includeField_call
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.includeField_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms includeField_loop
/-- info: 'Solidity.Examples.MutationKills.YulJsonChecks.blanks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms blanks

end Solidity.Examples.MutationKills.YulJsonChecks
