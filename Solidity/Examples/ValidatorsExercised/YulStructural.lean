import Solidity.Correctness.Frontend.ValidatorsExercised.YulStructural

/-!
# Controls for the structural `YulChecks` clauses

Accepted and refused inputs of the checkers whose clauses
`Solidity.Frontend.ValidatorsExercised.YulStructural` proves, and uses of those
theorems. Structural acceptance does not authenticate source attachment.
-/
namespace Solidity.Examples.ValidatorsExercised.YulStructural
open Lean Solidity.Frontend Solidity.Frontend.YulJson
open Solidity.Frontend.ValidatorsExercised

private def declaration (id : Nat) : Declaration [.value .boolean] := ⟨id, "v", .value .boolean, .here⟩
private def table : DeclarationTable [.value .boolean] := ⟨[declaration 1], by decide⟩
private def original : Names.Original := [("v", some 1)]
private def noTable : DeclarationTable [] := ⟨[], by decide⟩
private def input : MetadataWords.Input noTable [] := ⟨⟨by intro name present; cases present⟩⟩
private def emptyBlock : Json := Json.mkObj [("nodeType", .str "YulBlock"), ("statements", .arr #[])]
private def assembly (flags : Array Json) : Json := Json.mkObj [
  ("nodeType", .str "InlineAssembly"), ("evmVersion", .str "osaka"), ("externalReferences", .arr #[]),
  ("flags", .arr flags), ("src", .str "0:0:0"), ("AST", emptyBlock)]
private def safe : Json := assembly #[.str "memory-safe"]
private def number : Json := Json.mkObj [
  ("nodeType", .str "YulLiteral"), ("type", .str ""), ("kind", .str "number"), ("value", .str "1")]
private def identifier (name : String) : Json :=
  Json.mkObj [("nodeType", .str "YulIdentifier"), ("name", .str name), ("src", .str "0:1:0")]
private def env : Solidity.Yul.ExprEnv [] [] 0 := ⟨[], [], []⟩

/-! Clause 1: distinct ids are kept; a repeated id is refused. -/
#guard (checkDeclarationTable [declaration 1, declaration 2]).isSome
#guard (checkDeclarationTable [declaration 1, declaration 1]).isNone
#guard (checkDeclarationTable ([] : List (Declaration []))).isSome

example (table) (h : checkDeclarationTable [declaration 1, declaration 2] = some table) :
    table.entries.length = 2 := by
  rw [(YulStructural.declarationTable _ _ _ h).1]; rfl

/-! Clauses 9, 10, 12 and 15 (importers): a memory-safe empty block is accepted;
an unsafe one, a `null` `AST`, a malformed `src` and an exhausted decoder bound are refused. -/
#guard (ScopedJson.check input [] [] 8 safe).isOk
#guard (ScopedJson.check input [] [] 8 (assembly #[])).toOption.isNone
#guard (ScopedJson.check input [] [] 8 (safe.setObjVal! "AST" .null)).toOption.isNone
#guard (ScopedJson.check input [] [] 0 safe).toOption.isNone
#guard (ForwardJson.check input [] [] 8 safe).isOk
#guard (ForwardJson.check input [] [] 8 (safe.setObjVal! "src" (.str "0:0"))).toOption.isNone
#guard (Words.check [] 8 safe).isOk
#guard (Words.check [] 8 (assembly #[])).toOption.isNone
#guard (Words.check [] 0 safe).toOption.isNone
#guard (BuiltinGuard.checkJson input [] [] 8 safe).isOk
#guard (BuiltinGuard.checkJson input [] [] 8 (assembly #[])).toOption.isNone

/-- The retained AST of an accepted import is the node's own `AST` field. -/
example (r) (h : ScopedJson.check input [] [] 8 safe = .ok r) : field safe "AST" = .ok r.ast :=
  (YulStructural.scopedJson _ _ _ _ _ _ _ _ r h).2.1

/-- An accepted forward import covers every provided reference. -/
example (r) (h : ForwardJson.check input [] [] 8 safe = .ok r) :
    Nonempty (ReferenceCover.All noTable [] r.imported.ast r.imported.imported.references.entries) :=
  YulStructural.forwardJson _ _ _ _ _ _ _ _ r h

/-- A guarded JSON import has no bare builtin use in its tree. -/
example (r : BuiltinGuard.JsonChecked input [] [] 8 safe) :
    Nonempty (Solidity.Yul.BuiltinUse.Checked r.original.imported.shaped.tree) :=
  YulStructural.builtinJsonChecked _ _ _ _ _ _ _ _ r

/-- A word import never carries external references. -/
example (r : Words.Checked [] 8 safe) : r.imported.references.entries = [] :=
  (YulStructural.wordsChecked _ _ _ r).1

/-! Clause 11: a literal is accepted; an unbound identifier and a zero bound are refused. -/
#guard (checkExpression env 8 number).isOk
#guard (checkExpression env 8 (identifier "missing")).toOption.isNone
#guard (checkExpression env 0 number).toOption.isNone

example (r : CheckedExpression env 8 number) : expression 8 number = .ok r.tree :=
  (YulStructural.checkedExpression _ _ _ _ _ _ r).1

/-! Clauses 13 and 14: one `memory-safe` flag, or the documentation tag, is accepted;
neither, a repeated flag and a grammar error are refused. -/
#guard match ScopedParse.check .closed .A [] [] none (bytes "assembly (\"memory-safe\", \"memory-safe\") {}") with
  | .error .duplicateMemorySafeFlag => true
  | _ => false
#guard (ScopedParse.check .closed .A [] [] none (bytes "assembly (\"memory-safe\") {}")).isOk
#guard (ScopedParse.check .closed .A [] [] none (bytes "assembly {}")).toOption.isNone
#guard (ScopedParse.check .closed .A [] [] (some "@solidity memory-safe-assembly") (bytes "assembly {}")).isOk
#guard (ScopedParse.check .closed .A [] [] none (bytes "assembly (\"memory-safe\") {")).toOption.isNone
#guard (BuiltinGuard.parse .closed .A [] [] none (bytes "assembly (\"memory-safe\") {}")).isOk
#guard (BuiltinGuard.parse .closed .A [] [] none (bytes "assembly {}")).toOption.isNone

example (doc src) (r : ScopedParse.Checked .closed .A [] [] doc src) :
    (r.parsed.flags.filter (· == "memory-safe")).length ≤ 1 :=
  (YulStructural.scopedParse _ _ _ _ _ _ _ r).1

example (doc src) (r : BuiltinGuard.Parsed .closed .A [] [] doc src) :
    Nonempty (Solidity.Yul.BuiltinUse.Checked r.original.parsed.body) :=
  YulStructural.builtinParsed _ _ _ _ _ _ _ r

/-! Clause 16: an unqualified attached reference is usable at the root scope
unless a local of the same name shadows it. -/
private def refNode : Json := Json.mkObj [
  ("declaration", toJson (1 : Nat)), ("src", .str "0:1:0"),
  ("isSlot", .bool false), ("isOffset", .bool false), ("valueSize", toJson (1 : Nat))]
private def useAt (locals : List (String × Fin 1)) : Option Bool := do
  let ref ← (reference table refNode).toOption
  let attached ← (ReferenceAttachment.check table original false (identifier "v") ref).toOption
  pure (ReferenceAttachment.checkUse attached .root locals).isSome
#guard useAt [] == some true
#guard useAt [("v", 0)] == some false

/-- An accepted use of an unqualified name is never shadowed by a local. -/
example {root current table original write node reference attached scope n locals}
    (r : @ReferenceAttachment.Use root current table original write node reference attached scope n locals)
    (h : attached.suffix = []) : Solidity.Yul.NoBinding locals attached.visible :=
  ((YulStructural.attachedUse _ _ _ _ _ _ _ _ _ _ _ r).2).resolve_left (fun g => g h)

end Solidity.Examples.ValidatorsExercised.YulStructural
