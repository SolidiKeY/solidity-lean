import Solidity.Interfaces.FrontendValidation

/-!
# The structural clauses of the `YulChecks` conjunct

Clauses 1 and 9–16 of `Interfaces.FrontendValidation.YulChecks`, each stated
verbatim and proved from the typed result its checker already returns: the
declaration table, the scoped and forward JSON importers, checked expressions,
the word importer, the scoped parser, the builtin guard and attached
references. (The plan counts the two builtin-guard clauses as one, "1 and
9–15".) The seven `JsonText` clauses (2–8) are the `f1e-yul-json-text` step;
`YulChecks` is assembled from both.
-/
namespace Solidity.Frontend.ValidatorsExercised.YulStructural
open Lean Solidity.Frontend

/-- Clause 1: an accepted declaration table keeps its entries, and their ids are distinct. -/
theorem declarationTable : ∀ X entries table, @YulJson.checkDeclarationTable X entries = some table →
    table.entries = entries ∧ (entries.map YulJson.Declaration.id).Nodup := by
  intro X entries table h
  unfold YulJson.checkDeclarationTable at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- Clause 9: the scoped JSON importer returns the decoded metadata and AST, a
shaped tree, metadata safety and a prepared scoped syntax. -/
theorem scopedJson : ∀ X table original input outside localNames bound node result,
    @YulJson.ScopedJson.check X table original input outside localNames bound node = .ok result →
    YulJson.metadata table node = .ok result.imported ∧
    YulJson.field node "AST" = .ok result.ast ∧ result.shaped.tree.prec = true ∧
    YulJson.MetadataSafetyD result.imported.flags result.imported.documentation ∧
    Nonempty (Solidity.Yul.ScopedSyntax.Prepared input.scope .A outside localNames result.shaped.tree) :=
  fun _ _ _ _ _ _ _ _ r _ => ⟨r.imported_eq, r.ast_eq, r.shaped.shaped, r.safe.derivation, ⟨r.prepared⟩⟩

/-- Clause 10: the forward JSON importer attaches every provided metadata reference. -/
theorem forwardJson : ∀ X table original input outside localNames bound node result,
    @YulJson.ForwardJson.check X table original input outside localNames bound node = .ok result →
    Nonempty (YulJson.ReferenceCover.All table original result.imported.ast result.imported.imported.references.entries) :=
  fun _ _ _ _ _ _ _ _ r _ => ⟨r.references⟩

/-- Clause 11: a checked expression is the decoder's tree with a static derivation. -/
theorem checkedExpression : ∀ F X n E bound node (r : @YulJson.CheckedExpression F X n E bound node),
    YulJson.expression bound node = .ok r.tree ∧ Nonempty (Solidity.Yul.ExprD E r.tree r.arity) :=
  fun _ _ _ _ _ _ r => ⟨r.parsed, ⟨r.derivation⟩⟩

/-- Clause 12: a checked word block has no references, the decoder's shaped
tree, metadata safety and a prepared word syntax. -/
theorem wordsChecked : ∀ outside bound node (r : YulJson.Words.Checked outside bound node),
    r.imported.references.entries = [] ∧ YulJson.blockAux bound r.ast = .ok r.shaped.tree ∧
    r.shaped.tree.prec = true ∧ YulJson.MetadataSafetyD r.imported.flags r.imported.documentation ∧
    Nonempty (Solidity.Yul.WordSyntax.Prepared outside r.shaped.tree) :=
  fun _ _ _ r => ⟨r.contract.1, r.contract.2.1, r.contract.2.2.1, r.contract.2.2.2, ⟨r.prepared⟩⟩

/-- Clause 13: a checked scoped parse has at most one `memory-safe` flag,
metadata safety and a prepared scoped syntax. -/
theorem scopedParse : ∀ X scope tier outside localNames doc src
    (r : @YulJson.ScopedParse.Checked X scope tier outside localNames doc src),
    (r.parsed.flags.filter (· == "memory-safe")).length ≤ 1 ∧
    YulJson.MetadataSafetyD r.parsed.flags doc ∧
    Nonempty (Solidity.Yul.ScopedSyntax.Prepared scope tier outside localNames r.parsed.body) :=
  fun _ _ _ _ _ _ _ r => ⟨r.uniqueFlag, r.safe.derivation, ⟨r.prepared⟩⟩

/-- Clause 14: a guarded parse carries the builtin-use check of its body. -/
theorem builtinParsed : ∀ X scope tier outside locals doc src
    (r : @YulJson.BuiltinGuard.Parsed X scope tier outside locals doc src),
    Nonempty (Solidity.Yul.BuiltinUse.Checked r.original.parsed.body) :=
  fun _ _ _ _ _ _ _ r => ⟨r.uses⟩

/-- Clause 15: a guarded JSON import carries the builtin-use check of its tree. -/
theorem builtinJsonChecked : ∀ X table names input outside locals bound node
    (r : @YulJson.BuiltinGuard.JsonChecked X table names input outside locals bound node),
    Nonempty (Solidity.Yul.BuiltinUse.Checked r.original.imported.shaped.tree) :=
  fun _ _ _ _ _ _ _ _ r => ⟨r.uses⟩

/-- Clause 16: an attached reference use is visible at its scope index and is
not shadowed by a local. -/
theorem attachedUse : ∀ root current table original write node reference attached scope n locals
    (r : @YulJson.ReferenceAttachment.Use root current table original write node reference attached scope n locals),
    Nonempty (Solidity.Yul.ScopeIndexD scope reference.declaration.index r.index) ∧
    (attached.suffix ≠ [] ∨ Solidity.Yul.NoBinding locals attached.visible) :=
  fun _ _ _ _ _ _ _ _ _ _ _ r => ⟨⟨r.visible⟩, r.priority⟩

end Solidity.Frontend.ValidatorsExercised.YulStructural
