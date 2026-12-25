import Solidity.Frontend.TypeGrammarH28.Counterexamples
import Solidity.Frontend.TypeGrammarH28.Exactness

/-!
# Mutation kills: type-name grammar

Each theorem but the last two fails under a one-change mutant of a definition of
`Frontend/TypeGrammarH28/`, or of the lexer's `fixedElem`, although the modules of
`Frontend/TypeGrammarH28/` and `Frontend/Checked/` that depend on the definition still
checked under it (mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
The docstrings name the mutants.

Equivalent mutants, which define the same predicate or function:

* `LengthAtom` with `0 ≤ budget` for `1 ≤ budget` survived; `lengthAtom_mutant_iff` proves
  that it is the same predicate.
* `dynamicTree` with the new array outside instead of inside is the same function by
  `ParserDynamicClosure.dynamic_succ`; only the form of existing proofs refuses it.
* `ParserMapping.keyTokens` with `[.elem e]` for `e.toks` is the same function by
  `ParserMapping.key_elem_spelling`, since a mapping key is never `address payable`; the same
  holds for the identical `TypeRegion.keyTokens`.  Again only the form of proofs refuses it.
-/

namespace Solidity.Examples.MutationKills.TypeGrammar

open Solidity.Source Solidity.Frontend.Checked Solidity.Frontend.TypeGrammarH28

/-- Only the six delimiters are marked: every other token is plain.
Mutant: `mark` reads `;` as a closing brace. -/
theorem mark_plain_iff (t : Tok) :
    Boundary.mark t = .plain ↔ ∀ d, t ≠ Boundary.openToken d ∧ t ≠ Boundary.closeToken d := by
  constructor
  · intro h d
    constructor <;> rintro rfl
    · rw [Boundary.mark_open] at h; cases h
    · rw [Boundary.mark_close] at h; cases h
  · intro h
    unfold Boundary.mark
    split <;> first
      | rfl
      | exact absurd rfl (h .paren).1
      | exact absurd rfl (h .paren).2
      | exact absurd rfl (h .bracket).1
      | exact absurd rfl (h .bracket).2
      | exact absurd rfl (h .brace).1
      | exact absurd rfl (h .brace).2

/-- A parameter ends exactly at `,` or `)`.
Mutants: `paramStop` also stops at `;`, or at `]`, or no longer at `)`. -/
theorem paramStop_iff (t : Tok) :
    Boundary.paramStop t = true ↔ t = .punct .comma ∨ t = .punct .rparen := by
  constructor
  · unfold Boundary.paramStop
    split
    · exact fun _ => .inl rfl
    · exact fun _ => .inr rfl
    · intro h; cases h
  · rintro (rfl | rfl) <;> rfl

/-- The left tree of `raw_yield_not_unique` spells `bool[1 + 2 + 3]`, with three distinct
literals (the right tree has the same tokens by that theorem).  Mutant: the private `atom n` is the literal `0` whatever `n`. -/
theorem leftAssociated_toks :
    leftAssociated.toks [] = some
      [.elem .bool, .punct .lbrack, .num (.dec 1 0 0), .punct .add, .num (.dec 2 0 0),
        .punct .add, .num (.dec 3 0 0), .punct .rbrack] := by
  decide +kernel

/-- The first tokens that `ParserContext.Boundary` admits, in the order of its
constructors. -/
def follows : Tok → Bool
  | .ident _ | .punct .rparen | .punct .rbrack | .punct .rbrace | .punct .comma
  | .punct .semi | .punct .doubleArrow | .kw .memory | .kw .storage | .kw .calldata => true
  | _ => false

/-- `ParserContext.Boundary rest` holds exactly when `rest` is empty or its first token is one
of `follows`, whatever its position.  Mutants: the constructor `semicolon`, `rbrace` or `rbrack` holds a `:` instead. -/
theorem boundary_iff (rest : List Located) :
    ParserContext.Boundary rest ↔ ∀ l ∈ rest.head?, follows l.tok = true := by
  constructor
  · intro h l hl
    cases h <;> cases hl <;> rfl
  · intro h
    match rest with
    | [] => exact .eof
    | ⟨t, a, b⟩ :: r =>
      have ht : follows t = true := h _ rfl
      unfold follows at ht
      split at ht
      · exact .named _ a b r
      · exact .rparen a b r
      · exact .rbrack a b r
      · exact .rbrace a b r
      · exact .comma a b r
      · exact .semicolon a b r
      · exact .arrow a b r
      · exact .memory a b r
      · exact .storage a b r
      · exact .calldata a b r
      · cases ht

/-- The witness locations of a token list are all the empty range at `0`.
Mutant: they are the ranges from `0` to `1`. -/
theorem witnessLocations_range (ts : List Tok) :
    ∀ l ∈ ParserCheck.witnessLocations ts, l.start = 0 ∧ l.stop = 0 := by
  intro l hl
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
  exact ⟨rfl, rfl⟩

/-- An expression is outside the type-name grammar, so its certificate asks nothing.
Mutant: `CertifiedAt` is `False` outside types, parameters and parameter lists. -/
theorem certifiedAt_expr (e : Syn .expr) : Exactness.CertifiedAt e := trivial

/-- An expression is outside the type-name grammar, so its balance asks nothing.
Mutant: `BalancedAt` is `False` outside types, parameters and parameter lists. -/
theorem balancedAt_expr (e : Syn .expr) : Exactness.BalancedAt e := trivial

/-- `fixedElem` accepts every width `8, 16, …, 256`, with `0` and with `80` decimals.  Mutant: `fixedElem` stops at the width `248`. -/
theorem fixedElem_widths (signed : Bool) (i : Fin 32) :
    fixedElem signed (ascii (toString (8 * (i.val + 1)) ++ "x0")) =
        some (.fixed signed (some ⟨8 * (i.val + 1), 0, by omega⟩)) ∧
      fixedElem signed (ascii (toString (8 * (i.val + 1)) ++ "x80")) =
        some (.fixed signed (some ⟨8 * (i.val + 1), 80, by omega⟩)) := by
  revert signed i
  decide +kernel

/-- The expression parser needs fuel, so no budget of `ExprAt` is `0`.  Hence the clause
`1 ≤ budget` of `LengthAtom` follows from the clause `ExprAt` beside it, and the surviving
mutant `0 ≤ budget` defines the same predicate. -/
theorem exprAt_positive {e : Syn .expr} {tokens : List Tok} {layout : List Choice} {budget : Nat}
    (h : ParserLength.ExprAt e tokens layout budget) : 1 ≤ budget := by
  cases budget with
  | zero =>
    have hp := h 0 (Nat.le_refl 0) _ (ParserCheck.witness_locations_tokens tokens) 0 0 [] [] 0
    cases hp
  | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

/-- `LengthAtom` with the mutant's clause `0 ≤ budget` is `LengthAtom`. -/
theorem lengthAtom_mutant_iff (e : Syn .expr) :
    (∀ input chunks remaining, e.yield input = some (chunks, remaining) → e.prec = true →
      ∃ layout budget, 0 ≤ budget ∧ ParserLength.ExprAt e chunks.flatten layout budget ∧
        YieldExact e layout [chunks.flatten] ∧ budget ≤ 16 * (chunks.flatten.length + 1) ∧
        Boundary.Balanced chunks.flatten ∧ chunks.flatten ≠ []) ↔ ParserLength.LengthAtom e := by
  constructor <;> intro h input chunks remaining hy hp <;>
    obtain ⟨layout, budget, _, he, hr⟩ := h input chunks remaining hy hp
  · exact ⟨layout, budget, exprAt_positive he, he, hr⟩
  · exact ⟨layout, budget, Nat.zero_le _, he, hr⟩

/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.mark_plain_iff' does not depend on any axioms -/
#guard_msgs in #print axioms mark_plain_iff
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.paramStop_iff' does not depend on any axioms -/
#guard_msgs in #print axioms paramStop_iff
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.leftAssociated_toks' does not depend on any axioms -/
#guard_msgs in #print axioms leftAssociated_toks
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.boundary_iff' does not depend on any axioms -/
#guard_msgs in #print axioms boundary_iff
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.witnessLocations_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms witnessLocations_range
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.certifiedAt_expr' does not depend on any axioms -/
#guard_msgs in #print axioms certifiedAt_expr
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.balancedAt_expr' does not depend on any axioms -/
#guard_msgs in #print axioms balancedAt_expr
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.fixedElem_widths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms fixedElem_widths
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.exprAt_positive' does not depend on any axioms -/
#guard_msgs in #print axioms exprAt_positive
/-- info: 'Solidity.Examples.MutationKills.TypeGrammar.lengthAtom_mutant_iff' does not depend on any axioms -/
#guard_msgs in #print axioms lengthAtom_mutant_iff

end Solidity.Examples.MutationKills.TypeGrammar
