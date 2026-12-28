import Solidity.Frontend.Yul.Parsing

/-!
# Mutation kills: the Yul source parsers

But for `pc_closed_only`, each theorem states a property of `parseAssembly`,
`parseDeclarationAssembly` or a `parse` of
`Frontend/Yul/{Closed,Word,Occurrence,Scoped}Parse.lean` that fails under a one-change mutant
of that definition.  The docstrings name the change.  `pc_closed_only` records a text that Yul
refuses and one of the parsers accepts.  A theorem on concrete texts claims nothing about
other texts.
-/

namespace Solidity.Examples.MutationKills.FrontendYulParsers

open Solidity.Frontend.Checked Solidity.Yul

/-- The assembly statement with block `body`, as source bytes. -/
def block (body : String) : Bytes := ascii ("assembly {" ++ body ++ "}")

/-! ## Grammar -/

/-- Solidity's assembly statement may name its dialect, `assembly "evmasm" { … }`.
Mutant: `assemblyParser` refuses the dialect string. -/
theorem dialect_accepted :
    (parseAssembly (ascii "assembly \"evmasm\" {}")).map (·.evmasm) = some true := by
  decide +kernel

/-- A flag list may name an unknown flag beside `memory-safe`; both are kept in order.
Mutants: `assemblyParser` refuses an unknown flag; it refuses two flags. -/
theorem flags_kept :
    (parseAssembly (ascii "assembly (\"other\", \"memory-safe\") {}")).map (·.flags) =
      some ["other", "memory-safe"] := by
  decide +kernel

/-- A block is a statement, here twelve deep.  Mutant: `assemblyParser` caps the nesting below
twelve. -/
theorem nesting_accepted :
    (parseAssembly (block "{{{{{{{{{{{{}}}}}}}}}}}}")).isSome = true := by decide +kernel

/-- One text for each of these Yul statements: `switch`, `if`, assignment, `let`, function
definition (with `leave`, with parameters and a return), `for` and call.
Mutants: `assemblyParser` refuses a leading `switch`, `if`, assignment or `let` without a
value, treats `leave` as `break`, or swaps the first and the second block of a `for`. -/
theorem statements_accepted :
    ["switch 1 case 0 {} default { let y }", "if 1 {}", "x := 1", "let x",
      "function f() { leave }", "function f(a, b) -> r {}", "for { let i } 1 { i := 1 } { break }",
      "pop(1) mstore(0, 1)"].all (fun body => (parseAssembly (block body)).isSome) = true := by
  decide +kernel

/-! ## The reason of a refusal

A text that is no assembly statement, and only such a text, is refused as ungrammatical.
Mutants: the grammar failure is reported as another refusal; every refusal of the static
checks is reported as a grammar failure. -/

theorem closed_grammar_iff (outside : List String) (src : Bytes) :
    ClosedSyntax.parse outside src = .error .grammar ↔ parseAssembly src = none := by
  unfold ClosedSyntax.parse
  cases parseAssembly src with
  | none => simp
  | some p =>
      simp only [reduceCtorEq, iff_false]
      unfold ClosedSyntax.check
      repeat' split
      all_goals simp [Except.map]

theorem word_grammar_iff (outside : List String) (src : Bytes) :
    WordSyntax.parse outside src = .error (.input .grammar) ↔ parseAssembly src = none := by
  have closed := closed_grammar_iff outside src
  unfold ClosedSyntax.parse at closed
  unfold WordSyntax.parse
  cases h : parseAssembly src with
  | none => simp
  | some p =>
      simp only [h, reduceCtorEq, iff_false] at closed ⊢
      unfold WordSyntax.prepare
      split
      · next reason failed => simpa [failed, Except.map] using closed
      · split <;> simp [Except.map]

theorem occurrence_grammar_iff (outside localNames : List String) (src : Bytes) :
    OccurrenceSyntax.parse outside localNames src = .error .grammar ↔
      parseAssembly src = none := by
  unfold OccurrenceSyntax.parse
  cases parseAssembly src with
  | none => simp
  | some p =>
      simp only [reduceCtorEq, iff_false, OccurrenceSyntax.prepare]
      cases OccurrenceCheck.check localNames false p.body <;>
        cases WordSyntax.prepare outside p.body <;>
        simp [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem scoped_grammar_iff {X} (scope : BlockScope.Scope X) (tier : Tier)
    (outside localNames : List String) (src : Bytes) :
    ScopedSyntax.parse scope tier outside localNames src = .error .grammar ↔
      parseAssembly src = none := by
  unfold ScopedSyntax.parse
  cases parseAssembly src with
  | none => simp
  | some p =>
      simp only [reduceCtorEq, iff_false, ScopedSyntax.prepare]
      cases DeclarationScope.checkBlock outside [] p.body <;>
        cases Placement.checkBlock p.body <;>
        cases OccurrenceCheck.check localNames false p.body <;>
        cases ScopedBlockTyping.checkBlock scope ClosedSyntax.rootEnv ClosedSyntax.rootControl
          p.body <;>
        simp only [bind, Except.bind, Except.mapError] <;>
        repeat' split
      all_goals simp_all [Except.map]

/-! ## Names from outside the text

A Yul variable may not take the name of a Solidity declaration outside the block, while a
function parameter may; a Solidity local variable may not be read inside a Yul function,
even under a parameter of its name; no declaration repeats a visible Yul name. -/

/-- A declaration that repeats a visible Yul name is refused, be it a variable, a function or
a parameter.  Mutant: `parseDeclarationAssembly` forgets `visible`. -/
theorem visible_not_redeclared :
    ["let x", "function x() {}", "function f(x) {}"].all (fun body =>
      (parseDeclarationAssembly [] ["x"] (block body)).isNone &&
        (parseDeclarationAssembly [] [] (block body)).isSome) = true := by
  decide +kernel

/-- Mutant: `ClosedSyntax.parse` forgets the outside names. -/
theorem closed_outside :
    (ClosedSyntax.parse ["x"] (block "let x")).isOk = false ∧
      (ClosedSyntax.parse [] (block "let x")).isOk = true := by
  decide +kernel

/-- Mutant: `WordSyntax.parse` forgets the outside names. -/
theorem word_outside :
    (WordSyntax.parse ["x"] (block "let x")).isOk = false ∧
      (WordSyntax.parse [] (block "let x")).isOk = true := by
  decide +kernel

/-- Mutants: `OccurrenceSyntax.parse` swaps or forgets its two name lists, or uses one for
both. -/
theorem occurrence_names :
    (OccurrenceSyntax.parse ["x"] [] (block "let x")).isOk = false ∧
      (OccurrenceSyntax.parse ["x"] [] (block "function f(x) -> r { r := x }")).isOk = true ∧
      (OccurrenceSyntax.parse [] ["x"] (block "function f(x) -> r { r := x }")).isOk = false := by
  decide +kernel

/-- Mutants: `ScopedSyntax.parse` swaps or forgets its two name lists, or uses one for
both. -/
theorem scoped_names :
    (ScopedSyntax.parse .closed .A ["x"] [] (block "let x")).isOk = false ∧
      (ScopedSyntax.parse .closed .A ["x"] [] (block "function f(x) -> r { r := x }")).isOk =
        true ∧
      (ScopedSyntax.parse .closed .A [] ["x"] (block "function f(x) -> r { r := x }")).isOk =
        false := by
  decide +kernel

/-- Memory needs tier `B` and `return` tier `C`.
Mutants: `ScopedSyntax.parse` checks every text at tier `A`, or at tier `C`. -/
theorem scoped_tier :
    (ScopedSyntax.parse .closed .A [] [] (block "mstore(0, 1)")).isOk = false ∧
      (ScopedSyntax.parse .closed .B [] [] (block "mstore(0, 1)")).isOk = true ∧
      (ScopedSyntax.parse .closed .B [] [] (block "return(0, 0)")).isOk = false ∧
      (ScopedSyntax.parse .closed .C [] [] (block "return(0, 0)")).isOk = true := by
  decide +kernel

/-! ## A text that Yul refuses -/

/-- `ClosedSyntax.parse` accepts `pc()`, which solc 0.8.38 refuses in strict assembly.
`WordSyntax.parse` refuses it, and so does `ScopedSyntax.parse` at every tier. -/
theorem pc_closed_only :
    (ClosedSyntax.parse [] (block "pop(pc())")).isOk = true ∧
      (WordSyntax.parse [] (block "pop(pc())")).isOk = false ∧
      ([.A, .B, .C] : List Tier).all (fun tier =>
        !(ScopedSyntax.parse .closed tier [] [] (block "pop(pc())")).isOk) = true := by
  decide +kernel

end Solidity.Examples.MutationKills.FrontendYulParsers

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.dialect_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.dialect_accepted

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.flags_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.flags_kept

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.nesting_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.nesting_accepted

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.statements_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.statements_accepted

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.closed_grammar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.closed_grammar_iff

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.word_grammar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.word_grammar_iff

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.occurrence_grammar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.occurrence_grammar_iff

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.scoped_grammar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.scoped_grammar_iff

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.visible_not_redeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.visible_not_redeclared

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.closed_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.closed_outside

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.word_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.word_outside

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.occurrence_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.occurrence_names

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.scoped_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.scoped_names

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.scoped_tier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.scoped_tier

/-- info: 'Solidity.Examples.MutationKills.FrontendYulParsers.pc_closed_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.MutationKills.FrontendYulParsers.pc_closed_only
