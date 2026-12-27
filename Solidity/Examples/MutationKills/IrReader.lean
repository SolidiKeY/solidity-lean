import Solidity.SolcValidation.IrParse

/-!
# Mutation kills: the solc IR reader

Each theorem of the first part is a law of a definition of `SolcValidation/IrParse.lean` that one
small change of the definition breaks, where the library modules that use it still checked.  The
docstrings name the change; most laws put a refused text beside its accepted neighbour.  For the
parser definitions a later check (the token certificate or `objectWf`) often still refuses the text
under the mutant; the law then fixes the message, that is, where the text is refused.
The second part shows that the reader accepts some texts solc refuses.
-/

namespace Solidity.MutationKillsIrReader
open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax

/-- The message of a refusal; `none` exactly when `r` is a success. -/
def refusal {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

/-- An object with code `body`. -/
def code (body : String) : String := "object \"A\" { code { " ++ body ++ " } }"

/-- A block that defines one function with an empty body. -/
def oneFunction : Block [] ⟨false, false⟩ [] :=
  .mk [⟨"f", [], []⟩] (.cons (.mk [] .nil .nil) .nil) (.fn ⟨0, by decide⟩ .nil)

/-- `$` starts an identifier, `@` does not.  Mutant: `isIdStart` accepts `@`. -/
theorem lex_id_start :
    lex "$a" = some [.ident "$a"] ∧ lex "@a" = none := by
  decide +kernel

/-- `.` continues an identifier, `-` does not.  Mutant: `isIdChar` accepts `-`. -/
theorem lex_id_char :
    lex "a.b" = some [.ident "a.b"] ∧ lex "a-b" = none := by
  decide +kernel

/-- A string needs its closing quote.  Mutant: the end of input closes it. -/
theorem lex_open_string :
    lex "\"a\"" = some [.str "a"] ∧ lex "\"a" = none := by
  decide +kernel

/-- An unescaped `\n` may not stand in a string.  Mutant: it may. -/
theorem lex_string_newline :
    lex "\"a b\"" = some [.str "a b"] ∧ lex "\"a\nb\"" = none := by
  decide +kernel

/-- A hex string needs its closing quote.  Mutant: the end of input closes it. -/
theorem lex_open_hex :
    lex "hex\"01\"" = some [.hex [1]] ∧ lex "hex\"01" = none := by
  decide +kernel

/-- A block comment needs its end.  Mutant: the end of input closes it. -/
theorem lex_open_comment :
    lex "a /* b */" = some [.ident "a"] ∧ lex "a /* b" = none := by
  decide +kernel

/-- `hexValue` refuses a character that is no hex digit.  Mutant: it counts as 0. -/
theorem hexValue_digit :
    hexValue ['1', 'f'] = some 31 ∧ hexValue ['1', 'g'] = none := by
  decide +kernel

/-- A decimal number has no leading zero.  Mutant: `lexNumber` drops the check. -/
theorem lex_leading_zero :
    lex "10" = some [.num 10] ∧ lex "01" = none := by
  decide +kernel

/-- A decimal number may not run into an identifier.  Mutant: `lexNumber` drops the check. -/
theorem lex_number_then_letter :
    lex "1 a" = some [.num 1, .ident "a"] ∧ lex "1a" = none := by
  decide +kernel

/-- A character that starts no token is refused.  Mutant: `lexGo` skips it. -/
theorem lex_unknown_char :
    lex "a b" = some [.ident "a", .ident "b"] ∧ lex "a # b" = none := by
  decide +kernel

/-- For the text `{}`, one step per character and one for the end suffice.
Mutant: `lex` has one step less. -/
theorem lex_fuel :
    lex "{}" = some [.lbrace, .rbrace] := by
  decide +kernel

/-- An out-of-range number makes no literal.  Mutant: it becomes `0`. -/
theorem mkLit_range :
    (mkLit (.num (2 ^ 256 - 1))).toOption.isSome = true ∧
    (mkLit (.num (2 ^ 256))).toOption.isSome = false := by
  decide +kernel

/-- `true` and `false` read as themselves.  Mutant: `false` reads as `true`. -/
theorem litTok_bool :
    litTok? (.ident "true") = some (.bool true) ∧
    litTok? (.ident "false") = some (.bool false) := by
  decide +kernel

/-- An object operation is no function name.  Mutant: `reserved` leaves out `objectNames`. -/
theorem reserved_object_name :
    refusal (parse (code "function datasizes() { }")) = none ∧
    refusal (parse (code "function datasize() { }")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- An unknown assignment target is refused.  Mutant: it is left out of the targets. -/
theorem resolveTargets_unknown :
    refusal (resolveTargets ["x"] ["x"]) = none ∧
    refusal (resolveTargets ["x"] ["x", "y"]) = some "unknown assignment target y" := by
  decide +kernel

/-- An unknown variable is refused.  Mutant: it reads as the literal `0`. -/
theorem parseExpr_unknown :
    refusal (parseExpr [] ["x"] 1 [.ident "x"]) = none ∧
    refusal (parseExpr [] ["x"] 1 [.ident "y"]) = some "unknown variable y" := by
  decide +kernel

/-- An argument list needs its `)`.  Mutant: the end of input closes an empty one. -/
theorem parseArgs_open :
    refusal (parseArgs [] [] 3 [.rparen]) = none ∧
    refusal (parseArgs [] [] 3 []) = some "expected expression at end of input" := by
  decide +kernel

/-- A nonempty argument list needs its `)`.  Mutant: anything but `,` ends it, unread. -/
theorem parseArgs1_open :
    refusal (parseArgs1 [] [] 2 [.num 1, .rparen]) = none ∧
    refusal (parseArgs1 [] [] 2 [.num 1, .rbrace]) = some "expected , or ) in arguments" := by
  decide +kernel

/-- A call of an unknown function is refused by name.  Mutant: it reads as the literal `0`. -/
theorem parse_unknown_function :
    refusal (parse (code "stop()")) = none ∧
    refusal (parse (code "stap()")) = some "unknown function stap" := by
  decide +kernel

/-- `->` needs a return name.  Mutant: the check is dropped. -/
theorem parseHeader_arrow :
    refusal (parseHeader [.ident "f", .lparen, .rparen, .arrow, .ident "r"]) = none ∧
    refusal (parseHeader [.ident "f", .lparen, .rparen, .arrow]) = some "f: empty return list" := by
  decide +kernel

/-- The scan of a block needs its `}`.  Mutant: the end of input closes it. -/
theorem scanSigs_open :
    refusal (scanSigs 2 0 [.rbrace]) = none ∧
    refusal (scanSigs 2 0 []) = some "unterminated block" := by
  decide +kernel

/-- A body without a signature is refused.  Mutant: extra bodies are ignored. -/
theorem assemble_count :
    refusal (assemble [] [] []) = none ∧
    refusal (assemble [] [] [⟨⟨"f", [], []⟩, .mk [] .nil .nil⟩]) =
      some "function count mismatch" := by
  decide +kernel

/-- An initializer returns one value per name: `1` returns one, `f()` two.  Mutants: a missing value
is accepted; a surplus one is dropped. -/
theorem parseInit_arity :
    let read (xs : List String) (toks : List Tok) :=
      refusal (parseInit [⟨"f", [], ["a", "b"]⟩] [] xs 3 (.assign :: toks))
    let f : List Tok := [.ident "f", .lparen, .rparen]
    read ["x"] [.num 1] = none ∧ read ["x", "y"] f = none ∧
    read ["x", "y"] [.num 1] = some s!"let {["x", "y"]}: initializer returns {1} values" ∧
    read ["x"] f = some s!"let {["x"]}: initializer returns {2} values" :=
  ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- A condition needs a block.  Mutant: a missing block reads as an empty one. -/
theorem parse_missing_block :
    refusal (parse (code "if 1 { }")) = none ∧
    refusal (parse (code "if 1 stop()")) = some "expected {" := by
  decide +kernel

/-- A `let` that reuses a visible name is refused where it is read.  Mutant: `parseItems` leaves it
to `objectWf`. -/
theorem parseItems_shadow :
    (parseItems [] ⟨false, false⟩ ["x"] [] 0 2 [.ident "let", .ident "y", .rbrace]).toOption.isSome
      = true ∧
    (parseItems [] ⟨false, false⟩ ["x"] [] 0 2 [.ident "let", .ident "x", .rbrace]).toOption.isSome
      = false := by
  decide +kernel

/-- `leave` stands in a function only.  Mutant: elsewhere it reads as an empty block. -/
theorem parse_leave :
    refusal (parse (code "function f() { leave }")) = none ∧
    refusal (parse (code "leave")) = some "leave outside a function" := by
  decide +kernel

/-- A case label is a literal.  Mutant: another label ends the cases. -/
theorem parse_case_label :
    refusal (parse (code "switch 1 case 2 { }")) = none ∧
    refusal (parse (code "switch 1 case x { }")) = some "case label is not a literal" := by
  decide +kernel

/-- A `let` in a `for` initializer names something.  Mutant: `parseLoop` drops the check. -/
theorem parse_loop_let :
    refusal (parse (code "for { let x } 1 { } { }")) = none ∧
    refusal (parse (code "for { let } 1 { } { }")) = some "let without names" := by
  decide +kernel

/-- An object starts with `code`.  Mutant: any identifier is read there. -/
theorem parse_code_word :
    refusal (parse "object \"A\" { code { } }") = none ∧
    refusal (parse "object \"A\" { data { } }") =
      some "expected object \"name\" { code { … } … }" := by
  decide +kernel

/-- An object needs its `}`.  Mutant: anything else closes it. -/
theorem parse_object_end :
    refusal (parse "object \"A\" { code { } }") = none ∧
    refusal (parse "object \"A\" { code { }") = some "expected object, hex data or }" := by
  decide +kernel

/-- Text after the root object is refused as such.  Mutant: `parse` ignores what `parseObject`
leaves (the token certificate then refuses, with another message). -/
theorem parse_trailing :
    refusal (parse (code "")) = none ∧
    refusal (parse (code "" ++ " x")) = some "trailing tokens after the root object" := by
  decide +kernel

/-- A builtin is no declared name.  Mutant: `declOk` leaves out `reserved`. -/
theorem declOk_reserved :
    refusal (parse (code "function sum() { }")) = none ∧
    refusal (parse (code "function add() { }")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- A variable may not take the name of a visible function.  Mutant: `declOk` drops the check. -/
theorem declOk_function :
    refusal (parse (code "function f() { } let g")) = none ∧
    refusal (parse (code "function f() { } let f")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- Case values are distinct.  Mutant: `nodupWords` drops the check. -/
theorem switch_values :
    refusal (parse (code "switch 1 case 1 { } case 2 { }")) = none ∧
    refusal (parse (code "switch 1 case 1 { } case 0x01 { }")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- `pc` is refused.  Mutant: `Expr.wf` accepts it. -/
theorem pc_refused :
    refusal (parse (code "pop(gas())")) = none ∧
    refusal (parse (code "pop(pc())")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- A variable points at the innermost binder of its name.  Mutant: `Expr.wf` drops the check. -/
theorem var_binder :
    (Expr.var (F := []) (L := ["x", "x"]) "x" .here).wf = true ∧
    (Expr.var (F := []) (L := ["x", "x"]) "x" (.there .here)).wf = false := by
  decide +kernel

/-- The first argument is checked.  Mutant: `Args.wf` skips it. -/
theorem args_head :
    refusal (parse (code "pop(add(gas(), 1))")) = none ∧
    refusal (parse (code "pop(add(pc(), 1))")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- An initializer is checked.  Mutant: `initWf` accepts every one. -/
theorem init_checked :
    refusal (parse (code "let x := gas()")) = none ∧
    refusal (parse (code "let x := pc()")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- Assignment targets are distinct.  Mutant: `Stmt.wf` drops the check. -/
theorem targets_distinct :
    refusal (parse (code "let x, y x, y := f() function f() -> a, b { }")) = none ∧
    refusal (parse (code "let x, y x, x := f() function f() -> a, b { }")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- The body of a case is checked.  Mutant: `Cases.wf` skips it. -/
theorem case_bodies :
    refusal (parse (code "switch 1 case 1 { pop(gas()) }")) = none ∧
    refusal (parse (code "switch 1 case 1 { pop(pc()) }")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- A `switch` has a case or a default.  Mutant: `Cases.nonempty` accepts none. -/
theorem switch_nonempty :
    refusal (parse (code "switch 1 default { }")) = none ∧
    refusal (parse (code "switch 1")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- A `for` initializer defines no function, not even in a nested block.  Mutant: `Loop.wf` checks
its statements as ordinary ones. -/
theorem loop_init_function :
    refusal (parse (code "for { { } } 1 { } { }")) = none ∧
    refusal (parse (code "for { { function f() { } } } 1 { } { }")) =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-- Every function of a group has its marker.  Mutant: `Items.wf` drops the final count. -/
theorem items_all_functions :
    (Items.fn (F := []) (c := ⟨false, false⟩) (L := []) (g := 1) 0 .nil).wf false 0 = true ∧
    (Items.nil (F := []) (c := ⟨false, false⟩) (L := []) (g := 1)).wf false 0 = false := by
  decide +kernel

/-- `oneFunction` is well-formed as an ordinary block and not in a `for` initializer.  Mutant:
`Block.wf` drops the check. -/
theorem block_init :
    (oneFunction.wf false) = true ∧ (oneFunction.wf true) = false := by
  decide +kernel

/-- Members of an object have distinct names.  Mutant: `objectWf` drops the check. -/
theorem members_distinct :
    refusal (parse "object \"A\" { code { } data \"d\" hex\"00\" data \"e\" hex\"01\" }") = none ∧
    refusal (parse "object \"A\" { code { } data \"d\" hex\"00\" data \"d\" hex\"01\" }") =
      some "tree violates scoping or static rules" := by
  decide +kernel

/-! ## Texts solc refuses and the reader accepts

Each text below was given to solc 0.8.38 (`--strict-assembly`), which refuses it with the quoted
error.  The refusals are observations of that compiler, not theorems; the theorems say that the
reader succeeds. -/

/-- solc: `"x." is not a valid identifier (ends with a dot)` and
`"a..b" is not a valid identifier (contains consecutive dots)`. -/
theorem accepts_dotted_names :
    refusal (parse (code "let x. := 1")) = none ∧
    refusal (parse (code "let a..b := 1")) = none := by
  decide +kernel

/-- solc: `Expected identifier but got 'ILLEGAL'`; `The identifier "jump" is reserved and can not be
used`; `Cannot use builtin function name "verbatim_1i_1o" as identifier name`. -/
theorem accepts_reserved_names :
    refusal (parse (code "let hex := 1")) = none ∧ refusal (parse (code "let jump := 1")) = none ∧
      refusal (parse (code "function verbatim_1i_1o() { }")) = none := by
  decide +kernel

/-- solc: `Variable name x already taken in this scope`. -/
theorem accepts_shadowing_across_function :
    refusal (parse (code "let x := 1 function g() { let x := 2 }")) = none := by
  decide +kernel

/-- solc: `Object name cannot be empty`; `Expected 'StringLiteral' but got 'ILLEGAL'` (an invalid
escape, and an unescaped non-ASCII character).  The reader keeps object names as raw text, as the
header of `IrParse.lean` says; it refuses such characters in literals only. -/
theorem accepts_bad_object_names :
    refusal (parse "object \"\" { code { } }") = none ∧
      refusal (parse "object \"\\q\" { code { } }") = none ∧
      refusal (parse "object \"é\" { code { } }") = none := by
  decide +kernel

/-- solc: `Object name cannot be the same as the name of the containing object`;
`Object name "a" already exists inside the containing object` (`\x61` is `a`; the
reader compares raw text, as the header of `IrParse.lean` says). -/
theorem accepts_repeated_object_names :
    refusal (parse "object \"A\" { code { } object \"A\" { code { } } }") = none ∧
      refusal (parse "object \"A\" { code { } data \"a\" hex\"00\" data \"\\x61\" hex\"01\" }")
        = none := by
  decide +kernel

end Solidity.MutationKillsIrReader

/-- info: 'Solidity.MutationKillsIrReader.lex_id_start' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_id_start
/-- info: 'Solidity.MutationKillsIrReader.lex_id_char' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_id_char
/-- info: 'Solidity.MutationKillsIrReader.lex_open_string' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_open_string
/-- info: 'Solidity.MutationKillsIrReader.lex_string_newline' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_string_newline
/-- info: 'Solidity.MutationKillsIrReader.lex_open_hex' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_open_hex
/-- info: 'Solidity.MutationKillsIrReader.lex_open_comment' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_open_comment
/-- info: 'Solidity.MutationKillsIrReader.hexValue_digit' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.hexValue_digit
/-- info: 'Solidity.MutationKillsIrReader.lex_leading_zero' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_leading_zero
/-- info: 'Solidity.MutationKillsIrReader.lex_number_then_letter' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_number_then_letter
/-- info: 'Solidity.MutationKillsIrReader.lex_unknown_char' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_unknown_char
/-- info: 'Solidity.MutationKillsIrReader.lex_fuel' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.lex_fuel
/-- info: 'Solidity.MutationKillsIrReader.mkLit_range' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.mkLit_range
/-- info: 'Solidity.MutationKillsIrReader.litTok_bool' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.litTok_bool
/-- info: 'Solidity.MutationKillsIrReader.reserved_object_name' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.reserved_object_name
/-- info: 'Solidity.MutationKillsIrReader.resolveTargets_unknown' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.resolveTargets_unknown
/-- info: 'Solidity.MutationKillsIrReader.parseExpr_unknown' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parseExpr_unknown
/-- info: 'Solidity.MutationKillsIrReader.parseArgs_open' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parseArgs_open
/-- info: 'Solidity.MutationKillsIrReader.parseArgs1_open' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parseArgs1_open
/-- info: 'Solidity.MutationKillsIrReader.parse_unknown_function' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_unknown_function
/-- info: 'Solidity.MutationKillsIrReader.parseHeader_arrow' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parseHeader_arrow
/-- info: 'Solidity.MutationKillsIrReader.scanSigs_open' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.scanSigs_open
/-- info: 'Solidity.MutationKillsIrReader.assemble_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.assemble_count
/-- info: 'Solidity.MutationKillsIrReader.parseInit_arity' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parseInit_arity
/-- info: 'Solidity.MutationKillsIrReader.parse_missing_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_missing_block
/-- info: 'Solidity.MutationKillsIrReader.parseItems_shadow' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parseItems_shadow
/-- info: 'Solidity.MutationKillsIrReader.parse_leave' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_leave
/-- info: 'Solidity.MutationKillsIrReader.parse_case_label' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_case_label
/-- info: 'Solidity.MutationKillsIrReader.parse_loop_let' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_loop_let
/-- info: 'Solidity.MutationKillsIrReader.parse_code_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_code_word
/-- info: 'Solidity.MutationKillsIrReader.parse_object_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_object_end
/-- info: 'Solidity.MutationKillsIrReader.parse_trailing' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.parse_trailing
/-- info: 'Solidity.MutationKillsIrReader.declOk_reserved' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.declOk_reserved
/-- info: 'Solidity.MutationKillsIrReader.declOk_function' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.declOk_function
/-- info: 'Solidity.MutationKillsIrReader.switch_values' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.switch_values
/-- info: 'Solidity.MutationKillsIrReader.pc_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.pc_refused
/-- info: 'Solidity.MutationKillsIrReader.var_binder' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.var_binder
/-- info: 'Solidity.MutationKillsIrReader.args_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.args_head
/-- info: 'Solidity.MutationKillsIrReader.init_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.init_checked
/-- info: 'Solidity.MutationKillsIrReader.targets_distinct' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.targets_distinct
/-- info: 'Solidity.MutationKillsIrReader.case_bodies' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.case_bodies
/-- info: 'Solidity.MutationKillsIrReader.switch_nonempty' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.switch_nonempty
/-- info: 'Solidity.MutationKillsIrReader.loop_init_function' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.loop_init_function
/-- info: 'Solidity.MutationKillsIrReader.items_all_functions' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.items_all_functions
/-- info: 'Solidity.MutationKillsIrReader.block_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.block_init
/-- info: 'Solidity.MutationKillsIrReader.members_distinct' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.members_distinct
/-- info: 'Solidity.MutationKillsIrReader.accepts_dotted_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.accepts_dotted_names
/-- info: 'Solidity.MutationKillsIrReader.accepts_reserved_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.accepts_reserved_names
/-- info: 'Solidity.MutationKillsIrReader.accepts_shadowing_across_function' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.accepts_shadowing_across_function
/-- info: 'Solidity.MutationKillsIrReader.accepts_bad_object_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.accepts_bad_object_names
/-- info: 'Solidity.MutationKillsIrReader.accepts_repeated_object_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsIrReader.accepts_repeated_object_names
