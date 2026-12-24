import Solidity.Frontend.Checked.Certificate
import Solidity.Frontend.Checked.LexExamples
import Solidity.Frontend.Checked.TypeExampleCore

/-!
# Mutation kills: the checked source frontend

Each theorem is about a definition of `Solidity/Frontend/Checked/` and fails under one
small change of it, named in the docstring, that the modules checked in the mutation run
(protocol of `docs/audits/direction-tools/mutation-run/`) did not reject.
-/

namespace Solidity.MutationKillsCheckedFrontend

open Solidity.Source Solidity.Frontend.Checked

/-! ## Tokens and tables -/

/-- `var` is reserved. Mutant: `reservedKeywords` without it. -/
theorem var_reserved : reservedKeywords.contains "var" = true := by decide +kernel

/-- The Yul booleans keep their values. Mutant: `false` is read as `true`. -/
theorem yul_booleans :
    (yulWordTable (ascii "true"), yulWordTable (ascii "false")) =
      (some (.bool true), some (.bool false)) := by decide +kernel

/-! ## Lexer -/

/-- A carriage return separates tokens. Mutant: `isWs` without it. -/
theorem carriage_return_ws : lexToks "a\rb" = some [.ident "a", .ident "b"] := by decide +kernel

/-- DEL is not printable in a string. Mutant: `printable` up to 127. -/
theorem refuse_delete_char : (lex [34, 127, 34]).toOption.isNone = true := by decide +kernel

/-- `fixed` is the signed type. Mutant: `fixedElem` drops the sign of the bare word. -/
theorem fixed_signed : lexToks "fixed" = some [.elem (.fixed true none)] := by decide +kernel

/-- U+2029 is refused in a line comment. Mutant: `irregularBreak` knows U+2028 only. -/
theorem refuse_paragraph_separator :
    (lex (ascii "// a" ++ [0xE2, 0x80, 0xA9])).toOption.isNone = true := by decide +kernel

/-- An open first-strong isolate (U+2068) is refused. Mutant: `bidiBalanced` does not count it. -/
theorem refuse_open_fsi :
    (lex (ascii "// a" ++ [0xE2, 0x81, 0xA8])).toOption.isNone = true := by decide +kernel

/-- An open direction override is refused in a block comment. Mutant: `trivia` checks line
comments only. -/
theorem refuse_block_comment_override :
    (lex (ascii "/* " ++ [0xE2, 0x80, 0xAE] ++ ascii "*/")).toOption.isNone = true := by
  decide +kernel

/-- DEL is refused in a pragma. Mutant: `pragmaWordOk` up to 127. -/
theorem refuse_pragma_delete_char :
    (lex (ascii "pragma a" ++ [127] ++ ascii ";")).toOption.isNone = true := by decide +kernel

/-- Yul's `0x` needs a digit. Mutant: `yulNumber` reads it as `0`. -/
theorem refuse_yul_hex_empty :
    lexErr "assembly { let x := 0x }" = some (20, "malformed number") := by decide +kernel

/-- `E` starts an exponent as `e` does. Mutant: `numberSpan` stops before `E`. -/
theorem exponent_upper : lexToks "1E3" = some [.num (.dec 1 0 3)] := by decide +kernel

/-- Two pieces do not split one whitespace run. Mutant: `maximal` tries no byte of whitespace. -/
theorem whitespace_maximal :
    decide (Lexed (ascii "  ") [⟨.trivia .ws, [32]⟩, ⟨.trivia .ws, [32]⟩]) = false := by
  decide +kernel

/-- A Yul hexadecimal number is not glued to a word. Mutant: `noGlue` skips that class. -/
theorem noGlue_yulHex :
    noGlue [⟨.tok (.yulHex 1), ascii "0x1"⟩, ⟨.tok (.ident "g"), ascii "g"⟩] = false := by
  decide +kernel

/-- A line break is no unicode-string character. Mutant: `unicodeChar` tests the quote only. -/
theorem unicode_newline (q : UInt8) : unicodeChar q 10 = false :=
  Bool.and_false _

/-- A block comment ends a pragma word. Mutant: `split` stops at `//` only. -/
theorem pragma_block_comment :
    lexToks "pragma a/* b */c;" = some [.kw .pragma, .pragmaWord "a", .pragmaWord "c",
      .punct .semi] := by decide +kernel

/-! ## Parser -/

/-- `%` binds tighter than `+`. Mutant: `binOf` puts it on the level of `+`. -/
theorem mod_level : parsesTo expr "a + b % c"
    (.addSub .add (.ident "a") (.mulDivMod .mod (.ident "b") (.ident "c"))) = true := by
  decide +kernel

/-- `^` is user-definable. Mutant: `userOpOf` without it. -/
theorem using_bitXor : (parse (ascii "using {f as ^} for T;")).toOption.isSome = true := by
  decide +kernel

/-- The attribute order read is returned in source order. Mutant: `fnTypeAttrs` returns it
reversed when its count runs out. -/
theorem function_type_attrs : parsesTo typeName "function () external view"
    (.fnType .nil (some .external) (some .view) .nil) = true ∧
    ((fnTypeAttrs 0 none none [.mutab, .vis] ⟨[], [], 0⟩).toOption.map (·.1.2.2)) =
      some [.vis, .mutab] := by decide +kernel

/-- `f({})` has an empty list of named arguments. Mutant: `callArgs` builds the positional one. -/
theorem empty_named_args : parsesTo expr "f({})" (.call (.ident "f") (.named .nil)) = true := by
  decide +kernel

/-- `return ]` lacks an expression. Mutant: `optExprBefore` stops at any `]`. -/
theorem return_needs_expression : unitErr "contract C { function f() public { return ]; } }" =
    some (42, "expected an expression") := by decide +kernel

/-- `transient` before `=` is a name. Mutant: `contractPart'` knows this before `;` only. -/
theorem transient_named_initialized :
    (parse (ascii "contract C { uint transient = 1; }")).toOption.isSome = true := by
  decide +kernel

/-- `layout at` and `is` come in either order. Mutant: `topLevel` records the other order. -/
theorem layout_after_bases :
    (parse (ascii "contract C is B layout at 1 { }")).toOption.isSome &&
      (parse (ascii "contract C layout at 1 is B { }")).toOption.isSome = true := by
  decide +kernel

/-- A local declaration keeps its data location. Mutant: `declHead` drops it. -/
theorem local_location :
    (parse (ascii "contract C { function f() public { uint[] storage a; } }")).toOption.isSome =
      true := by decide +kernel

/-- A base takes no named arguments, refused where they end. Mutant: `inheritList` leaves it to
`Syn.prec`. -/
theorem refuse_named_base :
    unitErr "contract C is B({x: 1}) {}" = some (24, "expected a primary expression") := by
  decide +kernel

/-! ## Precedence -/

/-- No statement starts with an empty tuple, a conditional's condition included. Mutant:
`Syn.leftEmptyTuple` without the conditional. -/
theorem refuse_cond_empty_tuple (a b : Syn .expr) :
    (Syn.exprStmt (.cond (.tuple .none .nil) a b)).precNode = false := rfl

/-- An `emit` target with a call inside is no path. Mutant: `Syn.isPathExpr` holds of every member
access. -/
theorem emit_path (k : SCtx) (a : Syn .expr) (args : Syn .callArgs) (s : String) :
    (Syn.emit (k := k) (.member (.call a args) s) args).precNode = false := rfl

/-- The condition holds inside a conditional's first branch. Mutant: `Syn.all` skips that child. -/
theorem refuse_in_cond_branch : (parseExpr (ascii "a ? -b++ : c")).toOption.isNone = true := by
  decide +kernel

/-- A Yul path is no statement. Mutant: `Syn.isYulCall` holds of paths. -/
theorem refuse_yul_path_statement :
    (parse (ascii "contract C { function f() public { assembly { x } } }")).toOption.isNone =
      true := by decide +kernel

/-! ## Printer -/

/-- An attribute left out of the order is refused. Mutant: `arrange` drops it. -/
theorem arrange_all (s : Slot) (ts : List Tok) : arrange [] [(s, ts)] [] = none := rfl

/-- A user-definable operator's token reads back as that operator. Mutant: `UserOp.toks` prints
`^` as `|`. -/
theorem userOp_toks (o : UserOp) : o.toks.map userOpOf = [some o] := by cases o <;> rfl

/-- An attribute run reads an `attrs` choice only. Mutant: `popAttrs` takes any other as the empty
order. -/
theorem attrs_choice :
    (Syn.fnType .nil none none .nil).toks [.frags [1]] = none := by decide +kernel

/-! ## Rendering -/

/-- A fraction is spelled with a digit before the point. Mutant: `decSpell` pads one zero less. -/
theorem decSpell_leading_zero :
    decSpell 5 1 0 = ascii "0.5" ∧ decSpell 25 3 (-2) = ascii "0.025e-2" := by
  decide +kernel

/-- A rendered backslash is escaped. Mutant: `escapeBytes` leaves it. -/
theorem escape_backslash : lexToks "\"\\\\\"" = some [.str [92]] ∧
    escapeBytes [92] = ascii "\\x5c" := by decide +kernel

/-- A rendered Yul hexadecimal number reads back. Mutant: `Tok.render` without `0x`. -/
theorem yulHex_render :
    classify (.yul 0) (Tok.render (.yulHex 31)) = some (.tok (.yulHex 31)) := by decide +kernel

/-- Every rendered unit reads back. Mutant: `Denom.render` spells `weeks` as `years`. -/
theorem denom_render (d : Denom) :
    classify .sol (Tok.render (.denom d)) = some (.tok (.denom d)) := by
  cases d <;> decide +kernel

/-! ## Check and certificate -/

/-- A token missing at the end of an expression is reported there. Mutant: `parseCat` reports
offset 0. -/
theorem expr_end_position :
    (match parseExpr (ascii "a +") with | .error e => some e.pos | .ok _ => none) = some 3 := by
  decide +kernel

/-- The specification keeps its libraries. Mutant: `FrontendSpec.ofParse` drops them. -/
theorem ofParse_libraries (R : Type) (Rs : Units → R → Prop) (W I : R → Prop)
    (st : R → Roadmap.Frontend.Settings) (lb : R → List (String × String)) :
    (FrontendSpec.ofParse R Rs W I st lb).libraries = lb := rfl

end Solidity.MutationKillsCheckedFrontend

/-- info: 'Solidity.MutationKillsCheckedFrontend.var_reserved' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.var_reserved
/-- info: 'Solidity.MutationKillsCheckedFrontend.yul_booleans' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.yul_booleans
/-- info: 'Solidity.MutationKillsCheckedFrontend.carriage_return_ws' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.carriage_return_ws
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_delete_char' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_delete_char
/-- info: 'Solidity.MutationKillsCheckedFrontend.fixed_signed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.fixed_signed
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_paragraph_separator' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_paragraph_separator
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_open_fsi' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_open_fsi
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_block_comment_override' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_block_comment_override
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_pragma_delete_char' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_pragma_delete_char
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_yul_hex_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_yul_hex_empty
/-- info: 'Solidity.MutationKillsCheckedFrontend.exponent_upper' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.exponent_upper
/-- info: 'Solidity.MutationKillsCheckedFrontend.whitespace_maximal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.whitespace_maximal
/-- info: 'Solidity.MutationKillsCheckedFrontend.noGlue_yulHex' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.noGlue_yulHex
/-- info: 'Solidity.MutationKillsCheckedFrontend.unicode_newline' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.unicode_newline
/-- info: 'Solidity.MutationKillsCheckedFrontend.pragma_block_comment' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.pragma_block_comment
/-- info: 'Solidity.MutationKillsCheckedFrontend.mod_level' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.mod_level
/-- info: 'Solidity.MutationKillsCheckedFrontend.using_bitXor' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.using_bitXor
/-- info: 'Solidity.MutationKillsCheckedFrontend.function_type_attrs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.function_type_attrs
/-- info: 'Solidity.MutationKillsCheckedFrontend.empty_named_args' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.empty_named_args
/-- info: 'Solidity.MutationKillsCheckedFrontend.return_needs_expression' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.return_needs_expression
/-- info: 'Solidity.MutationKillsCheckedFrontend.transient_named_initialized' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.transient_named_initialized
/-- info: 'Solidity.MutationKillsCheckedFrontend.layout_after_bases' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.layout_after_bases
/-- info: 'Solidity.MutationKillsCheckedFrontend.local_location' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.local_location
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_named_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_named_base
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_cond_empty_tuple' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_cond_empty_tuple
/-- info: 'Solidity.MutationKillsCheckedFrontend.emit_path' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.emit_path
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_in_cond_branch' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_in_cond_branch
/-- info: 'Solidity.MutationKillsCheckedFrontend.refuse_yul_path_statement' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.refuse_yul_path_statement
/-- info: 'Solidity.MutationKillsCheckedFrontend.arrange_all' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.arrange_all
/-- info: 'Solidity.MutationKillsCheckedFrontend.userOp_toks' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.userOp_toks
/-- info: 'Solidity.MutationKillsCheckedFrontend.attrs_choice' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.attrs_choice
/-- info: 'Solidity.MutationKillsCheckedFrontend.decSpell_leading_zero' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.decSpell_leading_zero
/-- info: 'Solidity.MutationKillsCheckedFrontend.escape_backslash' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.escape_backslash
/-- info: 'Solidity.MutationKillsCheckedFrontend.yulHex_render' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.yulHex_render
/-- info: 'Solidity.MutationKillsCheckedFrontend.denom_render' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.denom_render
/-- info: 'Solidity.MutationKillsCheckedFrontend.expr_end_position' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.expr_end_position
/-- info: 'Solidity.MutationKillsCheckedFrontend.ofParse_libraries' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsCheckedFrontend.ofParse_libraries
