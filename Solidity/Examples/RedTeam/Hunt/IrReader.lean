import Solidity.Yul.StatefulImport
import Lean.Util.CollectAxioms

/-!
# IR reader hunt: solc's Yul text through `SolcValidation.IrSyntax.parse`

**Result.** No text was found that the reader accepts and reads as another program than solc does,
beside the known one of `Backend/YulCommentCarriageReturn.lean` (a line comment ends at a line feed
only). Six kinds of text are accepted although solc 0.8.38 refuses them (`Accepted`, items A to F).
solc refuses them as input, so they matter for hand-written or altered text. No theorem is false.

**Outside source.** `docs/yul.rst` of solc 0.8.38 (quoted by section below) and
`solc --strict-assembly --evm-version osaka --bin -` of build `0.8.38+commit.1835d247`, run on the
texts of this file. The words in `literals_read` are the ones solc pushes.

**Claim.** `Solidity/SolcValidation/IrParse.lean`: `objectWf` "checks what solc's analyzer requires
beyond the grammar", and "no declaration reuses a visible variable, function or reserved name".

## Accepted, but refused by solc

* **A. A name of an enclosing block, declared again in a function** (`outer_names`).
  Scoping Rules: "you cannot declare an identifier at a point where another identifier with the same
  name is also visible, even if it is not possible to reference it because it was declared outside
  the current function." solc: "Variable name x already taken in this scope." Culprit: `Bodies.wf`
  checks the parameters against no variable (`declOk G []`), and the body only against them.
* **B. Reserved names** (`reserved_names`). Section `verbatim`: "all identifiers starting with the
  string `verbatim` are reserved", and `verbatim_1i_1o` is a builtin that the text defines again.
  solc also reserves `jump`, `jumpi`, `jumpdest`, `pushN`, `dupN`, `swapN` and `difficulty`.
  Culprit: `reserved` knows `lookupBuiltin`, `objectNames` and `keywords` only.
* **C. Ill-formed identifiers** (`bad_identifiers`). solc: `a.` "ends with a dot", `a..b`
  "contains consecutive dots", and `hex` starts a hex literal, so it names nothing. The grammar
  line `Identifier = [a-zA-Z_$] [a-zA-Z_$0-9.]*` does not exclude the dots. Culprit: `isIdChar`.
* **D. The escapes `\b`, `\f` and `\v`** (`old_escapes`). Section Literals names the hex and Unicode
  escapes; solc: "Invalid escape sequence." Culprit: `escapeByte`. The specification
  `Interfaces.FrontendValidation.DecodedBytes` of the goal `frontendValidatorsExercised` lists the
  three escapes too, so a repair changes that statement.
* **E. Names of objects and data, and labels** (`object_names`, `bad_labels`). An ill-formed
  escape, a raw carriage return and a non-ASCII character are no `StringLiteral` for
  solc; an empty name and the name of the containing object are refused by its object parser.
  Culprits: `lexString` keeps the text undecoded, `parseCall` never decodes a label, and `objectWf` compares the members with each other only.
* **F. Other line ends in a line comment** (`comment_line_ends`). For solc the comment also ends at
  a vertical tab, a form feed, U+0085, U+2028 and U+2029, and that character is then an "Illegal
  token". The reader drops the text up to the next line feed. Culprit: `dropLine`, as for the
  carriage return; the known finding names these characters in its fix, without a witness.

**Suggested fix.** At `Items.fn` check every name the function declares against the variables
visible there (not all of the block's: see `disjoint_names_read`); add the names of B and `hex` to
`reserved` and the two dot rules to `declOk`; drop the three escapes; require that a name or label
decodes, and in `objectWf` that a name is not empty and differs from its container's; end the line
comment as the known finding suggests.

`Yul.StatefulImport.parse`, the reader for texts to be run (it does not run them), refuses texts of the kinds of A, C and D, the
opcode names of B and labels as in E, some of them shorter or split variants of the texts proved
about below; it accepts the `verbatim` names, the names of E and the comments of
F (the `#guard`s at the end).

## Documented limits, not findings

Comments are dropped unread, so an ill-formed `@use-src` or an unbalanced direction override, which
solc refuses, is accepted (`comments_unread`). Labels are compared by their raw text and looked up
at evaluation, so `"A"` beside `"\x41"` and an unknown label are accepted (`labels_raw`). Not
documented: solc refuses very deep nesting ("Maximum recursion depth reached"), the reader does not.

Refused although solc accepts them (`refused_only`): string data and single quotes, both documented;
not documented are an escaped line end in a string, `_` or single quotes in a hex literal, a hex
literal as a label, and calls of `verbatim`. The header of `IrParse.lean` says that solc accepts `_`
in numbers and unescaped non-ASCII characters in strings; solc 0.8.38 refuses both in Yul.
-/

namespace Solidity.HuntIrReader

open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax

def accepts (text : String) : Bool := (parse text).toOption.isSome

/-- The object `t` with the given code. -/
def code (body : String) : String := "object \"t\" { code { " ++ body ++ " } }"

def allAccepted (bodies : List String) : Bool := bodies.all fun b => accepts (code b)
def allRefused (bodies : List String) : Bool := bodies.all fun b => !accepts (code b)

/-- The word of a text that is one literal. -/
def literal (text : String) : Option Nat :=
  match lex text with
  | some [t] => (litTok? t).bind fun l => l.decode.map Fin.val
  | _ => none

/-- Both texts are accepted and have the same tokens, which the tree of either prints
(`Parsed.sound`). -/
def sameReading (a b : String) : Bool :=
  accepts (code a) && accepts (code b) && lex (code a) == lex (code b)

/-! ## 1. Comments and strings

"Yul parses comments, literals and identifiers in the same way as Solidity": a delimiter inside a
string is text, a quote or an opening delimiter inside a comment is skipped, comments do not
nest. -/

/-- Each text with comments reads as the text without them. -/
theorem comments_read :
    sameReading "/* \" */ sstore(0,1) // \"\n sstore(1,2)" "sstore(0,1) sstore(1,2)" = true ∧
    sameReading "/*/ sstore(0,1) /*/ sstore(1,2)" "sstore(1,2)" = true ∧
    sameReading "/**/ sstore(0,1) /***/ sstore(1,2)" "sstore(0,1) sstore(1,2)" = true ∧
    sameReading "// /*\n sstore(0,1) /* // */ sstore(1,2)" "sstore(0,1) sstore(1,2)" = true := by
  decide +kernel

/-- Delimiters inside a string are its bytes. -/
theorem strings_read :
    lex "\"//\" \"/*\" \"*/\" \"a\\\"//b\"" =
      some [.str "//", .str "/*", .str "*/", .str "a\\\"//b"] ∧
    literal "\"a\\\"//b\"" = some (0x61222f2f62 * 256 ^ 27) := by decide +kernel

/-- A comment does not nest, and an open comment or string is refused. -/
theorem comments_refused :
    allRefused ["/* /* */ sstore(0,1) */", "/* sstore(0,1)", "sstore(0,\"a)", "sstore(0,\"a\nb\")"]
      = true := by decide +kernel

/-! ## 2. String and hex literals

"The byte sequence must not exceed 32 bytes" and is "left-aligned"; `\xNN` is one byte, `\uNNNN` the
UTF-8 bytes of the code point; a hex literal is `([0-9a-fA-F]{2})*`. -/

/-- A hex literal of more than 32 bytes has no word. -/
theorem long_hex {bytes : List (Fin 256)} (h : 32 < bytes.length) :
    (LitTok.hex bytes).decode = none := by
  simp only [LitTok.decode, stringWord, Nat.not_le.mpr h, if_false]

/-- Nor has a string whose decoded bytes are more than 32. -/
theorem long_string {raw : String} {bytes : List (Fin 256)}
    (hb : decodeString raw.toList = some bytes) (h : 32 < bytes.length) :
    (LitTok.str raw).decode = none := by
  simp only [LitTok.decode, hb, Option.bind_eq_bind, Option.bind_some, stringWord,
    Nat.not_le.mpr h, if_false]

/-- `n` copies of `s`. -/
def times (n : Nat) (s : String) : String := String.join (List.replicate n s)

/-- The words are the ones solc pushes. -/
theorem literals_read :
    literal "\"\\n\\r\\t\\\\\\\"\\'\"" = some (0x0a0d095c2227 * 256 ^ 26) ∧
    literal "\"\\u0041\\u00e9\\u20ac\\ud800\"" = some (0x41c3a9e282aceda080 * 256 ^ 23) ∧
    literal "\"\"" = some 0 ∧ literal "hex\"\"" = some 0 ∧
    literal ("\"" ++ times 32 "\\x61" ++ "\"") = literal ("\"" ++ times 32 "a" ++ "\"") ∧
    literal ("hex\"" ++ times 32 "61" ++ "\"") = literal ("\"" ++ times 32 "a" ++ "\"") ∧
    literal ("\"" ++ times 32 "a" ++ "\"") =
      some 0x6161616161616161616161616161616161616161616161616161616161616161 := by
  decide +kernel

/-- 33 bytes (plain, escaped, hex), an odd number of digits, ill-formed escapes, a raw carriage
return, a tab, a non-ASCII character. -/
theorem literals_refused :
    allRefused ["sstore(0,\"" ++ times 33 "a" ++ "\")", "sstore(0,\"" ++ times 33 "\\x61" ++ "\")",
      "sstore(0,hex\"" ++ times 33 "61" ++ "\")", "sstore(0,hex\"123\")", "sstore(0,\"\\q\")",
      "sstore(0,\"\\x4\")", "sstore(0,\"\\u004\")", "sstore(0,\"a\rb\")", "sstore(0,\"\t\")",
      "sstore(0,\"é\")"] = true := by decide +kernel

/-! ## 3. Number literals

"Decimal or hexadecimal constants must be less than `2**256`." The grammar line
`DecimalNumber = [0-9]+` allows leading zeros, but solc refuses them ("Octal numbers not allowed"),
as the reader does; zeros after `0x` are allowed by both. -/

/-- A number out of range has no word, however it is spelled. -/
theorem large_number {n : Nat} (h : 2 ^ 256 ≤ n) : (LitTok.num n).decode = none := by
  simp only [LitTok.decode, Nat.not_lt.mpr h, dite_false]

theorem numbers_read :
    literal ("0x" ++ times 70 "0" ++ "7") = some 7 ∧
    literal ("0x" ++ times 64 "f") = some (2 ^ 256 - 1) ∧
    literal "115792089237316195423570985008687907853269984665640564039457584007913129639935" =
      some (2 ^ 256 - 1) := by decide +kernel

theorem numbers_refused :
    allRefused
      ["sstore(0,115792089237316195423570985008687907853269984665640564039457584007913129639936)",
       "sstore(0,0x1" ++ times 64 "0" ++ ")", "sstore(0,007)", "sstore(0,00)", "sstore(0,0x)",
       "sstore(0,0X1)", "sstore(0,1e3)", "sstore(0,1.5)", "sstore(0,1a)"] = true := by
  decide +kernel

/-! ## 4. Shadowing

"Shadowing is disallowed", see A and B above for what is missed. -/

/-- A variable, function, parameter or return named like a visible variable or function of the same
function body, like a builtin, like an object operation or like a keyword; then two uses of a
variable that is not visible. -/
theorem shadowing_refused :
    allRefused ["let x := 1 { let x := 2 }", "function f() {} let f := 1",
      "function f() { let f := 1 }", "let f := 1 { function f() {} }", "let add := 1",
      "function mload(a) -> r { r := 7 }", "function datasize(a) -> r { r := 7 }",
      "function memoryguard(a) -> r { r := 7 }", "function f(a,a) {}", "function f(a) -> a {}",
      "function f() {} function f() {}", "function f() { function f() {} }", "let let := 1",
      "for { let i := 0 } i { let i := 1 } { }", "let x := x",
      "let x := 1 function f() { sstore(0,x) }"] = true := by decide +kernel

/-- Names that are not visible to each other may be equal; solc accepts these too. -/
theorem disjoint_names_read :
    allAccepted ["{ function f() {} } { function f() {} }", "{ let x := 1 } let x := 2",
      "function f(x) { sstore(0,x) } let x := 1 f(2)"] = true := by decide +kernel

/-! ## 5. Switches

"Switches must have at least one case (including the default case). All case values need to have the
same type and distinct values." -/

/-- A switch with neither a case nor a default is ill-formed, in any context. -/
theorem empty_switch {F c L} (init : Bool) (e : Expr F L 1) :
    (IrSyntax.Stmt.switch e .nil : IrSyntax.Stmt F c L).wf init = false := by
  simp only [Stmt.wf, Cases.nonempty, Bool.and_false, Bool.false_and]

theorem nodup_of_words : ∀ {ws : List Word}, nodupWords ws = true → ws.Nodup
  | [], _ => .nil
  | w :: ws, h => by
    simp only [nodupWords, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_words h.2⟩

/-- The case values of a well-formed switch are distinct words, however they are spelled. -/
theorem switch_distinct {F c L} {init : Bool} {e : Expr F L 1} {cs : Cases F c L}
    (h : (IrSyntax.Stmt.switch e cs).wf init = true) : cs.values.Nodup := by
  simp only [Stmt.wf, Bool.and_eq_true] at h
  exact nodup_of_words h.1.2

theorem switch_default_distinct {F c L} {init : Bool} {e : Expr F L 1} {cs : Cases F c L}
    {b : Block F c L} (h : (IrSyntax.Stmt.switchDefault e cs b).wf init = true) :
    cs.values.Nodup := by
  simp only [Stmt.wf, Bool.and_eq_true] at h
  exact nodup_of_words h.1.1.2

theorem switches_refused :
    allRefused ["switch 1", "switch 1 sstore(0,1)", "switch 1 case 1 { } case 0x01 { }",
      "switch 1 case 1 { } case true { }", "switch 1 case 1 { } case 1 { } default { }",
      "switch 1 case \"a\" { } case 0x61" ++ times 62 "0" ++ " { }",
      "switch 1 default { } case 1 { }", "switch 1 default { } default { }",
      "let x switch 1 case x { }"] = true := by decide +kernel

/-- A default alone is a switch. solc also accepts a default beside `true` and `false`. -/
theorem switches_read :
    allAccepted ["switch 1 default { sstore(0,1) }",
      "switch true case true { } case false { } default { }"] = true := by decide +kernel

/-! ## 6. `break`, `continue`, `leave`

They "can only be used inside the body of a for-loop", counted for the innermost loop of the same
function, and "inside a function". The tree has no such statement elsewhere (`Stmt.break_`,
`Stmt.leave`); these texts check the parser. -/

theorem jumps_refused :
    allRefused ["break", "continue", "leave", "for { break } 1 { } { }", "for { } 1 { break } { }",
      "for { } 1 { continue } { }", "for { } 1 { if 1 { break } } { }",
      "for { } 1 { } { function f() { break } }", "for { } 1 { } { for { } 1 { break } { } }",
      "for { } 1 { } { leave }", "for { function f() {} } 1 { } { }",
      "for { { function f() {} } } 1 { } { }"] = true := by decide +kernel

/-- The first text is the example of `yul.rst` with `1` for `true`. -/
theorem jumps_read :
    allAccepted ["for {} 1 { for {} 1 {} { break } } { }", "for { for {} 1 {} { break } } 1 {} { }",
      "function f() { for { leave } 1 { leave } { leave } }", "for {} 1 {} { if 1 { continue } }",
      "for { for {} 1 {} { function f() {} } } 1 {} { }"] = true := by decide +kernel

/-! ## 7. Text after the last object

`Object = 'object' StringLiteral '{' Code ( Object | Data )* '}'`, then the end of the source.
In general, the tokens of an accepted text are exactly those of its root object (`Parsed.sound`). -/

theorem trailing_refused :
    [" }", " x", " \"\"", " #", " /* x", " " ++ code ""].all
      (fun rest => !accepts (code "" ++ rest)) = true ∧
    ["object \"t\" { code { } x }", "object \"t\" { code { }", "object \"t\" { code { } code { } }",
      "object \"t\" { data \"a\" hex\"\" code { } }"].all (fun t => !accepts t) = true := by
  decide +kernel

/-- Comments and white space may follow. -/
theorem trailing_comments_read :
    [" // x", " /* } */ \n"].all (fun rest => accepts (code "" ++ rest)) = true := by
  decide +kernel

/-! ## Accepted, but refused by solc -/

namespace Accepted

/-- A: a parameter, a return, a local and a function named like a variable of the outer block. -/
theorem outer_names :
    allAccepted ["let x := 1 function f(x) { sstore(0,x) } f(2)",
      "let x := 1 function f() -> x { }",
      "let x := 1 function f() { let x := 2 sstore(0,x) } f()",
      "let x := 1 function f() { function x() {} x() } f()"] = true := by decide +kernel

/-- B. -/
theorem reserved_names :
    allAccepted ["function verbatim_1i_1o(a) -> r { r := 7 }", "let verbatim := 1",
      "let jump := 1", "let jumpi := 1", "let jumpdest := 1", "let push1 := 1", "let dup1 := 1",
      "let swap1 := 1", "let difficulty := 1"] = true := by decide +kernel

/-- C. -/
theorem bad_identifiers :
    allAccepted ["let a. := 1 sstore(0,a.)", "let a..b := 1", "let hex := 1 sstore(0,hex)"]
      = true := by decide +kernel

/-- D, with the word the reader gives them. -/
theorem old_escapes :
    accepts (code "sstore(0,\"\\b\\f\\v\")") = true ∧
    literal "\"\\b\\f\\v\"" = some (0x080c0b * 256 ^ 29) := by decide +kernel

/-- E: `\q`, a raw carriage return, `é`, no name, the container's name; the last two
for a data item. -/
def names : List String :=
  ["object \"\\q\" { code { } }", "object \"a\rb\" { code { } }", "object \"é\" { code { } }",
   "object \"\" { code { } }", "object \"t\" { code { } object \"t\" { code { } } }",
   "object \"t\" { code { } data \"\" hex\"\" }", "object \"t\" { code { } data \"t\" hex\"\" }"]

theorem object_names : names.all accepts = true := by decide +kernel

theorem bad_labels :
    allAccepted ["sstore(0,datasize(\"\\q\"))", "sstore(0,linkersymbol(\"\\q\"))"] = true := by
  decide +kernel

/-- F: the comment hides the `sstore`; the last text has a comment after the object. -/
def comments : List String :=
  ["\x0b", "\x0c", "\u0085", "\u2028", "\u2029"].map
    (fun c => code ("// a" ++ c ++ " sstore(0,1)\n")) ++ [code "" ++ " // \x0c x"]

theorem comment_line_ends :
    comments.all accepts = true ∧ comments.all (fun t => lex t == lex (code "")) = true := by
  decide +kernel

end Accepted

/-! ## Documented limits -/

theorem comments_unread :
    allAccepted ["/* \u202e */ sstore(0,1)"] = true ∧
    accepts ("/// @use-src x\n" ++ code "sstore(0,1)") = true := by decide +kernel

theorem labels_raw :
    accepts "object \"t\" { code { } data \"A\" hex\"01\" data \"\\x41\" hex\"02\" }" = true ∧
    accepts (code "sstore(0,datasize(\"zz\"))") = true := by decide +kernel

theorem refused_only :
    accepts "object \"t\" { code { } data \"a\" \"xy\" }" = false ∧
    allRefused ["sstore(0,\"a\\\nb\")", "sstore(0,'a')", "sstore(0,hex\"12_34\")",
      "sstore(0,hex'00')",
      "sstore(0,datasize(hex\"74\"))", "pop(verbatim_0i_1o(hex\"00\"))"] = true := by decide +kernel

/-! ## The reader for texts to be run -/

def imports (text : String) : Bool := (Yul.StatefulImport.parse text []).toOption.isSome

-- Compiled checks of what the header says of `Yul.StatefulImport.parse`.
#guard Accepted.names.all imports
#guard Accepted.comments.all imports
#guard imports (code "function verbatim_1i_1o(a) -> r { r := 7 } sstore(0,verbatim_1i_1o(0))")
#guard imports (code "let verbatim := 1")
#guard ["let x := 1 function f(x) { }", "let x := 1 function f() -> x { }",
  "let x := 1 function f() { let x := 2 }", "let x := 1 function f() { function x() {} }",
  "let jump := 1", "let jumpi := 1", "let jumpdest := 1", "let push1 := 1", "let dup1 := 1",
  "let swap1 := 1", "let difficulty := 1", "let a. := 1", "let a..b := 1", "let hex := 1",
  "sstore(0,datasize(\"\\q\"))", "sstore(0,linkersymbol(\"\\q\"))", "sstore(0,\"\\b\")",
  "sstore(0,\"\\f\")", "sstore(0,\"\\v\")"].all fun b => !imports (code b)

open Lean Elab Command in
run_elab do
  for target in [``comments_read, ``strings_read, ``comments_refused, ``long_hex, ``long_string,
      ``literals_read, ``literals_refused, ``large_number, ``numbers_read, ``numbers_refused,
      ``shadowing_refused, ``disjoint_names_read, ``empty_switch, ``nodup_of_words,
      ``switch_distinct, ``switch_default_distinct, ``switches_refused, ``switches_read,
      ``jumps_refused, ``jumps_read, ``trailing_refused, ``trailing_comments_read,
      ``Accepted.outer_names, ``Accepted.reserved_names, ``Accepted.bad_identifiers,
      ``Accepted.old_escapes, ``Accepted.object_names, ``Accepted.bad_labels,
      ``Accepted.comment_line_ends, ``comments_unread, ``labels_raw,
      ``refused_only] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntIrReader
