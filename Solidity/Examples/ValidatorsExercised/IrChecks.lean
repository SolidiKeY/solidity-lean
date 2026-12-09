import Solidity.Correctness.Frontend.ValidatorsExercised.IrChecks

/-!
# Controls for the `IrChecks` conjunct

A small accepted IR object, duplicate-name and lexing refusals, a function
renaming (kept, moved and refused), a data-label lookup, and uses of
`Solidity.Frontend.ValidatorsExercised.irChecks`.
-/
namespace Solidity.Examples.ValidatorsExercised.IrChecks
open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax Solidity.Interfaces.FrontendValidation
open Solidity.Frontend.ValidatorsExercised

/-! An accepted object: one function, one call, one data member. -/
private def okText : String :=
  "object \"C\" { code { let x := f(1) function f(a) -> r { r := add(a, 2) } } data \"d\" hex\"00ff\" }"

private def okRoot? : Option (Object Code) := (parse okText).toOption.map (·.parts.root)

#guard okRoot?.isSome
#guard okRoot?.map objectWf == some true
#guard okRoot?.map objectToks == lex okText
#guard okRoot?.map (parsesTo okText) == some true
#guard okRoot?.map (parsesTo "object \"D\" { code { } }") == some false

/-! Duplicate names: functions, one `let`, object members (with an accepted twin);
a second `let` of a visible name is refused as shadowing. -/
private def refusal (text : String) : String :=
  match parse text with | .ok _ => "" | .error e => e

#guard refusal dupText == "tree violates scoping or static rules"
#guard refusal dupNestedText == "tree violates scoping or static rules"
#guard (refusal "object \"C\" { code { let x, x } }").startsWith "duplicate names in "
#guard (refusal "object \"C\" { code { let x let x } }").startsWith "shadowing or reserved name in "
#guard refusal "object \"C\" { code { } data \"d\" hex\"00\" data \"d\" hex\"01\" }" ==
  "tree violates scoping or static rules"
#guard refusal "object \"C\" { code { } data \"d\" hex\"00\" data \"e\" hex\"01\" }" == ""

/-! Lexing refusals: a stray character, an unterminated string, odd hex data. -/
#guard (lex "object \"C\" { code { } }").isSome
#guard refusal "object \"C\" { code { # } }" == "lexical error"
#guard refusal "object \"C { code { } }" == "lexical error"
#guard refusal "object \"C\" { code { } data \"d\" hex\"0\" }" == "lexical error"

/-! A text that lexes but has tokens after the root object is refused by the parser. -/
#guard (lex "object \"C\" { code { } } }").isSome
#guard refusal "object \"C\" { code { } } }" == "trailing tokens after the root object"

/-! A renaming of the one visible function `f`: a block calling it, moved to a
table where `f` sits second, kept in place, and refused when `f` has no image. -/
private def f : FnSig := ⟨"f", [], []⟩
private def g : FnSig := ⟨"g", [], []⟩

private def caller : Block [f] ⟨false, false⟩ [] :=
  .mk [] .nil (.stmt (.discard (.call .here .nil)) .nil)

private def moved : Ren [f] [g, f] := Ren.cons (some (.there .here)) Ren.nil
private def kept : Ren [f] [f] := Ren.cons (some .here) Ren.nil
private def dropped : Ren [f] [g] := Ren.cons none Ren.nil

#guard caller.toks == [.lbrace, .ident "f", .lparen, .rparen, .rbrace]
#guard (caller.ren moved).map Block.toks == some caller.toks
#guard (caller.ren kept).map Block.toks == some caller.toks
#guard (caller.ren dropped).isNone

/-- A block that calls nothing outside itself survives even the map that drops `f`. -/
private def closed : Block [f] ⟨false, false⟩ [] :=
  .mk [g] (.cons (.mk [] .nil .nil) .nil)
    (.stmt (.discard (.call .here .nil)) (.fn ⟨0, by decide⟩ .nil))

#guard (closed.ren dropped).map Block.toks == some closed.toks

/-! Data labels: the first listed entry of a label is returned; a missing label is not invented. -/
private def artifact : List DataByte := [1, 2, 3, 4, 5]
private def head : DataRef artifact := ⟨0, 2, by decide⟩
private def tail : DataRef artifact := ⟨2, 3, by decide⟩
private def entries : List (String × DataRef artifact) := [("a", head), ("b", tail), ("a", tail)]

#guard (selectData "a" entries).map (·.ref.bytes) == some [1, 2]
#guard (selectData "b" entries).map (·.ref.bytes) == some [3, 4, 5]
#guard (selectData "c" entries).isNone

/-! Uses of the theorem. -/
example (text : String) (p : Parsed text) (h : parse text = .ok p) :
    lex text = some (objectToks p.parts.root) := ((irChecks text).2.1 p h).1

example (text : String) (root : Object Code) (h : parsesTo text root = true) :
    ∃ p, parse text = .ok p ∧ p.parts.root = root := (irChecks text).1 root h

example (b' : Block [g, f] ⟨false, false⟩ []) (h : caller.ren moved = some b') :
    caller.toks = b'.toks := (irChecks "").2.2.1 _ _ _ _ moved caller b' h

example (selected : DataSelection entries "b") (h : selectData "b" entries = some selected) :
    selected.ref.bytes.length = selected.ref.size.val :=
  ((irChecks "").2.2.2 artifact entries "b" selected h).2

end Solidity.Examples.ValidatorsExercised.IrChecks
