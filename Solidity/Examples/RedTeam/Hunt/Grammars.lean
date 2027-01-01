import Solidity.Frontend.Checked.Certificate
import Solidity.Frontend.Checked.TypeExampleCore
import Solidity.Frontend.StatementGrammarH28.NearestElse
import Solidity.Source.Unique

/-!
# Grammar hunt: literals, types and statements

Rules are those of solc 0.8.38's `docs/grammar/SolidityLexer.g4` and `SolidityParser.g4`; every
verdict of solc below is from a run of solc 0.8.38. `parse` is `Frontend/Checked/Check.lean`; "no
type" means that no rule of `Solidity/Source/Typing.lean` or `ExpressionTyping.lean` applies.

## Defects

1. **One text, two certified trees** (`TwoTrees`). `functionTypeName` and
   `stateVariableDeclaration` both take a visibility, so `function () internal x;` has two readings.
   `Syn.precNode` (`Solidity/Frontend/Checked/Prec.lean:108`) says nothing about them, so
   `UnitParses` holds of both trees and is not functional, which `Certificate.lean:23` leaves open.
   solc gives the visibility to the type, and so does the parser (`Parser.lean:20`); the certificate
   does not say so. *Fix:* refuse the variable's reading where the function type has neither a
   visibility nor `returns` and the variable's first attribute is its visibility. That needs the
   layout: solc gives the visibility to the variable in `function () immutable internal x = g;`,
   `function () returns (uint) internal x;` and `function () external public x;`.
2. **Oversized exponents** (`Oversized`, repaired at scan). `DecimalNumber` has no bound, but
   the checked scanner now refuses `1e1234 / 1e1234` before Source typing. The examples distinguish
   this refusal from admitted neighboring literals and from the behavior of constructed Source trees.
3. **Function types solc refuses** (`FunctionTypes`). `functionTypeName` admits a named result,
   `public` and `private`, and `payable` without `external`; solc rejects each. `Syn.tys`
   (`Solidity/Source/ExpressionTyping.lean:55`) drops the names and reads every visibility but
   `external` as internal, so a declaration is well typed. *Fix:* refuse them in the
   `.fnType` case only: named parameters, and named results of functions, are legal.
4. **Fractional underscore** (`FractionUnderscore`, repaired at scan). The checked scanner
   refuses `1._5` and `try 5._f()` before parsing. Whitespace, hexadecimal, exponent and
   fractional neighbors retain their member-access readings.
5. **Refused by solc's analysis, accepted by `parse`**, all within the published grammar and all
   contained, since typing refuses them: a declaration as a branch or loop body
   (`BranchDeclaration`), a unit after a hexadecimal number (`HexUnit`), and an address-like literal
   with 39 or 41 digits or a wrong checksum (`AddressLike`).

## Attacks refuted

An underscore leaves the checksum verdict of the address tried, spelled rightly and wrongly
(`AddressLike.underscore_checksum`); the outer reading of a dangling `else`, also through a `while`,
never passes `Syn.prec` (`DanglingElse`); the other texts tried are refused, or read as the tree
given (`Texts`).
-/

namespace Solidity.HuntGrammars

open Solidity.Source Solidity.Frontend.Checked

/-- The checked parser accepts `s` as a source unit without an excluded feature. -/
def accepts (s : String) : Bool := (parseInProfile (ascii s)).isOk

/-- The checked parser accepts `s` as an expression, or as the statements of a function body. -/
def isExpr (s : String) : Bool := (parseExpr (ascii s)).isOk
def isBody (s : String) : Bool :=
  (parseCat (fun n => block n .body) (ascii ("{" ++ s ++ "}"))).isOk

/-! `stateVariableDeclaration: type=typeName ({!$visibilitySet}? Internal | …)* name=identifier …;` and
`functionTypeName: Function LParen parameterList? RParen ({!$visibilitySet}? visibility | …)* …;`. -/
namespace TwoTrees

/-- `function () v x;` with the visibility read into the function type, as solc does. -/
def onType (v : Visibility) (x : String) : Syn (.part false) :=
  .stateVar (.fnType .nil (some v) none .nil) none none none false x .none

/-- The same text with the visibility read as the variable's. -/
def onVariable (v : StateVis) (x : String) : Syn (.part false) :=
  .stateVar (.fnType .nil none none .nil) (some v) none none false x .none

def unitOf (p : Syn (.part false)) : Syn .unit :=
  .unit (.cons (.contract false "C" .none .nil (.cons p .nil)) .nil)

def src : String := "contract C { function () internal x; }"

/-- Both trees carry the parse certificate of one text. -/
theorem both_parse :
    UnitParses (ascii src) (unitOf (onType .internal "x")) ∧
    UnitParses (ascii src) (unitOf (onVariable .internal "x")) :=
  ⟨(checkUnit_sound (u := ⟨"C.sol", ascii src⟩) (p := ("C.sol", unitOf (onType .internal "x")))
      (L := [.attrs [], .attrs [.vis]]) (by decide +kernel)).2,
   (checkUnit_sound (u := ⟨"C.sol", ascii src⟩) (p := ("C.sol", unitOf (onVariable .internal "x")))
      (L := [.attrs [.vis], .attrs []]) (by decide +kernel)).2⟩

theorem trees_differ (v : Visibility) (w : StateVis) (x y : String) :
    unitOf (onType v x) ≠ unitOf (onVariable w y) := by
  intro h
  simp only [unitOf, onType, onVariable] at h
  cases h

/-- **Defect.** The parse relation is not functional: a text does not fix its certified tree. -/
theorem parses_not_functional :
    ¬ ∀ (s : Bytes) (t u : Syn .unit), UnitParses s t → UnitParses s u → t = u := fun h =>
  trees_differ .internal .internal "x" "x" (h _ _ _ both_parse.1 both_parse.2)

/-- `private` and `public` are ambiguous in the same way; solc then rejects both on the type. -/
theorem others_parse :
    (UnitParses (ascii "contract C { function () private x; }") (unitOf (onType .priv "x")) ∧
      UnitParses (ascii "contract C { function () private x; }") (unitOf (onVariable .priv "x"))) ∧
    UnitParses (ascii "contract C { function () public x; }") (unitOf (onType .pub "x")) ∧
      UnitParses (ascii "contract C { function () public x; }") (unitOf (onVariable .pub "x")) :=
  ⟨⟨(checkUnit_sound (u := ⟨"C.sol", ascii "contract C { function () private x; }"⟩)
      (p := ("C.sol", unitOf (onType .priv "x")))
      (L := [.attrs [], .attrs [.vis]]) (by decide +kernel)).2,
    (checkUnit_sound (u := ⟨"C.sol", ascii "contract C { function () private x; }"⟩)
      (p := ("C.sol", unitOf (onVariable .priv "x")))
      (L := [.attrs [.vis], .attrs []]) (by decide +kernel)).2⟩,
    (checkUnit_sound (u := ⟨"C.sol", ascii "contract C { function () public x; }"⟩)
      (p := ("C.sol", unitOf (onType .pub "x")))
      (L := [.attrs [], .attrs [.vis]]) (by decide +kernel)).2,
    (checkUnit_sound (u := ⟨"C.sol", ascii "contract C { function () public x; }"⟩)
      (p := ("C.sol", unitOf (onVariable .pub "x")))
      (L := [.attrs [.vis], .attrs []]) (by decide +kernel)).2⟩

/-- The parser itself takes solc's reading. -/
theorem parser_choice :
    parsesTo sourceUnit src (unitOf (onType .internal "x")) = true := by decide +kernel

end TwoTrees

/-- `uint256`. -/
def word : Syn .typeName := .elem (.int false 256 (by decide))

/-! `DecimalNumber: (DecimalDigits | (DecimalDigits? '.' DecimalDigits)) ([eE] '-'? DecimalDigits)?;`. -/
namespace Oversized

def quotient (e : Int) : Syn .expr :=
  .mulDivMod .div (.lit (.num (.dec 1 0 e))) (.lit (.num (.dec 1 0 e)))

/-- Exponent precision is checked on each token before the surrounding
    expression can cancel it. A large mantissa component can also cross the limit
    with an exponent whose magnitude fits on its own. -/
theorem scanner_refuses :
    ["1e1234 / 1e1234", "1e-1234 / 1e-1234", "2e1233", "0.1e-1233",
      "1e1234 ether", "1e02322", "1e-02322"].all
      (fun text => match lex (ascii text) with
        | .error e => e.pos == 0 && e.msg == "decimal exponent exceeds literal precision"
        | .ok _ => false) = true := by decide +kernel

theorem parser_refuses :
    isExpr "1e1234 / 1e1234" = false ∧ isExpr "1e-1234 / 1e-1234" = false := by
  decide +kernel

/-- Digits 8 and 9 are invalid after a leading zero in the exponent of a
    nonzero literal, even when the magnitude would fit the precision limit. -/
theorem malformed_octal_exponents_refused :
    ["1e0199 / 1e0199", "1e08", "1E-0199", "1e0_8"].all
      (fun text => match lex (ascii text) with
        | .error e => e.pos == 0 && e.msg == "malformed number"
        | .ok _ => false) = true := by decide +kernel

/-- Both signs at the boundary, a mantissa that reduces to one, and zero with
    a large exponent remain admissible, as do the leading-zero exponent neighbors. -/
theorem neighbors_parse :
    ["1e1233 / 1e1233", "1e-1233 / 1e-1233", "1.0e1233", "1.0e-1233",
      "0.2e1233", "2e-1233", "1e0_1234", "1e-01234", "1e02321", "1e-02321",
      "0e1234", "0e-4294967296", "0e0199", "0.0E-0199"].all isExpr = true := by decide +kernel

/-- Checked tokens preserve the distinction between octal and decimal
    exponent spellings. -/
theorem exponent_tokens :
    [(("1e012", 10) : String × Int), ("1e12", 12), ("1E-0_12", -10)].all
      (fun (text, exponent) => (tokens (ascii text)).toOption.map
        (·.map Located.tok) == some [.num (.dec 1 0 exponent)]) = true := by
  decide +kernel

/-- The parser and Source constant folding observe the scanner's emitted exponent. -/
theorem octal_quotients_fold :
    ["1e01240 / 1e01237", "1e0_1240 / 1e0_1237", "1e-01237 / 1e-01240"].all
      (fun text => (parseExpr (ascii text)).toOption.bind Syn.const == some (Q.ofInt 10)) =
    true := by decide +kernel

/-- The precision check applies to exponent scaling, so the expanded spelling
    of 10^1234 still scans as a number. -/
theorem expanded_scans :
    (lex (49 :: List.replicate 1234 48)).isOk = true := by
  decide +kernel

theorem folds : (quotient 1234).const = some (Q.ofInt 1) ∧
    (quotient (-1234)).const = some (Q.ofInt 1) := by decide +kernel

/-- The manually constructed declaration tree is well typed in every context
    for either oversized exponent. The checked scanner refuses its spelling. -/
theorem well_typed (C : Ctx) (L : List (String × STy)) (e : Int) (he : e = 1234 ∨ e = -1234) :
    StmtOK (k := .body) C L (.simpleStmt (.declVar (.varDecl word none "x") (.some (quotient e))))
      (("x", .int IntTy.u256) :: L) := by
  have h : (quotient e).const = some (Q.ofInt 1) := by
    rcases he with rfl | rfl
    · exact folds.1
    · exact folds.2
  exact ⟨.declInit rfl rfl (.const h rfl rfl) rfl⟩

/-- Source constant folding accepts a constructed decimal literal at every exponent. -/
theorem unbounded (m f : Nat) (e : Int) :
    (Syn.lit (.num (.dec m f e)) : Syn .expr).const = some (NumLit.dec m f e).value := rfl

end Oversized

/-! `functionTypeName: Function LParen … RParen ({…}? visibility | {…}? stateMutability)*
(Returns LParen returnParameters=parameterList RParen)?;`. -/
namespace FunctionTypes

/-- `function () v m returns (uint r)`. -/
def fnTy (v : Option Visibility) (m : Option Source.Mutability) (r : Option String) : Syn .typeName :=
  .fnType .nil v m (.cons (.param word none r) .nil)

theorem parsed :
    parsesTo typeName "function () returns (uint r)" (fnTy none none (some "r")) = true ∧
    parsesTo typeName "function () public returns (uint)" (fnTy (some .pub) none none) = true ∧
    parsesTo typeName "function () private returns (uint)" (fnTy (some .priv) none none) = true ∧
    parsesTo typeName "function () internal payable returns (uint)"
      (fnTy (some .internal) (some Source.Mutability.payable) none) = true := by decide +kernel

/-- **Defect.** Each is the type of a well-typed local declaration, whatever its visibility,
mutability and result name. -/
theorem well_typed (C : Ctx) (L : List (String × STy)) (v : Option Visibility)
    (m : Option Source.Mutability) (r : Option String) :
    StmtOK (k := .body) C L (.simpleStmt (.declVar (.varDecl (fnTy v m r) none "x") .none))
      (("x", .fn (v == some .external) [] [.int IntTy.u256] m) :: L) :=
  ⟨.declVar rfl rfl⟩

end FunctionTypes

/-! `ifStatement: If LParen expression RParen statement (Else statement)?;`, likewise the loops, and
`statement` includes `simpleStatement: variableDeclarationStatement | expressionStatement;`.
solc: "Variable declarations can only be used inside blocks." -/
namespace BranchDeclaration

/-- **Defect of the parse stage.** Every text is accepted. -/
theorem parsed : ["if (true) uint y;", "if (true) uint y = 1;", "if (true) (uint y, uint z) = (1, 2);",
    "if (true) {} else uint y;", "while (true) uint y;", "do uint y; while (true);",
    "for (;;) uint y;"].all isBody = true ∧
    accepts "contract C { function f() public { if (true) uint y; } }" = true := by decide +kernel

variable {l u : Bool} {k : SCtx} {C : Ctx} {L L' : List (String × STy)} {c : Syn .expr}

/-- Contained: no typing rule admits a declaration as a branch or a loop body. -/
theorem if_refused {s : Syn (.stmt k)} (e : Syn (.opt (.stmt k))) (h : s.isDecl = true) :
    ¬ StmtOK C L (.ifStmt c s e) L' := by
  intro ⟨d⟩; cases d <;> simp_all

theorem else_refused {s t : Syn (.stmt k)} (h : t.isDecl = true) :
    ¬ StmtOK C L (.ifStmt c s (.some t)) L' := by
  intro ⟨d⟩; cases d; simp_all

theorem loops_refused {s : Syn (.stmt ⟨true, u⟩)} (h : s.isDecl = true)
    (i : Syn (.opt .simple)) (a p : Syn (.opt .expr)) :
    ¬ StmtOK (k := ⟨l, u⟩) C L (.whileStmt c s) L' ∧ ¬ StmtOK (k := ⟨l, u⟩) C L (.doWhile s c) L' ∧
    ¬ StmtOK (k := ⟨l, u⟩) C L (.forStmt i a p s) L' := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro ⟨d⟩; cases d <;> simp_all)

end BranchDeclaration

/-! `literalWithSubDenomination: numberLiteral SubDenomination;` with
`numberLiteral: DecimalNumber | HexNumber;`. solc: "Hexadecimal numbers cannot be used with unit
denominations." -/
namespace HexUnit

/-- **Defect of the parse stage**: a hexadecimal number with a unit. -/
theorem parsed :
    parsesTo expr "0x5 wei" (.litUnit (.hex [5] false) .wei) = true ∧
    parsesTo expr "0x1e1 days" (.litUnit (.hex [1, 14, 1] false) .days) = true := by decide +kernel

/-- Contained: the literal has no type. -/
theorem refused (Γ : Ctx) (ds : List (Fin 16)) (cs : Bool) (d : Denom) (τ : STy) :
    ¬ HasType Γ (.litUnit (.hex ds cs) d) τ := by
  intro ⟨h⟩
  cases h with
  | const h => cases h
  | arith hb | bit hb | shift hb | exp hb | order hb | eq hb | compareConst hb | logic hb =>
    nomatch hb

end HexUnit

/-! `HexNumber: '0' 'x' HexDigits;` and `HexDigits: HexCharacter ('_'? HexCharacter)*;`. solc: "This
looks like an address but …". -/
namespace AddressLike

/-- **Defect of the parse stage**: 39 digits, 41 digits, and 40 with a wrong checksum. -/
theorem parsed : ["0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAe",
    "0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed0",
    "0x5aaeb6053F3E94C9b9A09f33669435E7Ef1BeAed"].all (isExpr) = true := by decide +kernel

/-- Contained: a literal of 39 to 41 digits has no type unless it has 40 and the checksum. -/
theorem refused (Γ : Ctx) (ds : List (Fin 16)) (cs : Bool) (τ : STy)
    (h : 39 ≤ ds.length ∧ ds.length ≤ 41) (hc : ¬ (ds.length = 40 ∧ cs = true)) :
    ¬ HasType Γ (.lit (.num (.hex ds cs))) τ := by
  intro ⟨d⟩
  cases d with
  | const hq =>
    change (if _ then none else some _) = some _ at hq
    rw [if_pos h] at hq; cases hq
  | litBytes hl =>
    change (if _ then some _ else none) = some _ at hl
    rw [if_neg fun p => p.2.2.2 h] at hl; cases hl
  | litAddress h40 => exact hc ⟨h40, rfl⟩
  | arith hb | bit hb | shift hb | exp hb | order hb | eq hb | compareConst hb | logic hb =>
    nomatch hb

def checksummed (s : String) : Option Bool :=
  match hexNumber (ascii s) with
  | some (.hex _ cs) => some cs
  | _ => none

/-- Refuted on one address: an underscore neither hides its wrong checksum nor breaks its right one. -/
theorem underscore_checksum :
    checksummed "0x5aAeb6053F3E94C9b9A0_9f33669435E7Ef1BeAed" = some true ∧
    checksummed "0x5aaeb6053F3E94C9b9A0_9f33669435E7Ef1BeAed" = some false := by decide +kernel

end AddressLike

/-! `ifStatement: If LParen expression RParen statement (Else statement)?;`. -/
namespace DanglingElse

/-- The yields of `if`, `while` and a present `else`, over the yields of their parts. -/
def ifY (c t e : Pr (List (List Tok))) : Pr (List (List Tok)) := do
  let x ← c
  let y ← t
  let z ← e
  pure [tk .if_ ++ parens x.flatten ++ y.flatten ++
    (match z with | [s] => tk .else_ ++ s | _ => [])]

def whileY (c b : Pr (List (List Tok))) : Pr (List (List Tok)) := do
  let x ← c
  let y ← b
  pure [tk .while_ ++ parens x.flatten ++ y.flatten]

def someY (e : Pr (List (List Tok))) : Pr (List (List Tok)) := do pure [(← e).flatten]

theorem ifY_move (c d s e : Pr (List (List Tok))) :
    ifY c (ifY d s (pure [])) (someY e) = ifY c (ifY d s (someY e)) (pure []) := by
  simp [ifY, someY]

theorem whileY_move (c d b s e : Pr (List (List Tok))) :
    ifY c (whileY b (ifY d s (pure []))) (someY e) =
      ifY c (whileY b (ifY d s (someY e))) (pure []) := by
  simp [ifY, whileY, someY]

variable {u : Bool} {k : SCtx} (c d b : Syn .expr)

/-- The two readings of `if (c) if (d) s else e` have one yield. -/
theorem same_yield (s e : Syn (.stmt k)) :
    (Syn.ifStmt c (.ifStmt d s .none) (.some e)).yield =
      (Syn.ifStmt c (.ifStmt d s (.some e)) .none).yield :=
  ifY_move c.yield d.yield s.yield e.yield

/-- The same through a loop: `if (c) while (b) if (d) s else e`. -/
theorem same_yield_while (s e : Syn (.stmt ⟨true, u⟩)) :
    (Syn.ifStmt (k := ⟨true, u⟩) c (.whileStmt b (.ifStmt d s .none)) (.some e)).yield =
      (Syn.ifStmt (k := ⟨true, u⟩) c (.whileStmt b (.ifStmt d s (.some e))) .none).yield :=
  whileY_move c.yield d.yield b.yield s.yield e.yield

/-- Refuted: the outer readings never pass the precedence check. -/
theorem outer_refused (s e : Syn (.stmt k)) :
    (Syn.ifStmt c (.ifStmt d s .none) (.some e)).prec ≠ true :=
  fun h => Frontend.StatementGrammarH28.nearestElse _ _ _ h (.missing d s)

theorem outer_while_refused (s e : Syn (.stmt ⟨true, u⟩)) :
    (Syn.ifStmt c (.whileStmt b (.ifStmt d s .none)) (.some e)).prec ≠ true :=
  fun h => Frontend.StatementGrammarH28.nearestElse _ _ _ h (.whileBody b _ (.missing d s))

/-- The parser returns the inner reading. -/
theorem parsed : parsesTo (fun n => stmt n .body) "if (a) while (b) if (a) return; else break;"
    (.ifStmt (.ident "a") (.whileStmt (.ident "b")
      (.ifStmt (.ident "a") (.returnStmt .none) (.some .breakStmt))) .none) = true := by
  decide +kernel

end DanglingElse

/-! `DecimalDigits: [0-9] ('_'? [0-9])* ;`. solc: "No underscores in front of the fraction part allowed." -/
namespace FractionUnderscore

/-- A dot-underscore suffix immediately adjacent to a decimal integer is
    rejected at the beginning of the number. -/
theorem scanner_refuses :
    ["1._5", "1._5_", "0._0", "5._f()", "1_2._f()"].all
      (fun text => match lex (ascii text) with
        | .error e => e.pos == 0 && e.msg == "underscore before fractional digits"
        | .ok _ => false) = true := by decide +kernel

theorem parser_refuses :
    isExpr "1._5" = false ∧ accepts "contract C { uint x = 1._5; }" = false := by
  decide +kernel

theorem neighbors_parse :
    ["5 ._f()", "0x5._f()", "1e3._f()", "1e0._f()", "1.0._f()"].all isExpr = true := by
  decide +kernel

/-- The whole spelling also fails the decimal classifier. -/
theorem not_a_number : decNumber (ascii "1._5") = none := by decide +kernel

/-- The member expression alone has no type, whatever its name. -/
theorem refused (Γ : Ctx) (m f : Nat) (e : Int) (x : String) (τ : STy) :
    ¬ HasType Γ (.member (.lit (.num (.dec m f e))) x) τ := by
  intro ⟨d⟩
  cases d
  all_goals first
    | (cases ‹(Syn.member _ _).const = _›; done)
    | (cases ‹(Syn.member _ _).binOp? = _›; done)
    | skip
  case length σ da hl =>
    have hc := (Typed.constShape da rfl).isConstTy
    cases σ <;> first | (cases hc; done) | (cases hl; done)
  case balance p da => cases (Typed.constShape da rfl).isConstTy
  case member l dn i da _ => cases (Typed.constShape da rfl).isConstTy

/-- `try 5 ._f() returns (uint y) {} catch Error(string memory r) {}`. -/
def tryStmt : Syn (.stmt .body) :=
  .tryStmt (.call (.member (.lit (.num (.dec 5 0 0))) "_f") (.positional .nil))
    (.cons (.param word none (some "y")) .nil) (.block .nil)
    (.catchSig (some "Error") (.param (.elem .string) (some .memory) (some "r")) .nil (.block .nil))
    .nil

def libParts : Syn (.list (.part false)) := .cons
  (.function (.ident "_f") (.cons (.param word none (some "x")) .nil) (some .external) none .nil
    false none (.cons (.param word none none) .nil)
    (.some (.block (.cons (.stmtItem (.returnStmt (.some (.ident "x")))) .nil)))) .nil

def tryUnit : Syn .unit := .unit (.cons (.library "L" libParts) (.cons
  (.contract false "C" .none .nil (.cons (.usingPart (.usingPath ⟨"L", []⟩ .none false)) (.cons
    (.function (.ident "f") .nil (some .pub) none .nil false none .nil
      (.some (.block (.cons (.stmtItem tryStmt) .nil)))) .nil))) .nil))

private def trySource (member : String) : String :=
  "library L { function _f(uint x) external returns (uint) { return x; } } " ++
  "contract C { using L for *; function f() public { try " ++ member ++
  "() returns (uint y) {} catch Error(string memory r) {} } }"

theorem try_refused : (parse (ascii (trySource "5._f"))).isOk = false := by decide +kernel

theorem try_parsed : parsesTo sourceUnit (trySource "5 ._f") tryUnit = true := by decide +kernel

/-- The constructed member call's tree is well typed. The scanner distinguishes
    the two spellings before a tree reaches the typing relation. -/
theorem try_typed : StmtOK { env := ⟨tryUnit.decls⟩, scope := some "C", locals := [] } []
    tryStmt [] :=
  ⟨.tryLibrary (sigmas := [.rational (NumLit.dec 5 0 0).value]) (tys := [.int IntTy.u256])
    (.cons (.const rfl rfl rfl) .nil) rfl rfl rfl rfl rfl rfl .nil .nil⟩

end FractionUnderscore

/-! The rules attacked: `DecimalNumber`, `HexNumber` and `literalWithSubDenomination` for numbers;
`typeName`, `functionTypeName`, `mappingKeyType` and `variableDeclaration` for types; `statement`,
`uncheckedBlock`, `tryStatement`, `emitStatement` and `revertStatement` for statements. -/
namespace Texts

/-- Refuted: misplaced underscores, number edges, units and operators, all refused as solc does. -/
theorem numbers_refused : ["00.5", "0_0.5", "1_.5", "._5", ".5_", "1.", "1_e5", "1e5_",
    "1e+5", "1e_5", "1e-_5", "1e", "1e-", "0e", "1__0e1", "0X12", "0xg", "0x1.5", "0x12_wei", "1.2.3",
    "1..2", "0b1", "1ether", "1 ether wei", "1 finney", "(1) ether", "a ether", "0x5aAe__b6"].all
      (fun s => !isExpr s) = true := by decide +kernel

/-- Accepted number edges parse to these trees; `1.e5` is a member access, not a number. -/
theorem numbers_read :
    parsesTo expr "1_0.5_0" (.lit (.num (.dec 1050 2 0))) = true ∧
    parsesTo expr "1e0_5" (.lit (.num (.dec 1 0 5))) = true ∧
    parsesTo expr ".5E-1" (.lit (.num (.dec 5 1 (-1)))) = true ∧
    parsesTo expr "0x1e5" (.lit (.num (.hex [1, 14, 5] false))) = true ∧
    parsesTo expr "1.e5" (.member (.lit (.num (.dec 1 0 0))) "e5") = true ∧
    parsesTo expr "1.5/**/ether" (.litUnit (.dec 15 1 0) .ether) = true := by decide +kernel

/-- Refuted: malformed types and declarations. -/
theorem types_refused : ["uint x[3];", "uint[2 3] memory x;", "uint[2, 3] memory x;",
    "address payable payable x;", "uint payable x;", "mapping(address payable => uint) storage x = y;",
    "mapping(uint[] => uint) storage x = y;", "function () pure view x;", "function () returns () x;",
    "function (uint,) x;", "function g() x;", "byte x;", "var x = 1;", "uint storage memory x;"].all
      (fun s => !isBody s) = true := by decide +kernel

/-- Refuted: malformed statements. -/
theorem statements_refused : ["else b;", "if (a) else b;", "if (a) b else c;", "if () b;",
    "if (a) unchecked { b; }", "while (a) unchecked { }", "unchecked { { unchecked { } } }", "break;",
    "do {} while (a)", "do a; b; while (c);", "for (;; uint i = 0) {}", "for (return;;) {}", ";",
    "try f() {}", "try f() a; catch {}", "try f() {} catch () {}", "() = f();", "emit E;",
    "revert E;", "revert E{x: 1}();", "uint x, y;"].all
      (fun s => !isBody s) = true := by decide +kernel

end Texts

open Lean Elab Command in
run_elab do
  for target in [``TwoTrees.both_parse, ``TwoTrees.parses_not_functional, ``TwoTrees.others_parse,
      ``TwoTrees.parser_choice,
      ``Oversized.scanner_refuses, ``Oversized.parser_refuses,
      ``Oversized.malformed_octal_exponents_refused, ``Oversized.neighbors_parse,
      ``Oversized.exponent_tokens, ``Oversized.octal_quotients_fold,
      ``Oversized.expanded_scans, ``Oversized.folds, ``Oversized.well_typed, ``Oversized.unbounded,
      ``FunctionTypes.parsed,
      ``FunctionTypes.well_typed, ``BranchDeclaration.parsed, ``BranchDeclaration.if_refused,
      ``BranchDeclaration.else_refused, ``BranchDeclaration.loops_refused, ``HexUnit.parsed,
      ``HexUnit.refused, ``AddressLike.parsed, ``AddressLike.refused,
      ``AddressLike.underscore_checksum, ``DanglingElse.same_yield, ``DanglingElse.same_yield_while,
      ``DanglingElse.outer_refused, ``DanglingElse.outer_while_refused, ``DanglingElse.parsed,
      ``FractionUnderscore.scanner_refuses, ``FractionUnderscore.parser_refuses,
      ``FractionUnderscore.neighbors_parse, ``FractionUnderscore.not_a_number, ``FractionUnderscore.refused,
      ``FractionUnderscore.try_refused, ``FractionUnderscore.try_parsed, ``FractionUnderscore.try_typed,
      ``Texts.numbers_refused, ``Texts.numbers_read, ``Texts.types_refused,
      ``Texts.statements_refused] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntGrammars
