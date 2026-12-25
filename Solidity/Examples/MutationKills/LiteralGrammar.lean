import Solidity.Frontend.LiteralGrammarH28.BodyControls
import Solidity.Frontend.LiteralGrammarH28.Utf8Shape
import Solidity.Frontend.LiteralGrammarH28.WordTable
import Solidity.Frontend.NumericLiteralProofs.Fixtures

/-!
# Mutation kills: literal grammar

Each theorem whose docstring names a mutant is a law of a definition of
`Frontend/LiteralGrammarH28/`, `Frontend/NumericLiteralProofs/` or the literal part of
`Frontend/Checked/Lexer.lean` that this small change of the definition breaks, where the
modules of those two directories and `Checked/LexExamples.lean` still checked.
The other theorems support them or the next paragraph.

Three changes that were tried leave the function as it is, so no true law of it is lost.
At most a proof that follows the definition's text stops checking:

* `eip55` reading a hash byte past the end as `1` instead of `0`: it reads bytes `0`
  to `19` of a hash of `32` (`keccak256_length`);
* `eip55` reading a digit past the end as `97` instead of `0`: it reads digits `0` to
  `39` after checking that there are `40`;
* `hexDigits` without its test that digits follow an underscore: `hexDigits []` is
  `none` already (`hexDigits_separator`).
-/

namespace Solidity.Examples.MutationKills.LiteralGrammar

open Solidity.Source Solidity.Frontend.Checked Solidity.Frontend.LiteralGrammarH28
open Solidity.Frontend.NumericLiteralProofs (denominationBytes fixture_row_control fixtureExpected)

/-! ## Byte classes and digit values -/

/-- The hexadecimal digits are `0`-`9`, `A`-`F` and `a`-`f`.
Mutants: `isHexDigit` also accepts `@`, or the backtick. -/
theorem isHexDigit_iff (b : UInt8) : isHexDigit b = true ↔
    (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨
      (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
  simp only [isHexDigit, isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- The letters are `A`-`Z` and `a`-`z`; with `$`, `_` and the digits, they
are the bytes that may not follow a number.
Mutants: `isAlpha` without `A`, without `Z`, with `@`, or with the backtick. -/
theorem isAlpha_iff (b : UInt8) : isAlpha b = true ↔
    (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) := by
  simp only [isAlpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- The three arms of `hexVal`, on every byte.  Mutants: the first arm also takes `:`, or the
second also takes `G`.  Neither byte is a hexadecimal digit, so no accepted literal shows
the change. -/
theorem hexVal_eq (b : UInt8) : hexVal b =
    if b.toNat < 58 then b.toNat - 48 else if b.toNat < 71 then b.toNat - 55 else b.toNat - 87 := by
  simp only [hexVal, Nat.lt_succ_iff]

/-- `lowerHex` moves `A`-`F` only.  Mutants: it also moves `@`, or `G`; again no accepted
literal shows the change. -/
theorem lowerHex_eq (b : UInt8) : lowerHex b =
    if 65 ≤ b.toNat ∧ b.toNat ≤ 70 then b.toNat + 32 else b.toNat := by
  simp only [lowerHex, Bool.and_eq_true, decide_eq_true_eq]

/-! ## Numbers -/

/-- After a digit and an underscore, `hexDigits` reads on, whatever follows: its nonemptiness
test changes nothing. -/
theorem hexDigits_separator (b : UInt8) (h : isHexDigit b = true) (r : Bytes) :
    hexDigits (b :: 95 :: r) = (hexDigits r).map (b :: ·) := by
  cases r with
  | nil => simp only [hexDigits, List.isEmpty_nil, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | cons c r => simp only [hexDigits, h, List.isEmpty_cons, Bool.not_false, Bool.and_self,
      ↓reduceIte]

/-- The empty spelling is no canonical decimal.  Mutant: `canonNat` reads it as `0`. -/
theorem canonNat_nil : canonNat [] = none := rfl

/-- A Yul number followed by an identifier character is glued.
Mutants: `noGlue` ignores Yul decimals, Yul hexadecimals, or both. -/
theorem noGlue_yul (n : Nat) (raw rest : Bytes) (b : UInt8) (hb : isIdPart b = true) (k : Kind)
    (ps : List Piece) :
    noGlue (⟨.tok (.yulDec n), raw⟩ :: ⟨k, b :: rest⟩ :: ps) = false ∧
      noGlue (⟨.tok (.yulHex n), raw⟩ :: ⟨k, b :: rest⟩ :: ps) = false := by
  simp only [noGlue, List.head?_cons, Option.map_some, hb, Option.getD_some, Bool.not_true,
    Bool.false_and, and_self]

/-- On `1.5`, a Yul number ends before the point; in Solidity the fraction belongs to it.
Mutant: `split` takes Solidity's number span in Yul. -/
theorem split_point (d : Nat) :
    split (.yul d) (ascii "1.5") = .ok (ascii "1", ascii ".5") ∧
      split .sol (ascii "1.5") = .ok (ascii "1.5", []) := ⟨rfl, rfl⟩

/-! ## The address checksum -/

/-- The hash nibble that decides the case of digit `i`. -/
def nibble (ds : Bytes) (i : Nat) : Nat :=
  let byte := (Keccak.keccak256 (ds.map lowerHex)).getD (i / 2) 0
  if i % 2 == 0 then byte / 16 else byte % 16

/-- The checksum rule, digit by digit: `40` digits, a lowercase letter over a nibble below `8`,
an uppercase one over a nibble of at least `8`.  Mutants: `eip55` does not check `f`, `A`,
`F` or the last digit, accepts an uppercase letter over nibble `7`, or takes the backtick, `g`,
`@` or `G` for a letter. -/
theorem eip55_iff (ds : Bytes) : eip55 ds = true ↔ ds.length = 40 ∧ ∀ i < 40,
    let d := (ds.getD i 0).toNat
    (97 ≤ d ∧ d ≤ 102 → nibble ds i < 8) ∧ (65 ≤ d ∧ d ≤ 70 → 8 ≤ nibble ds i) := by
  have step (d n : Nat) : (if 97 ≤ d && d ≤ 102 then decide (n < 8)
      else if 65 ≤ d && d ≤ 70 then decide (8 ≤ n) else true) = true ↔
      (97 ≤ d ∧ d ≤ 102 → n < 8) ∧ (65 ≤ d ∧ d ≤ 70 → 8 ≤ n) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    repeat' split
    all_goals simp only [decide_eq_true_eq, true_iff]
    all_goals omega
  rw [eip55, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact and_congr_right fun _ => forall_congr' fun i =>
    imp_congr List.mem_range (step _ (nibble ds i))

/-- A published EIP-55 address, and what one letter in the other case does to it: `F` (digit
`2`), `a` (digit `20`), `f` over nibble `7` (digit `29`) and the last letter.  The mutants of
`eip55` that skip `f`, `A`, `F` or the last digit, or accept nibble `7`, each accept a flip. -/
theorem eip55_case_flips :
    eip55 (ascii "dbF03B407c01E7cD3CBea99509d93f8DDDC8C6FB") = true ∧
    eip55 (ascii "dbf03B407c01E7cD3CBea99509d93f8DDDC8C6FB") = false ∧
    eip55 (ascii "dbF03B407c01E7cD3CBeA99509d93f8DDDC8C6FB") = false ∧
    eip55 (ascii "dbF03B407c01E7cD3CBea99509d93F8DDDC8C6FB") = false ∧
    eip55 (ascii "dbF03B407c01E7cD3CBea99509d93f8DDDC8C6Fb") = false := by
  -- The five spellings share one lowercase form, so one hash is computed.
  have hash : Keccak.keccak256
      ((ascii "dbf03b407c01e7cd3cbea99509d93f8dddc8c6fb").map UInt8.toNat) =
      [117, 205, 57, 88, 226, 81, 222, 12, 73, 245, 77, 169, 155, 119, 247, 154, 219, 239,
        146, 202, 237, 54, 175, 142, 129, 243, 167, 221, 189, 225, 123, 185] := by decide +kernel
  have key (ds : Bytes) (h : ds.map lowerHex =
      (ascii "dbf03b407c01e7cd3cbea99509d93f8dddc8c6fb").map UInt8.toNat) :=
    (eip55_iff ds).trans (by unfold nibble; rw [h, hash])
  simp only [← Bool.not_eq_true]
  refine ⟨(key _ (by decide +kernel)).mpr (by decide +kernel), ?_, ?_, ?_, ?_⟩ <;>
    exact fun e => absurd ((key _ (by decide +kernel)).mp e) (by decide +kernel)

/-- Absorbing keeps the `25` lanes of the state. -/
theorem absorb_length (k : Nat) (st data : List Nat) (h : st.length = 25) :
    (Keccak.absorb k st data).length = 25 := by
  induction k generalizing st data with
  | zero => exact h
  | succ k ih =>
    unfold Keccak.absorb
    split
    · exact h
    · refine ih _ _ ?_
      have h25 (a : List Nat) (cs : List Nat) (ha : a.length = 25) :
          (cs.foldl Keccak.round a).length = 25 := by
        induction cs generalizing a with
        | nil => exact ha
        | cons c cs ihc =>
          refine ihc _ ?_
          simp only [Keccak.round, List.length_set, List.length_map, List.length_range]
      exact h25 _ _ (by simp only [List.length_map, List.length_range])

/-- A Keccak-256 hash has `32` bytes, so the default byte in `eip55` is never read. -/
theorem keccak256_length (msg : List Nat) : (Keccak.keccak256 msg).length = 32 := by
  have h (s : List Nat) (hs : s.length = 25) :
      ((s.take 4).map fun w =>
        (List.range 8).map fun j => (w >>> (8 * j)) % 256).flatten.length = 32 := by
    match s, hs with
    | _ :: _ :: _ :: _ :: _, _ => rfl
  exact h _ (absorb_length _ _ _ List.length_replicate)

/-! ## Strings -/

/-- A broken direction mark does not hide the next one: after `E2 80` or `E2 81`, a new lead
byte `E2` is read again.  Mutants: `bidiBalanced` skips the byte after `E2 80`, or after
`E2 81`. -/
theorem bidi_restart (r : Bytes) :
    bidiBalanced (0xE2 :: 0x80 :: 0xE2 :: r) = bidiBalanced (0xE2 :: r) ∧
    bidiBalanced (0xE2 :: 0x81 :: 0xE2 :: r) = bidiBalanced (0xE2 :: r) := by
  constructor <;> simp [bidiBalanced, bidiBalanced.walk]

/-- **`Utf8Shape` is exactly the set of encodings** by `utf8` of the numbers below `65536`
(surrogates included).
Mutants: `Continuation` also takes `127` or `192`; `Utf8Shape` takes the single byte `128`, the
two-byte lead `193` or `224`, the three-byte lead `240`, the overlong second byte `159`, or any
sequence of another length. -/
theorem utf8Shape_iff (bs : Bytes) :
    Utf8Shape bs ↔ ∃ cp < 65536, utf8 cp = bs := by
  constructor
  · intro h
    have eqb (x : UInt8) (n : Nat) (hn : n = x.toNat) : n.toUInt8 = x := by
      subst hn; exact UInt8.ofNat_toNat
    match bs, h with
    | [a], h =>
      have h : a.toNat < 128 := h
      exact ⟨a.toNat, by omega, by simp only [utf8, h, ↓reduceIte, eqb a _ rfl]⟩
    | [a, b], h =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨(a.toNat - 192) * 64 + (b.toNat - 128), by omega, ?_⟩
      rw [utf8, if_neg (by omega), if_pos (by omega), eqb a _ (by omega), eqb b _ (by omega)]
    | [a, b, c], h =>
      obtain ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := h
      refine ⟨(a.toNat - 224) * 4096 + (b.toNat - 128) * 64 + (c.toNat - 128), by omega, ?_⟩
      rw [utf8, if_neg (by omega), if_neg (by omega), eqb a _ (by omega), eqb b _ (by omega),
        eqb c _ (by omega)]
  · rintro ⟨cp, h, rfl⟩
    exact (codepoint_sound cp).shape h

/-- Sequences of no byte, or of more than three, have value `0`.  Mutant: they have value `1`. -/
theorem utf8Value_other (a b c d : UInt8) (r : Bytes) :
    utf8Value [] = 0 ∧ utf8Value (a :: b :: c :: d :: r) = 0 := ⟨rfl, rfl⟩

/-! ## Controls and tables of the two directories -/

/-- The mode `none` allows no byte.  Mutant: it allows every byte. -/
theorem bodyMode_none (b : UInt8) : BodyMode.none.allowed b = false := rfl

/-- A number is not a string literal.  Mutant: `wordNonliteral` counts it as one. -/
theorem wordNonliteral_num (n : NumLit) : wordNonliteral (.tok (.num n)) = true := rfl

/-- Every denomination is spelled as the lexer reads it.
Mutants: `gwei` spelled `wei`, `years` spelled `year`. -/
theorem denominationBytes_table (d : Denom) : solTok (denominationBytes d) = some (.denom d) := by
  cases d <;> decide +kernel

/-- The control row agrees, apart from its id, with the expected observation of `0`.
Mutant: `fixture_row_control` records the number `1`. -/
theorem fixture_row_control_expected :
    fixtureExpected.head? = some { fixture_row_control with id := "S00" } := rfl

end Solidity.Examples.MutationKills.LiteralGrammar

/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.isHexDigit_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.isHexDigit_iff
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.isAlpha_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.isAlpha_iff
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.hexVal_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.hexVal_eq
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.lowerHex_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.lowerHex_eq
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.hexDigits_separator' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.hexDigits_separator
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.canonNat_nil' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.canonNat_nil
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.noGlue_yul' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.noGlue_yul
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.split_point' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.split_point
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.eip55_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.eip55_iff
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.eip55_case_flips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.eip55_case_flips
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.absorb_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.absorb_length
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.keccak256_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.keccak256_length
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.bidi_restart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.bidi_restart
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.utf8Shape_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.utf8Shape_iff
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.utf8Value_other' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.utf8Value_other
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.bodyMode_none' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.bodyMode_none
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.wordNonliteral_num' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.wordNonliteral_num
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.denominationBytes_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.denominationBytes_table
/-- info: 'Solidity.Examples.MutationKills.LiteralGrammar.fixture_row_control_expected' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.LiteralGrammar.fixture_row_control_expected
