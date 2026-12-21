import Solidity.Frontend.LiteralGrammarH28.Body

/-! # Independent escape encoding values

CodepointBytes states byte arithmetic without invoking utf8. It deliberately
models the pinned helper for every Nat, not a Unicode scalar validator. In
particular the three-byte arm has no surrogate or upper-range exclusion.
-/
namespace Solidity.Frontend.LiteralGrammarH28
open Solidity.Source Solidity.Frontend.Checked

inductive CodepointBytes : Nat → Bytes → Prop where
  | one {cp : Nat} : cp < 128 → CodepointBytes cp [cp.toUInt8]
  | two {cp : Nat} : 128 ≤ cp → cp < 2048 →
      CodepointBytes cp [(192 + cp / 64).toUInt8, (128 + cp % 64).toUInt8]
  | three {cp : Nat} : 2048 ≤ cp →
      CodepointBytes cp [(224 + cp / 4096).toUInt8,
        (128 + cp / 64 % 64).toUInt8, (128 + cp % 64).toUInt8]


theorem codepoint_sound (cp : Nat) : CodepointBytes cp (utf8 cp) := by
  unfold utf8
  split
  · exact .one (by assumption)
  · split
    · exact .two (by omega) (by assumption)
    · exact .three (by omega)








end Solidity.Frontend.LiteralGrammarH28
