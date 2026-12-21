import Solidity.Frontend.LiteralGrammarH28.Quoted

/-! # Independent quote scanner and exact suffixes

Scan relates input bytes, consumed bytes through the closer and the untouched
suffix. It admits arbitrary escaped bytes, matching scanning before decoding.
All scanner equivalence theorems quantify over actual literal delimiters.
-/
namespace Solidity.Frontend.LiteralGrammarH28
open Solidity.Source Solidity.Frontend.Checked

inductive Scan (q : UInt8) : Bytes → Bytes → Bytes → Prop where
  | close {suffix : Bytes} : Scan q (q :: suffix) [q] suffix
  | char {b : UInt8} {raw pre suffix : Bytes} :
      b ≠ q → b ≠ 92 → isNewline b = false → Scan q raw pre suffix →
      Scan q (b :: raw) (b :: pre) suffix
  | esc {c : UInt8} {raw pre suffix : Bytes} :
      (c = 13 → raw.head? ≠ some 10) → Scan q raw pre suffix →
      Scan q (92 :: c :: raw) (92 :: c :: pre) suffix
  | crlf {raw pre suffix : Bytes} : Scan q raw pre suffix →
      Scan q (92 :: 13 :: 10 :: raw) (92 :: 13 :: 10 :: pre) suffix




theorem Scan.closer {q : UInt8} {raw pre suffix : Bytes} (h : Scan q raw pre suffix) :
    ∃ body, pre = body ++ [q] := by
  induction h with
  | close => exact ⟨[], rfl⟩
  | @char b raw pre suffix _ _ _ _ ih =>
    obtain ⟨body, rfl⟩ := ih
    exact ⟨b :: body, rfl⟩
  | @esc c raw pre suffix _ _ ih =>
    obtain ⟨body, rfl⟩ := ih
    exact ⟨92 :: c :: body, rfl⟩
  | crlf _ ih =>
    obtain ⟨body, rfl⟩ := ih
    exact ⟨92 :: 13 :: 10 :: body, rfl⟩







end Solidity.Frontend.LiteralGrammarH28


