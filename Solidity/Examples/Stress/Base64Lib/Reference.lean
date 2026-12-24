/-!
# Base64 on lists, for reference

A list function of the same design as `Base64Lib.sol` (RFC 4648, section 4),
with the length and the round trip proved for every byte list. These are facts about `enc`
and `dec`, not about the contract; `Codec.lean` compares the two on the RFC's vectors.
-/

namespace Solidity.Examples.Stress.Base64Lib.Reference

/-- The alphabet character of a 6-bit value. -/
def char (v : Nat) : Nat :=
  if v < 26 then v + 65 else if v < 52 then v + 71 else if v < 62 then v - 4 else if v = 62 then 43 else 47

/-- The 6-bit value of an alphabet character. -/
def value (c : Nat) : Nat :=
  if 65 ≤ c ∧ c ≤ 90 then c - 65 else if 97 ≤ c ∧ c ≤ 122 then c - 71
  else if 48 ≤ c ∧ c ≤ 57 then c + 4 else if c = 43 then 62 else 63

theorem value_char {v : Nat} (h : v < 64) : value (char v) = v := by
  unfold char value; repeat (first | omega | split)

theorem char_ne_pad {v : Nat} (h : v < 64) : char v ≠ 61 := by
  unfold char; repeat (first | omega | split)

/-- The padded Base64 text of a byte list. -/
def enc : List Nat → List Nat
  | a :: b :: c :: rest => char (a / 4) :: char (a % 4 * 16 + b / 16) ::
      char (b % 16 * 4 + c / 64) :: char (c % 64) :: enc rest
  | [a, b] => [char (a / 4), char (a % 4 * 16 + b / 16), char (b % 16 * 4), 61]
  | [a] => [char (a / 4), char (a % 4 * 16), 61, 61]
  | [] => []

/-- The bytes of a padded Base64 text. -/
def dec : List Nat → List Nat
  | w :: x :: y :: z :: rest =>
    if y = 61 then [value w * 4 + value x / 16]
    else if z = 61 then [value w * 4 + value x / 16, value x % 16 * 16 + value y / 4]
    else (value w * 4 + value x / 16) ::
      (value x % 16 * 16 + value y / 4) :: (value y % 4 * 64 + value z) :: dec rest
  | _ => []

/-- The text has `4 * ⌈n / 3⌉` characters. -/
theorem enc_length : ∀ xs : List Nat, (enc xs).length = 4 * ((xs.length + 2) / 3)
  | a :: b :: c :: rest => by rw [enc]; simp only [List.length_cons, enc_length rest]; omega
  | [a, b] => by simp [enc]
  | [a] => by simp [enc]
  | [] => by simp [enc]

/-- Decoding the text of a byte list gives the list back. -/
theorem dec_enc : ∀ xs : List Nat, (∀ x ∈ xs, x < 256) → dec (enc xs) = xs
  | a :: b :: c :: rest, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨ha, hb, hc, hr⟩ := h
    rw [enc, dec, if_neg (char_ne_pad (by omega)), if_neg (char_ne_pad (by omega)),
      value_char (by omega), value_char (by omega), value_char (by omega), value_char (by omega), dec_enc rest hr]
    simp only [List.cons.injEq, and_true]; omega
  | [a, b], h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨ha, hb, -⟩ := h
    rw [enc, dec, if_neg (char_ne_pad (by omega)), if_pos rfl,
      value_char (by omega), value_char (by omega), value_char (by omega)]
    simp only [List.cons.injEq, and_true]; omega
  | [a], h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨ha, -⟩ := h
    rw [enc, dec, if_pos rfl, value_char (by omega), value_char (by omega)]
    simp only [List.cons.injEq, and_true]; omega
  | [], _ => by simp [enc, dec]
/-- info: 'Solidity.Examples.Stress.Base64Lib.Reference.dec_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dec_enc

end Solidity.Examples.Stress.Base64Lib.Reference
