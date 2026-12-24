/-!
# The digits of a number, and the number that digits spell

For the direct proofs about the strings of the StringsLib stress test: the digits that its loops
write (`low`) are core's `Nat.toDigits`, and reading them back (`read`) gives the number.
-/

namespace Solidity.StringsLib

/-- The `j` low digits of `v` at base `b`, most significant first. -/
def low (b v : Nat) : Nat → List Char
  | 0 => []
  | j + 1 => Nat.digitChar (v / b ^ j % b) :: low b v j

theorem low_length (b v j : Nat) : (low b v j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [low, List.length_cons, ih]

/-- `v` has `K + 1` digits at base `b`. -/
def Top (b v K : Nat) : Prop := v / b ^ K < b ∧ ∀ j, j < K → b ≤ v / b ^ j

theorem top_exists {b : Nat} (hb : 2 ≤ b) (v : Nat) : ∃ K, Top b v K := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h : v < b
    · exact ⟨0, by simpa using h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · obtain ⟨K, h1, h2⟩ := ih (v / b) (Nat.div_lt_self (by omega) hb)
      refine ⟨K + 1, by rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul], fun j hj => ?_⟩
      cases j with
      | zero => simpa using h
      | succ j => rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact h2 j (by omega)

theorem toDigits_low {b v K : Nat} (hb : 2 ≤ b) (h : Top b v K) :
    Nat.toDigits b v = low b v (K + 1) := by
  have go : ∀ m j fuel, j + m = K → m < fuel →
      Nat.toDigitsCore b fuel (v / b ^ j) (low b v j) = low b v (K + 1) := by
    intro m
    induction m with
    | zero =>
      intro j fuel hj hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      obtain rfl : j = K := by omega
      rw [Nat.toDigitsCore, if_pos (Nat.div_eq_of_lt h.1)]; rfl
    | succ m ih =>
      intro j fuel hj hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hd : v / b ^ j / b = v / b ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      have h0 : v / b ^ j / b ≠ 0 := by
        have := Nat.div_pos (h.2 j (by omega)) (by omega : 0 < b); omega
      rw [Nat.toDigitsCore, if_neg h0, hd]
      exact ih (j + 1) f (by omega) (by omega)
  have hK : K ≤ v := by
    cases K with
    | zero => exact Nat.zero_le _
    | succ K =>
      have h1 := h.2 K (by omega)
      have h2 := Nat.lt_pow_self (n := K) hb
      have h3 : b ^ K ≤ v := (Nat.div_pos_iff.1 (by omega)).2
      omega
  simpa [low] using go K 0 (v + 1) (by omega) (by omega)

/-- The value of a digit character, `0`–`9` or `a`–`f`. -/
def digitVal (c : Char) : Nat := if c.toNat < 97 then c.toNat - 48 else c.toNat - 87

/-- The number the digits `cs` spell at base `b`, read left to right after `n`. -/
def read (b : Nat) (cs : List Char) (n : Nat := 0) : Nat := cs.foldl (fun n c => n * b + digitVal c) n

theorem digitVal_digitChar : ∀ d, d < 16 → digitVal (Nat.digitChar d) = d := by decide

theorem read_low {b : Nat} (hb : 0 < b) (h16 : b ≤ 16) (v : Nat) :
    ∀ j n, read b (low b v j) n = n * b ^ j + v % b ^ j
  | 0, n => by simp [low, read, Nat.mod_one]
  | j + 1, n => by
    have hd := Nat.mod_lt (v / b ^ j) hb
    show read b (low b v j) (n * b + digitVal (Nat.digitChar (v / b ^ j % b))) = _
    rw [read_low hb h16 v j, digitVal_digitChar _ (by omega), Nat.mod_pow_succ, Nat.pow_succ,
      Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.mul_comm (v / b ^ j % b)]
    omega

theorem Top.lt_pow {b v K : Nat} (h : Top b v K) : v < b ^ (K + 1) := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
  have := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (n := K) hb)).1 h.1
  rwa [Nat.pow_succ, Nat.mul_comm]

/-- **The digits of `v`, read back, are `v`.** -/
theorem read_toDigits {b : Nat} (hb : 2 ≤ b) (h16 : b ≤ 16) (v : Nat) :
    read b (Nat.toDigits b v) = v := by
  obtain ⟨K, hK⟩ := top_exists hb v
  rw [toDigits_low hb hK, read_low (by omega) h16, Nat.zero_mul, Nat.zero_add]
  exact Nat.mod_eq_of_lt hK.lt_pow

/-- So do its `j` low digits, when they hold it. -/
theorem read_low_eq {b v j : Nat} (hb : 0 < b) (h16 : b ≤ 16) (h : v < b ^ j) :
    read b (low b v j) = v := by
  rw [read_low hb h16, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem div_pow_lt {b v n : Nat} (hv : v < n) (j : Nat) : v / b ^ j < n :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv

theorem Top.lt {b v K : Nat} (hb : 2 ≤ b) (h : Top b v K) (hv : v < 2 ^ 256) : K < 256 := by
  cases K with
  | zero => decide
  | succ K =>
    have h1 := h.2 K (by omega)
    have h3 : b ^ K ≤ v := (Nat.div_pos_iff.1 (by omega)).2
    have h5 : b ^ K * b ≤ v := by
      have := Nat.mul_le_mul_left (b ^ K) h1
      exact Nat.le_trans this (Nat.mul_div_le v (b ^ K))
    have h4 : 2 ^ (K + 1) ≤ b ^ (K + 1) := Nat.pow_le_pow_left hb _
    rw [Nat.pow_succ b K] at h4
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)

end Solidity.StringsLib
