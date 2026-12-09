import Solidity.Interfaces.FrontendValidation
/-! Clauses 1-6 and 8 of `Solidity.Interfaces.FrontendValidation.RationalChecks`, word for word, about
the unchanged `Q.make`, `Q.add`, `Q.sub`, `Q.mul`, `Q.div`, `Q.int?` and `Q.pow` of
`Frontend/SolcJson/Body.lean`. `Q` carries no invariant, so every clause holds for arbitrary
operands (a zero or unreduced denominator included). -/
namespace Solidity.Frontend.ValidatorsExercised
open Solidity.Interfaces.FrontendValidation
/-- Clause 1: `Q.make` refuses exactly a zero denominator; its result is in lowest terms and equals `n / d`. -/
theorem rational_make : ∀ n d q, Q.make n d = some q → d ≠ 0 ∧ Canonical q ∧ q.num * d = n * q.den := by
  intro n d q h
  unfold Q.make at h
  split at h
  · cases h
  rename_i hd
  have hd : d ≠ 0 := by simpa using hd
  cases h
  have hg : 0 < Nat.gcd n.natAbs d.natAbs := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hd)
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right n.natAbs d.natAbs
  obtain ⟨n', hn'⟩ : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ n :=
    Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_left n.natAbs d.natAbs)
  generalize hgd : Nat.gcd n.natAbs d.natAbs = g at hg hd' hn'
  have hg0 : (g : Int) ≠ 0 := by omega
  have hs : (if d < 0 then (-1 : Int) else 1).natAbs = 1 := by split <;> rfl
  have hnum : (if d < 0 then (-1 : Int) else 1) * n / (g : Int) = (if d < 0 then (-1 : Int) else 1) * n' := by
    rw [hn', Int.mul_left_comm, Int.mul_ediv_cancel_left _ hg0]
  have hden : d.natAbs / g = d' := by rw [hd', Nat.mul_div_cancel_left _ hg]
  have hco : Nat.gcd n'.natAbs d' = 1 := by
    have h1 : Nat.gcd n.natAbs d.natAbs = g * Nat.gcd n'.natAbs d' := by
      rw [hd', hn', Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left hg (by rw [← h1, hgd, Nat.mul_one])
  refine ⟨hd, ⟨?_, ?_⟩, ?_⟩
  · show 0 < d.natAbs / g
    rw [hden]; rcases Nat.eq_zero_or_pos d' with h0 | h0
    · rw [h0, Nat.mul_zero] at hd'; exact absurd (Int.natAbs_eq_zero.mp hd') hd
    · exact h0
  · show Nat.gcd ((if d < 0 then (-1 : Int) else 1) * n / (g : Int)).natAbs (d.natAbs / g) = 1
    rw [hnum, hden, Int.natAbs_mul, hs, Nat.one_mul, hco]
  · show (if d < 0 then (-1 : Int) else 1) * n / (g : Int) * d = n * ((d.natAbs / g : Nat) : Int)
    rw [hnum, hden, hn']
    have hdd : d = (if d < 0 then (-1 : Int) else 1) * ((g : Int) * d') := by
      rw [← Int.natCast_mul, ← hd']; split <;> omega
    generalize (if d < 0 then (-1 : Int) else 1) = s at hs hdd
    rw [hdd]
    have : s * s = 1 := by
      rcases Int.natAbs_eq s with h | h <;> rw [h, hs] <;> rfl
    calc s * n' * (s * (↑g * ↑d')) = (s * s) * (↑g * n' * ↑d') := by ac_rfl
      _ = _ := by rw [this, Int.one_mul]

/-- Clause 2: an accepted `Q.add` is canonical and is the cross-multiplied sum. -/
theorem rational_add : ∀ a b q, Q.add a b = some q → Canonical q ∧ q.num * (a.den * b.den : Nat) = (a.num * b.den + b.num * a.den) * q.den := by
  intro a b q h
  have := rational_make _ _ _ h
  rw [← Int.natCast_mul] at this
  exact this.2
/-- Clause 3: an accepted `Q.sub` is canonical and is the cross-multiplied difference. -/
theorem rational_sub : ∀ a b q, Q.sub a b = some q → Canonical q ∧ q.num * (a.den * b.den : Nat) = (a.num * b.den - b.num * a.den) * q.den := by
  intro a b q h
  have := rational_make _ _ _ h
  rw [← Int.natCast_mul] at this
  exact this.2
/-- Clause 4: an accepted `Q.mul` is canonical and is the product. -/
theorem rational_mul : ∀ a b q, Q.mul a b = some q → Canonical q ∧ q.num * (a.den * b.den : Nat) = (a.num * b.num) * q.den := by
  intro a b q h
  have := rational_make _ _ _ h
  rw [← Int.natCast_mul] at this
  exact this.2
/-- Clause 5: an accepted `Q.div` is canonical and satisfies the cross-multiplied quotient equation. -/
theorem rational_div : ∀ a b q, Q.div a b = some q → Canonical q ∧ q.num * (a.den * b.num) = (a.num * b.den) * q.den :=
  fun _ _ _ h => (rational_make _ _ _ h).2
/-- Clause 6: `Q.int?` accepts only denominator one and returns the numerator. -/
theorem rational_int : ∀ a n, Q.int? a = some n → a.den = 1 ∧ a.num = n := by
  intro a n h
  unfold Q.int? at h
  split at h
  · rename_i hd; exact ⟨by simpa using hd, Option.some.inj h⟩
  · cases h
/-- Clause 8: an accepted `Q.pow` has an integral exponent, the `0`/`1` results for a zero exponent or zero
base, at most 4096 bits when the base is not `±1`, and the exact power (reciprocal, canonical, for a
negative exponent). -/
theorem rational_pow : ∀ a e q, Q.pow a e = some q → e.den = 1 ∧
    if e.num = 0 then q = Q.ofInt 1 else if a.num = 0 then q = Q.ofInt 0 else
    ((1 < a.num.natAbs ∨ 1 < a.den) → (max (Nat.log2 a.num.natAbs) (Nat.log2 a.den) + 1) * e.num.natAbs ≤ 4096) ∧
    if e.num < 0 then Canonical q ∧ q.num * a.num ^ e.num.natAbs = (a.den : Int) ^ e.num.natAbs * q.den else
    q.num = a.num ^ e.num.natAbs ∧ q.den = a.den ^ e.num.natAbs := by
  intro a e q h
  unfold Q.pow at h
  cases he : e.int? with
  | none => rw [he] at h; cases h
  | some k =>
  obtain ⟨hden, rfl⟩ := rational_int _ _ he
  rw [he] at h
  refine ⟨hden, ?_⟩
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at h
  by_cases h0 : e.num = 0
  · rw [if_pos h0] at h ⊢; exact (Option.some.inj h).symm
  rw [if_neg h0] at h ⊢
  by_cases ha : a.num = 0
  · rw [if_pos ha] at h ⊢; exact (Option.some.inj h).symm
  rw [if_neg ha] at h ⊢
  have tail : (if e.num < 0 then Q.make (↑(a.den ^ e.num.natAbs)) (a.num ^ e.num.natAbs)
        else some { num := a.num ^ e.num.natAbs, den := a.den ^ e.num.natAbs }) = some q →
      if e.num < 0 then Canonical q ∧ q.num * a.num ^ e.num.natAbs = ↑a.den ^ e.num.natAbs * ↑q.den
        else q.num = a.num ^ e.num.natAbs ∧ q.den = a.den ^ e.num.natAbs := by
    intro h
    by_cases hk : e.num < 0
    · rw [if_pos hk] at h ⊢; rw [← Int.natCast_pow]; exact (rational_make _ _ _ h).2
    · rw [if_neg hk] at h ⊢; cases h; exact ⟨rfl, rfl⟩
  split at h
  · rename_i h1
    cases h
    refine ⟨fun hb => by omega, ?_⟩
    simp [Q.ofInt, Canonical, h1.1, h1.2, Int.one_pow, Nat.one_pow]
  split at h
  · rename_i h1
    cases h
    refine ⟨fun hb => by omega, ?_⟩
    have hp : ∀ n : Nat, (if n % 2 = 0 then (1 : Int) else -1) = (-1) ^ n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Int.pow_succ, ← ih]; split <;> split <;> omega
    have hsq : ∀ n : Nat, (-1 : Int) ^ n * (-1) ^ n = 1 := by
      intro n; rw [← hp]; split <;> rfl
    simp [Q.ofInt, Canonical, h1.1, h1.2, hp, hsq, Int.one_pow, Nat.one_pow]
  split at h
  · rename_i hb
    split at h
    · cases h
    · rename_i hle; exact ⟨fun _ => Nat.le_of_not_lt hle, tail h⟩
  · rename_i hb; exact ⟨fun hb' => absurd hb' hb, tail h⟩
end Solidity.Frontend.ValidatorsExercised
