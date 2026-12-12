import Solidity.Calculus.SpecUnbounded
import Solidity.Examples.Tactics.SpecArithReading

namespace Solidity.Examples.Tactics.SpecUnbounded

open Solidity.Tools
open Solidity.Examples.Tactics.SpecArithReading
open Solidity.Examples.Benchmark.SolkeyOz.OZMath (OZMath)

theorem add_eq_and_xor (a b : Nat) : a + b = 2 * (a &&& b) + (a ^^^ b) := by
  induction a using Nat.strongRecOn generalizing b with
  | _ a ih =>
    by_cases h : a = 0
    · subst h; simp
    · have := ih (a / 2) (by omega) (b / 2)
      rw [← Nat.and_div_two, ← Nat.xor_div_two] at this
      have h1 := Nat.and_mod_two_eq_one (a := a) (b := b)
      have h2 := Nat.xor_mod_two_eq_one (a := a) (b := b)
      omega

theorem average_fact (x y v : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ x + y - v * 2)
    (h1 : x + y - v * 2 < 2) :
    Semantics.uintBitwise (· &&& ·) x y + (Semantics.uintBitwise (· ^^^ ·) x y).tdiv 2 = v := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have := add_eq_and_xor a b
  simp only [Semantics.uintBitwise_natCast]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

section
local instance : InContract := ⟨OZMath⟩
open scoped Scoped

theorem tryAdd_int_valid : ⊢ spec_int!{ tryAdd } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_close

theorem average_int_valid : ⊢ spec_int!{ average } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_prep
  apply average_fact <;> assumption

theorem ceilDiv_int_valid : ⊢ spec_int!{ ceilDiv } := by
  sol_prove (steps := 128)
  all_goals sol_leaf
  all_goals sol_spec_prep
  all_goals rename_i a _ _ b _ _ _ _ _ hb _ _ _ _ _ _ _ _ _ _ _ _ n _ _ hbody _ _
  all_goals simp only [Bool.cond_eq_ite, decide_eq_true_eq] at hbody
  all_goals (repeat' split at hbody)
  all_goals try omega
  · have hval := congrArg (Option.map (·.val)) hbody
    simp only [Option.map_some, Option.some.injEq] at hval
    omega
  all_goals
    have hq : (a - 1).tdiv b = (a - 1) / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
    have h1 := Int.mul_ediv_add_emod (a - 1) b
    have h2 := Int.emod_nonneg (a - 1) (show b ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (a - 1) hb
    have h4 : 0 ≤ (a - 1) / b := Int.ediv_nonneg (by omega) (by omega)
    have h5 : (a - 1) / b ≤ a - 1 := Int.ediv_le_self _ (by omega)
    rw [Int.mul_comm] at h1
    have e1 : 0 ≤ a - 1 ∧ a - 1 < Semantics.uintBound := by
      simp only [Semantics.uintBound]; omega
    have e2 : 0 ≤ (a - 1) / b ∧ (a - 1) / b < Semantics.uintBound := by
      simp only [Semantics.uintBound]; omega
    have e3 : 0 ≤ (a - 1) / b + 1 ∧ (a - 1) / b + 1 < Semantics.uintBound := by
      simp only [Semantics.uintBound]; omega
    have e4 : 0 ≤ (a - 1) / b + 1 ∧ (a - 1) / b + 1 <
        115792089237316195423570985008687907853269984665640564039457584007913129639936 := by omega
    simp only [Option.bind_some, CloseS.ofInt?_uint, CloseS.uintOf_val', e1, and_self, if_true, hq, e2,
      e4]
      at hbody
    have hval := congrArg (Option.map (·.val)) hbody
    simp only [Option.map_some, Option.some.injEq, CloseS.uintOf_val', e3, and_self,
      if_true] at hval
    subst hval
    simp only [Int.add_mul, Int.add_sub_cancel]
    omega
end

end Solidity.Examples.Tactics.SpecUnbounded
