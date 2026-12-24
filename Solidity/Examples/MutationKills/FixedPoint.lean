import Solidity.Language.FixedPoint.Conformance
import Solidity.Language.FixedPoint.Storage

/-!
# Mutation kills: fixed-point types

Each theorem states a property of a definition of `Language/FixedPoint.lean` or
`Language/FixedPoint/{Abi,Literals,Storage,Conformance}.lean` that is false under the
one-change mutant its docstring names, although the modules using the definition still
check under that mutant, after at most a repair of proof scripts or axiom pins (mutation
run of the protocol in `docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.FixedPoint

open Solidity.Language.FixedPoint Solidity.Language.FixedPoint.Fx

/-! ## Values, comparison and conversion -/

/-- Overflow panics with code `0x11` and division by zero with `0x12`.
Mutants: the two codes swapped; the overflow code `0`. -/
theorem panicCode_values :
    Fail.panicCode .overflow = 0x11 ∧ Fail.panicCode .divZero = 0x12 := ⟨rfl, rfl⟩

/-- `a <= b` compares the values in that order.  Mutant: it compares `b` with `a`. -/
theorem le_iff {t : FxTy} (a b : Fx t) : le a b = true ↔ a.1 ≤ b.1 := by
  simp only [le, decide_eq_true_eq]

/-- An integer type whose range is exactly the whole numbers of `t` converts to `t`
implicitly.  Mutant: `intImplicit` asks its upper bound to be strictly below `t.maxInt`. -/
theorem intImplicit_full (t : FxTy) : t.intImplicit t.minInt t.maxInt = true := by
  simp only [FxTy.intImplicit, Int.le_refl, decide_true, Bool.and_self]

/-- solc converts no type implicitly to one with fewer bits.
Mutant: `solcImplicit` without the comparison of widths. -/
theorem solcImplicit_bits {t t' : FxTy} (h : t.solcImplicit t' = true) : t.bits ≤ t'.bits := by
  simp only [FxTy.solcImplicit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- solc converts a type implicitly only to one that reaches as far below zero.
Mutant: `solcImplicit` without the comparison of lower bounds. -/
theorem solcImplicit_minInt {t t' : FxTy} (h : t.solcImplicit t' = true) :
    t'.minInt ≤ t.minInt := by
  simp only [FxTy.solcImplicit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- When the right operand's type converts to the left's, the left's is the common type.
Mutant: `common?` tries only the conversion from left to right. -/
theorem common?_left {t t' : FxTy} (h : t'.implicitOK t = true) :
    FxTy.common? t t' = some t := by
  simp only [FxTy.common?, h, if_true]

/-! ## Storage and mapping keys -/

/-- The mapping key of a negative value is its sign-extended word: `-0.1` of `fixed8x1`
has the key `2^256 - 1`.  Mutant: `keyWord` takes only the bits of the type. -/
theorem keyWord_negative : (keyWord (⟨-1, by decide⟩ : Fx fixed8x1)).val = 2 ^ 256 - 1 := by
  decide +kernel

/-- Two 16-byte values share one slot, the second one filling it to its last byte.
Mutant: `place` moves a value that would end at the end of the slot to the next one. -/
theorem place_fills_slot : place [16, 16] 0 0 = [(0, 0, 16), (0, 16, 16)] := by decide

/-- The first variable of a layout is at offset `0` of slot `0`.
Mutants: `layout` starts at offset `1`; at slot `1`. -/
theorem layout_head (t : FxTy) (ts : List FxTy) :
    (layout (t :: ts)).head? = some (0, 0, t.storageBytes) := by
  simp only [layout, List.map_cons, place, Nat.zero_add, t.storageBytes_le, if_true,
    List.head?_cons]

/-! ## Constant expressions -/

/-- A constant may have a numerator of 4097 bits and no more.
Mutant: `fitsPrecision` stops at 4096 bits. -/
theorem fitsPrecision_num :
    fitsPrecision (2 ^ 4096) = true ∧ fitsPrecision (2 ^ 4097) = false := by decide +kernel

/-- A base of more than 4097 bits is refused at every exponent.
Mutant: `fitsPrecisionExp` without its bound on the base. -/
theorem fitsPrecisionExp_base {base : Nat} (h : 4096 < base.log2) (e : Nat) :
    fitsPrecisionExp base e = false := by
  have h0 : base ≠ 0 := fun hb => by subst hb; exact absurd h (by decide)
  have h1 : base.log2 ≠ 0 := by omega
  have h2 : ¬ base.log2 ≤ 4096 := by omega
  simp only [fitsPrecisionExp, h2, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
    decide_false, Bool.false_and, Bool.or_self]

/-- The base `1` is accepted at every exponent.
Mutant: `fitsPrecisionExp` without its case for the base `1`. -/
theorem fitsPrecisionExp_one (e : Nat) : fitsPrecisionExp 1 e = true := rfl

/-- `1 ** k` is `1` for every integer `k`, however large.
Mutant: `ratPow` without its cases for the bases `1` and `-1`. -/
theorem ratPow_one (k : Int) : ratPow 1 k = some 1 := by
  have hn : ∀ n : Nat, (1 : Rat) ^ n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
  have hk : (1 : Rat) ^ k = 1 := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [Rat.zpow_natCast, hn]
    · rw [Rat.zpow_neg, Rat.zpow_natCast, hn]; decide +kernel
  simp only [ratPow, true_or, or_true, if_true, hk]
  rfl

/-- A power is refused by the size of the base's denominator too: `(1/2) ** 2048` is a
constant, `(1/2) ** 2049` is not.  Mutant: `ratPow` checks the numerator alone. -/
theorem eval_half_pow :
    (CExpr.eval (.pow (.lit (mkRat 1 2)) (.lit 2048))).isSome = true ∧
    CExpr.eval (.pow (.lit (mkRat 1 2)) (.lit 2049)) = none := by decide +kernel

/-- Unary minus negates a constant.  Mutant: `-q` evaluates to `q`. -/
theorem eval_neg_lit (q : Rat) : CExpr.eval (.neg (.lit q)) = some (-q) := rfl

/-- A constant that passed `precise` is within the precision bound (used by the next two
theorems). -/
theorem precise_fits {p q : Rat} (h : precise p = some q) : fitsPrecision q = true := by
  unfold precise at h
  split at h
  · cases h; assumption
  · cases h

/-- A difference of constants has a value only within the precision bound.
Mutant: subtraction without `precise`. -/
theorem eval_sub_fits {a b : CExpr} {q : Rat} (h : CExpr.eval (.sub a b) = some q) :
    fitsPrecision q = true := by
  simp only [CExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  exact precise_fits h

/-- A remainder of constants has a value only within the precision bound.
Mutant: remainder without `precise`. -/
theorem eval_mod_fits {a b : CExpr} {q : Rat} (h : CExpr.eval (.mod a b) = some q) :
    fitsPrecision q = true := by
  simp only [CExpr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · cases h
  · exact precise_fits h

/-! ## Literals -/

/-- The fraction `n/0` is a literal of no type.  Mutant: `ofLiteral?` answers zero. -/
theorem ofLiteral?_den_zero (t : FxTy) (n : Int) : ofLiteral? t n 0 = none := rfl

/-- The fraction `n/0` converts to no type explicitly.  Mutant: `explicitConst?` answers
zero. -/
theorem explicitConst?_den_zero (t : FxTy) (n : Int) : explicitConst? t n 0 = none := rfl

/-- The extreme constants with a mobile type: `2^256 - 1` is a `ufixed256x0` and `2^256`
has none; `-2^255` is a `fixed256x0` and `-2^255 - 1` has none.
Mutants: `maxMag` with its two bounds swapped; with either bound lower by one. -/
theorem mobileFx?_extremes :
    Conformance.sig (mobileFx? (2 ^ 256 - 1)) = some (false, 256, 0) ∧
    mobileFx? (2 ^ 256) = none ∧
    Conformance.sig (mobileFx? (-2 ^ 255)) = some (true, 256, 0) ∧
    mobileFx? (-2 ^ 255 - 1) = none := by decide +kernel

/-- The mobile type of `-0.5` is the signed `fixed8x1`.
Mutant: `Conformance.sig` reports every type as unsigned. -/
theorem mobileFx?_negative :
    Conformance.sig (mobileFx? (mkRat (-1) 2)) = some (true, 8, 1) := by decide +kernel

/-- An operand of type `ufixed8x0` and the literal `300.5` have the literal's mobile type
`ufixed16x1` in common.  Mutant: `litCommon?` answers only with the operand's type. -/
theorem litCommon?_mobile :
    Conformance.sig (litCommon? ⟨false, 8, 0, by decide⟩ (mkRat 601 2)) =
      some (false, 16, 1) := by decide +kernel

/-- solc finds no common type for an operand and a fraction when the literal does not
convert to the operand's type, nor the operand to the literal's mobile type: `ufixed256x0`
and `0.5`.  Mutant: `solcLitCommon` without the second check. -/
theorem solcLitCommon_no_conversion :
    solcLitCommon ⟨false, 256, 0, by decide⟩ (mkRat 1 2) = none := by decide +kernel

/-- An integer literal has no fixed-point mobile type for solc: `300` and an operand of type
`ufixed8x0` have no common type.  Mutant: `solcLitCommon` without its integer case. -/
theorem solcLitCommon_integer :
    solcLitCommon ⟨false, 8, 0, by decide⟩ 300 = none := by decide +kernel

end Solidity.Examples.MutationKills.FixedPoint


/-- info: 'Solidity.Examples.MutationKills.FixedPoint.panicCode_values' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.panicCode_values
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.le_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.le_iff
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.intImplicit_full' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.intImplicit_full
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.solcImplicit_bits' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.solcImplicit_bits
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.solcImplicit_minInt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.solcImplicit_minInt
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.common?_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.common?_left
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.keyWord_negative' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.keyWord_negative
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.place_fills_slot' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.place_fills_slot
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.layout_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.layout_head
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.fitsPrecision_num' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.fitsPrecision_num
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.fitsPrecisionExp_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.fitsPrecisionExp_base
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.fitsPrecisionExp_one' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.fitsPrecisionExp_one
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.ratPow_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.ratPow_one
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.eval_half_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.eval_half_pow
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.eval_neg_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.eval_neg_lit
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.precise_fits' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.precise_fits
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.eval_sub_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.eval_sub_fits
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.eval_mod_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.eval_mod_fits
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.ofLiteral?_den_zero' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.ofLiteral?_den_zero
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.explicitConst?_den_zero' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.explicitConst?_den_zero
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.mobileFx?_extremes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.mobileFx?_extremes
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.mobileFx?_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.mobileFx?_negative
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.litCommon?_mobile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.litCommon?_mobile
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.solcLitCommon_no_conversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.solcLitCommon_no_conversion
/-- info: 'Solidity.Examples.MutationKills.FixedPoint.solcLitCommon_integer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.FixedPoint.solcLitCommon_integer
