import Lean.Elab.Command
import Solidity.Language.FixedPoint.Conformance
import Solidity.Language.FixedPoint.Storage

/-!
# Fixed-point hunt: `Solidity/Language/FixedPoint/`

No theorem of `Abi`, `Laws`, `Literals` or `Storage` was found false; `Conformance` holds only
runs, whose literal and mobile-type rules are attacked through `Literals`. Each attack below is a
theorem that refutes it, or a pinned run that shows what the model answers where the attack
looks like a defect.

| Attack | Outcome |
|---|---|
| Dividing and multiplying back, in either order, increases a magnitude | refuted for checked operations: `div_mul_no_gain`, `mul_div_no_gain` |
| Rounding depends on the sign | refuted for checked `*` and `/`: `mul_neg_symm`, `div_neg_symm`; it is toward zero, so a negative result rounds up: `not_floor` |
| Scale lost by the order of implicit conversions | refuted: `implicit_trans` |
| Common type depends on the order of the operands | refuted for two typed operands: `common?_comm`; true with a fractional literal, as in solc: `literal_operand_order` |
| Two explicit conversions differ from one | refuted if digits only drop and the middle value fits: `explicit_two_steps`; without either condition they can differ: `explicit_two_steps_needs_range`, `explicit_two_steps_needs_digits` |
| A type that cannot hold `1.0` | no wrong checked result: `inc_overflow`, `div_self_overflow`, `inc_without_one`; unchecked `x++` can leave `x` as it is: `inc_unchecked_noop` |
| Signed minimum | refuted: `neg_least`, `least_div_neg_one`, `least_mod_neg_ulp`, `least_words` |
| Implicit literal conversion | refuted: `ofRat?_implicit`; surprising but as in solc: `mobile_sign`, `literal_unbounded`; constants and values differ: `folding_is_exact` |
| Explicit literal conversion | the model refuses what solc accepts: `explicit_literal_refused` |
| ABI against storage | refuted: `encode_low_bits`, `store_encodePacked`, `calldata_storage_return` |
| Words read at another scale | the words do not tell: `words_carry_no_type`; the type names do: `name_injective` |

**Outside source.** solc 0.8.38 generates no code for fixed point ("Not yet implemented -
FixedPointType"), so arithmetic, conversion of values and encoding have no outside run; its type
checker does decide literals and mobile types. It names `ufixed256x77` for `2/3` and
`fixed256x76` for `-2/3`. It accepts `10^1240` written out in digits, and refuses to add `0` to it. It accepts `x * 0.5` and refuses `0.5 * x`.

**Deviations, both on the safe side.** solc accepts `ufixed8x1(100.5)`, which does not fit; the
model gives it no value. solc converts `fixed8x3` to `ufixed8x3` implicitly, which loses negative
values; the model refuses that (`Fx.solc_lossy` in `Language/FixedPoint.lean`).

**A limit, not proved here.** solc refuses the same number spelled `1e1240` ("Invalid literal
value"). `CExpr.lit` holds a rational, not a spelling, so the caller must refuse that spelling.

The hunt adds no entry to the catalogue of `Solidity.Goals.soundnessRedTeam`, which lists defects.
-/

namespace Solidity.HuntFixedPoint

open Solidity.Language.FixedPoint Solidity.Language.FixedPoint.Fx

variable {t t' u : FxTy}

/-! ## Rounding direction -/

/-- `(a / b) * b` is never larger than `a` in magnitude, for all signs. -/
theorem div_mul_no_gain {a b q r : Fx t} (h1 : div .checked a b = .ok q)
    (h2 : mul .checked q b = .ok r) : r.1.natAbs ≤ a.1.natAbs := by
  have hb : b.1 ≠ 0 := (div_trunc h1).1
  simp only [div, hb, if_false] at h1
  have hs : 0 < t.scale.natAbs := Int.natAbs_pos.mpr (Int.ne_of_gt t.scale_pos)
  rw [result_checked_val h2, result_checked_val h1, Int.natAbs_tdiv, Int.natAbs_mul,
    Int.natAbs_tdiv, Int.natAbs_mul]
  exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.div_mul_le_self _ _)
    (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- `(a * b) / b` is never larger than `a` in magnitude, for all signs. -/
theorem mul_div_no_gain {a b p r : Fx t} (h1 : mul .checked a b = .ok p)
    (h2 : div .checked p b = .ok r) : r.1.natAbs ≤ a.1.natAbs := by
  have hb : b.1 ≠ 0 := (div_trunc h2).1
  simp only [div, hb, if_false] at h2
  rw [result_checked_val h2, result_checked_val h1, Int.natAbs_tdiv, Int.natAbs_mul,
    Int.natAbs_tdiv, Int.natAbs_mul]
  exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.div_mul_le_self _ _)
    (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- Negating a factor negates the rounded product: neither sign is favoured. -/
theorem mul_neg_symm {a a' b r r' : Fx t} (ha : neg .checked a = .ok a')
    (h : mul .checked a b = .ok r) (h' : mul .checked a' b = .ok r') : r'.1 = -r.1 := by
  rw [result_checked_val h', result_checked_val h, result_checked_val ha, Int.neg_mul,
    Int.neg_tdiv]

/-- Negating the dividend negates the rounded quotient. -/
theorem div_neg_symm {a a' b r r' : Fx t} (ha : neg .checked a = .ok a')
    (h : div .checked a b = .ok r) (h' : div .checked a' b = .ok r') : r'.1 = -r.1 := by
  have hb : b.1 ≠ 0 := (div_trunc h).1
  simp only [div, hb, if_false] at h h'
  rw [result_checked_val h', result_checked_val h, result_checked_val ha, Int.neg_mul,
    Int.neg_tdiv]

/-- `-0.01 * 0.50` is `0`, where rounding down would give `-0.01`: a small debt vanishes. -/
theorem not_floor :
    (mul .checked (⟨-1, by decide⟩ : Fx fixed16x2) ⟨50, by decide⟩).toOption.map Subtype.val =
      some 0 ∧ (-1 * 50 : Int) / fixed16x2.scale = -1 := by decide

/-! ## Scale mismatch -/

/-- Lossless conversion composes. -/
theorem subsumes_trans (h1 : t.subsumes u = true) (h2 : u.subsumes t' = true) :
    t.subsumes t' = true := by
  refine FxTy.subsumes_iff.mpr fun a => ⟨implicit h2 (implicit h1 a), ?_⟩
  have e1 : a.1 * u.scale = (implicit h1 a).1 * t.scale := implicit_sameValue h1 a
  have e2 : (implicit h1 a).1 * t'.scale = (implicit h2 (implicit h1 a)).1 * u.scale :=
    implicit_sameValue h2 _
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt u.scale_pos)
  rw [Int.mul_right_comm, e1, Int.mul_right_comm, e2, Int.mul_right_comm]

/-- Converting implicitly through a middle type gives the direct conversion. -/
theorem implicit_trans (h1 : t.subsumes u = true) (h2 : u.subsumes t' = true) (a : Fx t) :
    implicit h2 (implicit h1 a) = implicit (subsumes_trans h1 h2) a := by
  have hd1 : t.digits ≤ u.digits := by
    simp only [FxTy.subsumes, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1
  have hd2 : u.digits ≤ t'.digits := by
    simp only [FxTy.subsumes, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1
  apply Subtype.ext
  simp only [implicit]
  rw [Int.mul_assoc, ← Int.pow_add]
  congr 2
  omega

/-- Two types that convert to each other implicitly are the same type. -/
theorem implicitOK_antisymm (h : t.implicitOK t' = true) (h' : t'.implicitOK t = true) :
    t = t' := by
  simp only [FxTy.implicitOK, FxTy.solcImplicit, FxTy.subsumes, FxTy.inRange, Bool.and_eq_true,
    decide_eq_true_eq] at h h'
  obtain ⟨⟨⟨⟨hd, hb⟩, _⟩, _⟩, ⟨_, hl, _⟩, _⟩ := h
  obtain ⟨⟨⟨⟨hd', hb'⟩, _⟩, _⟩, ⟨_, hl', _⟩, _⟩ := h'
  have ed : t.digits = t'.digits := Nat.le_antisymm hd hd'
  have eb : t.bits = t'.bits := Nat.le_antisymm hb hb'
  simp only [ed, Nat.sub_self, Int.pow_zero, Int.mul_one] at hl hl'
  have hp := t.half_pos
  have hp' := t'.half_pos
  have es : t.signed = t'.signed := by
    simp only [FxTy.lo] at hl hl'
    cases hs : t.signed <;> cases hs' : t'.signed <;>
      simp only [hs, hs', Bool.false_eq_true, if_false, if_true] at hl hl' ⊢ <;> omega
  cases t; cases t'
  simp only at ed eb es
  subst ed eb es
  rfl

/-- The common type of two typed operands does not depend on their order. -/
theorem common?_comm (t t' : FxTy) : FxTy.common? t t' = FxTy.common? t' t := by
  unfold FxTy.common?
  by_cases h : t.implicitOK t' = true <;> by_cases h' : t'.implicitOK t = true <;>
    simp only [h, h', if_true, if_false, Bool.false_eq_true]
  exact congrArg some (implicitOK_antisymm h h')

/-- Dropping digits in two steps truncates as in one, if the middle value fits its type. -/
theorem explicit_two_steps (a : Fx t) (h1 : t'.digits ≤ u.digits) (h2 : u.digits ≤ t.digits)
    (hr : u.inRange (rescale t.digits u.digits a.1) = true) :
    explicit t' (explicit u a) = explicit t' a := by
  simp only [explicit, wrap, wrapInt_of_inRange hr, rescale_rescale_down _ _ _ h1 h2]

/-- Without that premise the middle type wraps: `300.00` becomes `18`. -/
theorem explicit_two_steps_needs_range :
    (explicit ⟨false, 16, 0, by decide⟩ (explicit ⟨false, 8, 1, by decide⟩
      (⟨30000, by decide⟩ : Fx ufixed16x2))).1 = 18 ∧
    (explicit ⟨false, 16, 0, by decide⟩ (⟨30000, by decide⟩ : Fx ufixed16x2)).1 = 300 := by
  decide

/-- Nor may the middle type drop digits that the last one keeps: `1.23` becomes `1.00`, although
the middle value `1` fits. -/
theorem explicit_two_steps_needs_digits :
    (explicit ufixed16x2 (explicit ⟨false, 16, 0, by decide⟩
      (⟨123, by decide⟩ : Fx ufixed16x2))).1 = 100 := by decide

/-- A fractional literal is an operand on the right of a typed one, not on its left. -/
theorem literal_operand_order :
    litCommon? ufixed16x2 (mkRat 1 2) = some ufixed16x2 ∧
    litCommonRev? (mkRat 1 2) ufixed16x2 = none := by decide +kernel

/-! ## Extreme widths -/

/-- In an unsigned type that cannot hold `1.0`, checked `x++` always overflows. -/
theorem inc_overflow (hs : t.signed = false) (h : t.inRange t.scale = false) (a : Fx t) :
    inc .checked a = .error .overflow := by
  have ha := a.2
  have hp := t.scale_pos
  apply result_checked_overflow
  simp only [FxTy.inRange, FxTy.lo, hs, Bool.false_eq_true, if_false, Bool.and_eq_true,
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at ha h ⊢
  omega

/-- In a type that cannot hold `1.0`, checked `x / x` overflows for every nonzero `x`. -/
theorem div_self_overflow (h : t.inRange t.scale = false) (a : Fx t) (ha : a.1 ≠ 0) :
    div .checked a a = .error .overflow := by
  simp only [div, ha, if_false, Int.mul_tdiv_cancel_left _ ha]
  exact result_checked_overflow h

/-- `fixed40x12` cannot hold `1.0`, yet `x++` takes `-0.5` to `0.5`: the exact sum fits. -/
theorem inc_without_one :
    FxTy.inRange ⟨true, 40, 12, by decide⟩ (10 ^ 12) = false ∧
    (inc .checked (⟨-(5 * 10 ^ 11), by decide⟩ : Fx ⟨true, 40, 12, by decide⟩)).toOption.map
      Subtype.val = some (5 * 10 ^ 11) := by decide +kernel

/-- With at least as many digits as bits, `2^bits` divides the scale, so unchecked `x++` is the
identity. This is the wrapping the model documents, not a wrong sum. -/
theorem inc_unchecked_noop (h : t.bits ≤ t.digits) (a : Fx t) : inc .unchecked a = .ok a := by
  have hd : (2 : Int) ^ t.bits ∣ t.scale := by
    refine ⟨2 ^ (t.digits - t.bits) * 5 ^ t.digits, ?_⟩
    have hn : (10 : Nat) ^ t.digits = 2 ^ t.digits * 5 ^ t.digits := by rw [← Nat.mul_pow]
    rw [← Int.mul_assoc, ← Int.pow_add, Nat.add_sub_cancel' h, FxTy.scale]
    simpa only [Int.natCast_mul, Int.natCast_pow] using congrArg (Nat.cast (R := Int)) hn
  obtain ⟨k, hk⟩ := hd
  have hw : wrapInt t (a.1 + t.scale) = a.1 := by
    rw [← wrapInt_emod_eq, hk, Int.add_mul_emod_self_left, wrapInt_emod_eq,
      wrapInt_of_inRange a.2]
  exact congrArg Except.ok (Subtype.ext hw)

/-! ## Signed minimum -/

/-- The least value of a type. -/
def least (t : FxTy) : Fx t := ⟨t.lo, t.lo_inRange⟩

/-- The negation of a signed minimum is out of range, at every width. -/
theorem neg_lo_overflow (hs : t.signed = true) : t.inRange (-t.lo) = false := by
  simp only [FxTy.inRange, FxTy.lo, FxTy.hi, hs, if_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

/-- The negation of a signed minimum wraps to the minimum. -/
theorem wrap_neg_lo (hs : t.signed = true) : wrapInt t (-t.lo) = t.lo := by
  have hp := t.pow_bits
  have e : -t.lo = t.lo + 2 ^ t.bits := by simp only [FxTy.lo, hs, if_true]; omega
  rw [e, ← wrapInt_emod_eq, Int.add_emod_right, wrapInt_emod_eq, wrapInt_of_inRange t.lo_inRange]

/-- Negating the signed minimum overflows when checked and gives it back when unchecked. -/
theorem neg_least (hs : t.signed = true) :
    neg .checked (least t) = .error .overflow ∧ neg .unchecked (least t) = .ok (least t) :=
  ⟨result_checked_overflow (neg_lo_overflow hs),
    congrArg Except.ok (Subtype.ext (wrap_neg_lo hs))⟩

/-- So does dividing it by `-1.0`. -/
theorem least_div_neg_one (hs : t.signed = true) {b : Fx t} (hb : b.1 = -t.scale) :
    div .checked (least t) b = .error .overflow ∧ div .unchecked (least t) b = .ok (least t) := by
  have hp := t.scale_pos
  have h0 : -t.scale ≠ 0 := by omega
  have e : (t.lo * t.scale).tdiv (-t.scale) = -t.lo := by
    rw [Int.tdiv_neg, Int.mul_tdiv_cancel _ (by omega)]
  simp only [div, hb, h0, if_false, least, e]
  exact ⟨result_checked_overflow (neg_lo_overflow hs),
    congrArg Except.ok (Subtype.ext (wrap_neg_lo hs))⟩

/-- Its remainder by the least negative value is zero and does not panic. -/
theorem least_mod_neg_ulp {b : Fx t} (hb : b.1 = -1) (m : Mode) :
    mod m (least t) b = .ok (zero t) := by
  rw [mod_eq m _ b (by omega)]
  exact congrArg Except.ok (Subtype.ext (by simp only [hb, Int.tmod_neg, Int.tmod_one, zero]))

/-- The signed minimum in words: sign-extended in the ABI; at 256 bits, the top
bit alone; the word `128` is
no `fixed8x1`; and storing it at byte 1 leaves byte 0 alone. -/
theorem least_words :
    (encode (least fixed8x1)).val = 2 ^ 256 - 2 ^ 7 ∧
    (encode (least ⟨true, 256, 80, by decide⟩)).val = 2 ^ 255 ∧
    decodeV2 fixed8x1 ⟨2 ^ 7, by decide⟩ = none ∧
    (store ⟨0xabcd, by decide⟩ 1 (by decide) (least fixed8x1)).val = 0x80cd := by
  decide +kernel

/-- The premises used above are met: `ufixed8x3` for `inc_overflow` and `div_self_overflow`,
`ufixed8x8` for `inc_unchecked_noop` (with one run), `fixed8x1` for `least_div_neg_one`. -/
theorem premises_hold :
    ufixed8x3.inRange ufixed8x3.scale = false ∧ ufixed8x3.signed = false ∧
    FxTy.bits ⟨false, 8, 8, by decide⟩ ≤ FxTy.digits ⟨false, 8, 8, by decide⟩ ∧
    (inc .unchecked (⟨7, by decide⟩ : Fx ⟨false, 8, 8, by decide⟩)).toOption.map Subtype.val =
      some 7 ∧
    fixed8x1.signed = true ∧ fixed8x1.inRange (-fixed8x1.scale) = true := by decide

/-! ## Literal conversion -/

/-- A literal converted and then widened is the literal converted to the wider type. -/
theorem ofRat?_implicit (h : t.subsumes t' = true) {q : Rat} {a : Fx t}
    (ha : ofRat? t q = some a) : ofRat? t' q = some (implicit h a) := by
  apply ofRat?_eq_some_iff.mpr
  have e1 : a.1 * q.den = q.num * t.scale := ofRat?_eq_some_iff.mp ha
  have e2 : a.1 * t'.scale = (implicit h a).1 * t.scale := implicit_sameValue h a
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt t.scale_pos)
  rw [Int.mul_right_comm, ← e2, Int.mul_right_comm, e1, Int.mul_right_comm]

/-- The constant `1 / 3 * 3` is `1`; the same operations on `ufixed16x2` values give `0.99`. -/
theorem folding_is_exact :
    CExpr.eval (.mul (.div (.lit 1) (.lit 3)) (.lit 3)) = some 1 ∧
    ((div .checked (⟨100, by decide⟩ : Fx ufixed16x2) ⟨300, by decide⟩).toOption.bind
      fun q => (mul .checked q ⟨300, by decide⟩).toOption).map Subtype.val = some 99 := by
  decide +kernel

/-- The mobile types of `2/3` and `-2/3` have different digits (solc's too), so the two constants
are rounded at different places. -/
theorem mobile_sign :
    Conformance.sig (mobileFx? (mkRat 2 3)) = some (false, 256, 77) ∧
    Conformance.sig (mobileFx? (mkRat (-2) 3)) = some (true, 256, 76) := by decide +kernel

/-- The size bound (`log2 ≤ 4096`, so at most 4097 bits, for numerator and denominator) is checked on
results of binary operations, not on a literal or its negation. -/
theorem literal_unbounded :
    CExpr.eval (.div (.lit (mkRat (10 ^ 1240) 1)) (.lit (mkRat (10 ^ 1200) 1))) =
      some (mkRat (10 ^ 40) 1) ∧
    (CExpr.eval (.neg (.lit (mkRat (10 ^ 1240) 1)))).isSome = true ∧
    CExpr.eval (.add (.lit (mkRat (10 ^ 1240) 1)) (.lit 0)) = none := by decide +kernel

/-- `ufixed8x1(100.5)` has no value, as `100.5` does not fit; converting the literal's mobile type
`ufixed16x1`, which is solc's route, wraps to `23.7`. -/
theorem explicit_literal_refused :
    explicitRat? ⟨false, 8, 1, by decide⟩ (mkRat 201 2) = none ∧
    (mobileConst? (mkRat 201 2)).map (fun c =>
      (c.1.bits, c.1.digits, (explicit ⟨false, 8, 1, by decide⟩ c.2).1)) = some (16, 1, 237) := by
  decide +kernel

/-! ## ABI and storage round trips -/

/-- The low bits of the ABI word are the bits that storage keeps. -/
theorem encode_low_bits (a : Fx t) : ((encode a).val : Int) % 2 ^ t.bits = toBits a := by
  have hd : (2 : Int) ^ t.bits ∣ 2 ^ 256 :=
    ⟨2 ^ (256 - t.bits), by rw [← Int.pow_add, Nat.add_sub_cancel' t.bits_le]⟩
  rw [encode_val]
  exact Int.emod_emod_of_dvd a.1 hd

/-- The stored bytes are the packed encoding. -/
theorem store_encodePacked (w : Slot) (off : Nat) (h : off + t.storageBytes ≤ 32) (a : Fx t) :
    field (store w off h a).val off t.storageBytes = beNat (encodePacked a) := by
  simp only [store, field_setField, encodePacked, beNat_beBytes, ← pow_bits_bytes,
    FxTy.storageBytes_bits]

/-- A word that coder v2 accepts comes back unchanged through any place in storage. -/
theorem calldata_storage_return {bs : List UInt8} {a : Fx t} (hd : abiDecodeV2 t bs = some a)
    (w : Slot) (off : Nat) (h : off + t.storageBytes ≤ 32) :
    abiEncode (load t (store w off h a) off) = bs := by
  rw [load_store]
  exact abiEncode_of_abiDecodeV2 hd

/-- The same bytes are `0.5` and `0.05` in the ABI, and `-0.1` and `2.55` packed or in storage. -/
theorem words_carry_no_type :
    abiEncode (⟨5, by decide⟩ : Fx ⟨false, 8, 1, by decide⟩) =
      abiEncode (⟨5, by decide⟩ : Fx ufixed8x2) ∧
    encodePacked (⟨-1, by decide⟩ : Fx fixed8x1) =
      encodePacked (⟨255, by decide⟩ : Fx ufixed8x2) ∧
    (load ufixed8x2 (store ⟨0, by decide⟩ 0 (by decide) (⟨-1, by decide⟩ : Fx fixed8x1)) 0).1 =
      255 := by decide +kernel

/-- The number a list of decimal digits denotes. -/
def number (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- Printed widths and digit counts can be read back and contain no `x`. -/
theorem number_toString : ∀ n < 257,
    number (toString n).data = n ∧ 'x' ∉ (toString n).data := by decide +kernel

/-- A string splits in one way at its first `x`. -/
theorem split_at_x : ∀ {a a' b b' : List Char}, 'x' ∉ a → 'x' ∉ a' →
    a ++ 'x' :: b = a' ++ 'x' :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: _, _, _, _, h', h => absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1)) h'
  | c :: _, [], _, _, h', _, h => absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm)) h'
  | _ :: _, _ :: _, _, _, h1, h2, h => by
    have hi := List.cons.inj h
    have ih := split_at_x (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) hi.2
    exact ⟨by rw [hi.1, ih.1], ih.2⟩

/-- Different types have different names, hence different text in a function signature. -/
theorem name_injective (h : t.name = t'.name) : t = t' := by
  have digits_lt : ∀ s : FxTy, s.digits < 257 := fun s => by
    have hv := s.valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  have hd := congrArg String.data h
  have key : t.signed = t'.signed ∧
      (toString t.bits).data ++ 'x' :: (toString t.digits).data =
        (toString t'.bits).data ++ 'x' :: (toString t'.digits).data := by
    simp only [FxTy.name, String.data_append] at hd
    cases hs : t.signed <;> cases hs' : t'.signed <;>
      simp [hs, hs'] at hd ⊢ <;> exact hd
  have b1 := number_toString t.bits (Nat.lt_succ_of_le t.bits_le)
  have b2 := number_toString t'.bits (Nat.lt_succ_of_le t'.bits_le)
  have hx := split_at_x b1.2 b2.2 key.2
  have eb : t.bits = t'.bits := by rw [← b1.1, hx.1, b2.1]
  have ed : t.digits = t'.digits := by
    rw [← (number_toString _ (digits_lt t)).1, hx.2, (number_toString _ (digits_lt t')).1]
  have es := key.1
  cases t; cases t'
  simp only at eb ed es
  subst eb ed es
  rfl

open Lean Elab Command in
run_elab do
  for target in [``explicit_two_steps_needs_digits, ``literal_operand_order,
      ``explicit_literal_refused,
      ``div_mul_no_gain, ``mul_div_no_gain, ``mul_neg_symm, ``div_neg_symm, ``not_floor,
      ``subsumes_trans, ``implicit_trans, ``implicitOK_antisymm, ``common?_comm,
      ``explicit_two_steps, ``explicit_two_steps_needs_range, ``inc_overflow,
      ``div_self_overflow, ``inc_without_one, ``inc_unchecked_noop, ``neg_lo_overflow,
      ``wrap_neg_lo, ``neg_least, ``least_div_neg_one, ``least_mod_neg_ulp, ``least_words,
      ``ofRat?_implicit, ``folding_is_exact, ``mobile_sign, ``literal_unbounded,
      ``encode_low_bits, ``store_encodePacked, ``calldata_storage_return, ``words_carry_no_type,
      ``number_toString, ``split_at_x, ``name_injective, ``premises_hold] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntFixedPoint
