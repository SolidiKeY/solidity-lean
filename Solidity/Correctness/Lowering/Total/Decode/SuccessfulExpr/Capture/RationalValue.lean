import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Rational

/-! Evaluation of a captured rational initializer against its Source rational value. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Syn Typed)
open ArithmeticInference

variable (C : Contract) [FreshNames]

/-- `v` denotes the integer `n` in every state. -/
def DenotesInt {Γ : Ctx} {p : PrimTy} (v : Val C Γ p) (n : Int) : Prop :=
  ∀ σ : State C Γ, ∃ h, Val.evalT σ v = .ok (PrimTy.ofLit p n h)

/-- `v` denotes `n`, or reverts, in every state. -/
def DenotesIntOrReverts {Γ : Ctx} {p : PrimTy} (v : Val C Γ p) (n : Int) : Prop :=
  ∀ σ : State C Γ, (∃ h, Val.evalT σ v = .ok (PrimTy.ofLit p n h)) ∨
    Val.evalT σ v = .error .revert

omit [FreshNames] in
theorem litAt_ok {Γ : NCtx} {p : PrimTy} {n : Int} {w : Simple C Γ.ctx p}
    (h : litAt C Γ p n = .ok w) : ∃ hr, w = .lit n hr := by
  unfold litAt at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h <;> cases h

omit [FreshNames] in
private theorem simple_lit_denotes {Γ : NCtx} {k : PrimTy} {n : Int}
    {w : Simple C Γ.ctx k} (hl : litAt C Γ k n = .ok w) :
    DenotesInt C (Val.simple w) n := by
  obtain ⟨hr, rfl⟩ := litAt_ok C hl
  intro σ
  exact ⟨hr, rfl⟩

omit [FreshNames] in
private theorem simple_bind_denotes (Γ : NCtx) (k : PrimTy) (n : Int)
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : (litAt C Γ k n >>= fun w => Except.ok (TExpr.val k (.simple w))) = .ok t)
    (hv : t.toVal? = some ⟨p, v⟩) : DenotesInt C v n := by
  cases hl : litAt C Γ k n with
  | error err => rw [hl] at hs; cases hs
  | ok w =>
    rw [hl] at hs
    cases hs
    cases hv
    exact simple_lit_denotes C hl

/-- A binary rational tree synthesizes the literal of its exact integer quotient. -/
theorem rational_synth_bin_denotes (Γ : NCtx) (op : BinOp) (a b : RawExpr) {an ad : Int}
    (raw : (RawExpr.binop op a b).constRat? = some (an, ad))
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : synth C Γ (.binop op a b) = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    ad ≠ 0 ∧ an % ad = 0 ∧ DenotesInt C v (an / ad) := by
  have allowed : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div := by
    cases ha : a.constRat? <;> cases hb : b.constRat? <;>
      cases op <;> simp_all [RawExpr.constRat?]
  rw [synth] at hs <;> try (intro h; rcases allowed with rfl | rfl | rfl | rfl <;> contradiction)
  simp only [raw] at hs
  split at hs
  · cases hs
  · rename_i integral
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at integral
    refine ⟨integral.1, integral.2, ?_⟩
    split at hs
    · exact simple_bind_denotes C Γ .int _ hs hv
    · exact simple_bind_denotes C Γ .uint _ hs hv

omit [FreshNames] in
theorem DenotesInt.orReverts {Γ : Ctx} {p : PrimTy} {v : Val C Γ p} {n : Int}
    (h : DenotesInt C v n) : DenotesIntOrReverts C v n :=
  fun σ => Or.inl (h σ)

/-- A rational tree other than a negated compound: a numeral, a negated numeral
or a folded binary operation. -/
def RationalLeaf : RawExpr → Prop
  | .unop .neg (.num _) => True
  | .unop _ _ => False
  | _ => True

/-- Synthesis of a successful raw rational tree: the quotient is exact, and
the value denotes it. A numeral, negated numeral or folded binary operation is
a literal of that integer; a negated compound negates its child at runtime,
which reverts when an intermediate value leaves the `int256` range. -/
theorem rational_synth_denotes (Γ : NCtx) (e : RawExpr) {an ad : Int}
    (raw : e.constRat? = some (an, ad)) {t : TExpr C Γ.ctx} {p : PrimTy}
    {v : Val C Γ.ctx p} (hs : synth C Γ e = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    ad ≠ 0 ∧ an % ad = 0 ∧ DenotesIntOrReverts C v (an / ad) ∧
      (RationalLeaf e → DenotesInt C v (an / ad)) := by
  cases e with
  | num n =>
    simp only [RawExpr.constRat?, Option.some.injEq, Prod.mk.injEq] at raw
    obtain ⟨rfl, rfl⟩ := raw
    rw [synth] at hs
    have h := simple_bind_denotes C Γ .uint (n : Int) hs hv
    simp only [Int.ediv_one] at h ⊢
    exact ⟨by decide, Int.emod_one _, h.orReverts, fun _ => h⟩
  | binop op a b =>
    obtain ⟨nz, dv, h⟩ := rational_synth_bin_denotes C Γ op a b raw hs hv
    exact ⟨nz, dv, h.orReverts, fun _ => h⟩
  | unop op a =>
    cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
    by_cases numeral : ∃ n, a = .num n
    · obtain ⟨n, rfl⟩ := numeral
      simp only [RawExpr.constRat?, bind, Option.bind, pure, Option.some.injEq,
        Prod.mk.injEq] at raw
      obtain ⟨rfl, rfl⟩ := raw
      rw [synth] at hs
      have h := simple_bind_denotes C Γ .int (-(n : Int)) hs hv
      simp only [Int.ediv_one] at h ⊢
      exact ⟨by decide, Int.emod_one _, h.orReverts, fun _ => h⟩
    · have notnum : ∀ n, a ≠ .num n := fun n eq => numeral ⟨n, eq⟩
      cases ra : a.constRat? with
      | none => simp only [ra, bind, Option.bind, reduceCtorEq] at raw
      | some pair =>
        obtain ⟨na, da⟩ := pair
        simp only [ra, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at raw
        obtain ⟨rfl, rfl⟩ := raw
        rw [synth] at hs <;> try (intro n _ hn; exact notnum n hn)
        simp only [bind, Except.bind] at hs
        split at hs
        · cases hs
        · rename_i ta hta
          split at hs
          · rename_i pa va hva
            split at hs
            · rename_i acc
              cases pa <;> try exact absurd acc (by decide)
              cases hs
              cases hv
              obtain ⟨nz, dv, inner, _⟩ := rational_synth_denotes Γ a ra hta hva
              have dvd : da ∣ na := Int.dvd_of_emod_eq_zero dv
              rw [Int.neg_ediv_of_dvd dvd]
              refine ⟨nz, Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr dvd), ?_, ?_⟩
              · intro σ
                rcases inner σ with ⟨h, eq⟩ | eq
                · by_cases r : PrimTy.int.inRange (-(na / da)) = true
                  · left
                    refine ⟨r, ?_⟩
                    simp only [Val.evalT, eq, bind, Except.bind]
                    show TRes.ofOpt (PrimTy.int.ofInt? (-(na / da))) = _
                    simp only [PrimTy.ofInt?, r, dite_true, TRes.ofOpt]
                    rfl
                  · right
                    simp only [Val.evalT, eq, bind, Except.bind]
                    show TRes.ofOpt (PrimTy.int.ofInt? (-(na / da))) = _
                    simp only [PrimTy.ofInt?, r, Bool.false_eq_true, dite_false, TRes.ofOpt]
                · right
                  simp only [Val.evalT, eq, bind, Except.bind]
              · intro leaf
                cases a <;> first | exact absurd rfl (notnum _) | exact leaf.elim
            · cases hs
          · cases hs
  | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw

omit [FreshNames] in
/-- The exact quotient of a raw rational fraction is the Source rational's numerator
over its denominator. -/
theorem rational_quotient_num {an ad : Int} (nz : ad ≠ 0) (dv : an % ad = 0)
    {q : Source.Q} (cross : q.num * ad = an * (q.den : Int)) :
    q.num = an / ad * (q.den : Int) := by
  apply Int.eq_of_mul_eq_mul_left nz
  rw [Int.mul_comm ad q.num, cross, ← Int.mul_assoc, Int.mul_comm ad,
    Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero dv)]

/-- A successful rational capture either keeps the expression, or declares a
fresh local whose initializer denotes the exact integer the Source rational
folds to: a literal for a numeral, negated numeral or folded binary operation,
and otherwise that integer or a revert. Source inference of the child is the
actual one, or its refusal. -/
theorem capture_rational_initializer (S : Source.Ctx) (T : Tables) (e : RawExpr)
    {an ad : Int} (raw : e.constRat? = some (an, ad))
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    (out = ([], e) ∧ locals' = locals ∧ next' = next) ∨
      ∃ p v, out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))],
          .name (toString (Var.fresh "se" next))) ∧
        ad ≠ 0 ∧ an % ad = 0 ∧ DenotesIntOrReverts C v (an / ad) ∧
        (RationalLeaf e → DenotesInt C v (an / ad)) ∧
        ∃ s, T.expr e = some s ∧
          ((∃ q, fold e = some q ∧ q.num = an / ad * (q.den : Int) ∧
              ∃ d : Source.Typed S s (.rational q), Source.Typed.infer S s = some ⟨_, d⟩) ∨
            Source.Typed.infer S s = none) := by
  obtain ⟨_, _, _, outcome, _, s, spelling, inference⟩ :=
    capture_rational_source_value C S T e raw run
  cases outcome with
  | kept => exact Or.inl ⟨rfl, rfl, rfl⟩
  | scalar p v child fresh =>
    obtain ⟨t, synthesized, value⟩ := child
    obtain ⟨nz, dv, denotes, leaf⟩ :=
      rational_synth_denotes C locals.toNCtx e raw synthesized value
    refine Or.inr ⟨p, v, rfl, nz, dv, denotes, leaf, s, spelling, ?_⟩
    rcases inference with ⟨q, folded, cross, d, child⟩ | refused
    · exact Or.inl ⟨q, folded, rational_quotient_num nz dv cross, d, child⟩
    · exact Or.inr refused
  | storage R path child fresh =>
    obtain ⟨_, _, impossible⟩ := rational_synth_value C locals.toNCtx e raw child
    cases impossible
  | memory R path child fresh =>
    obtain ⟨_, _, impossible⟩ := rational_synth_value C locals.toNCtx e raw child
    cases impossible

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
