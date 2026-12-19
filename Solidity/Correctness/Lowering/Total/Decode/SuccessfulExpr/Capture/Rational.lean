import Solidity.Correctness.Lowering.Total.ArithmeticInference.Fragment
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base

/-! Actual Source inference or refusal for every successful raw rational tree. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Syn Typed)
open ArithmeticInference

/-- Raw rational success derives spelling and classifies bounded Source folding;
no child inference or Source constant-success premise is assumed. -/
theorem rational_source_cases (T : Tables) (S : Source.Ctx) (e : RawExpr)
    {an ad : Int} (raw : e.constRat? = some (an, ad)) :
    ∃ s, T.expr e = some s ∧
      ((∃ q, fold e = some q) ∨ ∃ reason, Rejects S e reason) := by
  cases folded : fold e with
  | some q =>
    obtain ⟨s, spelling, _⟩ := fold_spec (T := T) folded
    exact ⟨s, spelling, Or.inl ⟨q, rfl⟩⟩
  | none =>
    cases e with
    | num n => cases folded
    | unop op a =>
      cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
      cases childRaw : a.constRat? with
      | none => simp only [RawExpr.constRat?, childRaw, bind, Option.bind, reduceCtorEq] at raw
      | some pair =>
        obtain ⟨na, da⟩ := pair
        obtain ⟨sa, spelling, result⟩ := rational_source_cases T S a childRaw
        refine ⟨.unaryPrefix .neg sa, expr_neg.mpr ⟨sa, spelling, rfl⟩, ?_⟩
        rcases result with ⟨q, childFold⟩ | ⟨reason, rejected⟩
        · rw [fold, childFold] at folded
          cases folded
        · exact Or.inr ⟨reason, .negArg rejected⟩
    | binop op a b =>
      cases leftRaw : a.constRat? with
      | none => simp only [RawExpr.constRat?, leftRaw, bind, Option.bind, reduceCtorEq] at raw
      | some leftPair =>
        obtain ⟨na, da⟩ := leftPair
        cases rightRaw : b.constRat? with
        | none =>
          simp only [RawExpr.constRat?, leftRaw, rightRaw, bind, Option.bind, reduceCtorEq] at raw
        | some rightPair =>
          obtain ⟨nb, db⟩ := rightPair
          have familyEq : family op = some .arith := by
            cases op <;> first | rfl | (simp only [RawExpr.constRat?, leftRaw, rightRaw, bind, Option.bind, reduceCtorEq] at raw)
          obtain ⟨sa, leftSpelling, leftResult⟩ := rational_source_cases T S a leftRaw
          obtain ⟨sb, rightSpelling, rightResult⟩ := rational_source_cases T S b rightRaw
          obtain ⟨f, operator, _⟩ := binop_family familyEq
          refine ⟨f sa sb, expr_binop.mpr
            ⟨f, sa, sb, operator, leftSpelling, rightSpelling, rfl⟩, Or.inr ?_⟩
          rcases leftResult with ⟨qa, leftFold⟩ | ⟨reason, rejected⟩
          · rcases rightResult with ⟨qb, rightFold⟩ | ⟨reason, rejected⟩
            · by_cases zero : (divMod op && (STy.rational qb).isZeroConst) = true
              · exact ⟨.zeroDivisor, .bin familyEq (.const leftFold) (.const rightFold)
                  folded rfl (by simp only [binTy, zero, ↓reduceIte])⟩
              · exact ⟨.unfolded, .bin familyEq (.const leftFold) (.const rightFold)
                  folded rfl (by simp only [binTy, zero, ↓reduceIte, STy.common?,
                    STy.isConstTy, bothConst, leftFold, rightFold]; rfl)⟩
            · exact ⟨reason, .right familyEq rejected⟩
          · exact ⟨reason, .left familyEq rejected⟩
    | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp +arith

/-- Actual inference is derived for arbitrary tables; bounded-intermediate
refusals remain explicit, even when raw rational evaluation succeeds. -/
theorem rational_source_infer_cases (T : Tables) (S : Source.Ctx) (e : RawExpr)
    {an ad : Int} (raw : e.constRat? = some (an, ad)) :
    ∃ s, T.expr e = some s ∧
      ((∃ q, fold e = some q ∧ ∃ d : Typed S s (.rational q),
          Typed.infer S s = some ⟨_, d⟩) ∨ Typed.infer S s = none) := by
  obtain ⟨s, spelling, result⟩ := rational_source_cases T S e raw
  refine ⟨s, spelling, ?_⟩
  rcases result with ⟨q, folded⟩ | ⟨reason, rejected⟩
  · obtain ⟨s', spelling', constant, address, hex⟩ := fold_spec (T := T) folded
    cases Option.some.inj (spelling.symm.trans spelling')
    exact Or.inl ⟨q, folded, _, inferN_const constant address hex⟩
  · exact Or.inr ((rejected.sound spelling).2 (s.nodes.length + 1))

/-- Successful production retains its exact outcome while the rational child
is independently inferred or refused. Value and initializer correspondence
are separate obligations; this theorem does not assume their conclusions. -/
theorem capture_rational_source (C : Contract) [FreshNames] (S : Source.Ctx)
    (T : Tables) (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ Outcome C e locals next out locals' next' ∧
    ContextOutcome C e locals next out locals' next' ∧
    ∃ s, T.expr e = some s ∧
      ((∃ q, fold e = some q ∧ ∃ d : Typed S s (.rational q),
          Typed.infer S s = some ⟨_, d⟩) ∨ Typed.infer S s = none) := by
  obtain ⟨same, outcome, context⟩ := captureExpr_success C e sc locals next memo
    out locals' next' memo' run
  exact ⟨same, outcome, context, rational_source_infer_cases T S e raw⟩

/-- Actual Source folding preserves the signed raw rational value when both
computations succeed; raw success does not assume Source success. -/
private theorem rational_fold_cross (e : RawExpr) {an ad : Int} {q : Source.Q}
    (raw : e.constRat? = some (an, ad)) (source : fold e = some q) :
    q.num * ad = an * (q.den : Int) := by
  cases e with
  | num n =>
    simp only [RawExpr.constRat?, Option.some.injEq, Prod.mk.injEq] at raw
    rcases raw with ⟨rfl, rfl⟩
    have hq : q = (Source.NumLit.dec n 0 0).value := Option.some.inj source.symm
    rw [hq]
    simp [Source.NumLit.value]
  | unop op a =>
    cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
    cases ha : a.constRat? with
    | none => simp [ha] at raw
    | some pair =>
      obtain ⟨na, da⟩ := pair
      change (fold a).map Source.Q.neg = some q at source
      cases hsa : fold a with
      | none => simp [hsa] at source
      | some qa =>
        have value := rational_fold_cross a ha hsa
        simp only [ha] at raw
        rcases raw with ⟨rfl, rfl⟩
        simp only [hsa, Option.map_some, Option.some.injEq] at source
        cases source
        simpa only [Source.Q.neg, Int.neg_mul] using congrArg Neg.neg value
  | binop op a b =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some leftPair =>
      obtain ⟨na, da⟩ := leftPair
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at raw
      | some rightPair =>
        obtain ⟨nb, db⟩ := rightPair
        change foldBin op (fold a) (fold b) = some q at source
        obtain ⟨k, qa, qb, _, _, hsa, hsb⟩ := foldBin_some source
        have va := rational_fold_cross a ha hsa
        have vb := rational_fold_cross b hb hsb
        have precursor : ∃ pre : Source.Q, pre.bounded = some q ∧
            pre.num * ad = an * (pre.den : Int) := by
          cases op <;> try (simp only [RawExpr.constRat?, ha, hb,
            bind, Option.bind, reduceCtorEq] at raw)
          case add =>
            rcases raw with ⟨rfl, rfl⟩
            refine ⟨qa.add qb, ?_, ?_⟩
            · simpa only [foldBin, hsa, hsb, Option.bind_some] using source
            · simp only [Source.Q.add, Int.natCast_mul]
              calc
                _ = (qa.num * da) * (db * (qb.den : Int)) +
                    (qb.num * db) * (da * (qa.den : Int)) := by
                  simp only [Int.add_mul]; congr 1 <;> ac_rfl
                _ = (na * (qa.den : Int)) * (db * (qb.den : Int)) +
                    (nb * (qb.den : Int)) * (da * (qa.den : Int)) := by rw [va, vb]
                _ = _ := by simp only [Int.add_mul]; congr 1 <;> ac_rfl
          case sub =>
            rcases raw with ⟨rfl, rfl⟩
            refine ⟨qa.sub qb, ?_, ?_⟩
            · simpa only [foldBin, hsa, hsb, Option.bind_some] using source
            · simp only [Source.Q.sub, Source.Q.add, Source.Q.neg, Int.natCast_mul]
              calc
                _ = (qa.num * da) * (db * (qb.den : Int)) -
                    (qb.num * db) * (da * (qa.den : Int)) := by
                  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
                  congr 1 <;> ac_rfl
                _ = (na * (qa.den : Int)) * (db * (qb.den : Int)) -
                    (nb * (qb.den : Int)) * (da * (qa.den : Int)) := by rw [va, vb]
                _ = _ := by
                  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
                  congr 1 <;> ac_rfl
          case mul =>
            rcases raw with ⟨rfl, rfl⟩
            refine ⟨qa.mul qb, ?_, ?_⟩
            · simpa only [foldBin, hsa, hsb, Option.bind_some] using source
            · simp only [Source.Q.mul, Int.natCast_mul]
              calc
                _ = (qa.num * da) * (qb.num * db) := by ac_rfl
                _ = (na * (qa.den : Int)) * (nb * (qb.den : Int)) := by rw [va, vb]
                _ = _ := by ac_rfl
          case div =>
            by_cases zero : nb = 0
            · simp [zero] at raw
            · simp only [beq_iff_eq, zero, ↓reduceIte] at raw
              rcases raw with ⟨rfl, rfl⟩
              have hs : (qa.div qb).bind Source.Q.bounded = some q := by
                simpa only [foldBin, hsa, hsb, Option.bind_some] using source
              cases division : qa.div qb with
              | none => simp [division] at hs
              | some pre =>
                refine ⟨pre, ?_, ?_⟩
                · simpa only [division, Option.bind_some] using hs
                · unfold Source.Q.div at division
                  split at division
                  · cases division
                  · cases Option.some.inj division
                    simp only [Int.natCast_mul]
                    calc
                      _ = (qa.num * da) * (nb * (qb.den : Int)) * qb.num.sign := by ac_rfl
                      _ = (na * (qa.den : Int)) * (qb.num * db) * qb.num.sign := by
                        rw [va, ← vb]
                      _ = (na * db) * ((qa.den : Int) * (qb.num * qb.num.sign)) := by ac_rfl
                      _ = _ := by rw [Int.mul_sign_self]
        obtain ⟨pre, bounded, cross⟩ := precursor
        unfold Source.Q.bounded at bounded
        dsimp only at bounded
        split at bounded
        · cases Option.some.inj bounded
          let g := Nat.gcd pre.num.natAbs pre.den
          have positive : 0 < g := Nat.gcd_pos_of_pos_right _ pre.den_pos
          have numerator : pre.num / (g : Int) * g = pre.num :=
            Int.ediv_mul_cancel_of_dvd
              (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
          have denominator : ((pre.den / g : Nat) : Int) * g = pre.den := by
            simpa only [Int.natCast_mul] using
              congrArg (fun n : Nat => (n : Int))
                (Nat.div_mul_cancel (Nat.gcd_dvd_right pre.num.natAbs pre.den))
          change pre.num / (g : Int) * ad = an * ((pre.den / g : Nat) : Int)
          apply Int.eq_of_mul_eq_mul_right (a := (g : Int)) (by omega)
          calc
            _ = (pre.num / (g : Int) * g) * ad := by ac_rfl
            _ = pre.num * ad := by rw [numerator]
            _ = an * (pre.den : Int) := cross
            _ = an * (((pre.den / g : Nat) : Int) * g) := by rw [denominator]
            _ = _ := by ac_rfl
        · cases bounded
  | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp +arith

/-- A refused child cannot yield an accepted initialized declaration. -/
private theorem infer_declInit_child_refused
    (S : Source.Ctx) (L : List (String × Source.STy)) (x : String)
    {k : Source.SCtx} {t : Source.Syn .typeName} {l : Option Source.DataLoc}
    {e : Source.Syn .expr} (child : Source.Typed.infer (S.at L) e = none) :
    Source.StmtD.inferSimple S (k := k) L
      (.declVar (.varDecl t l x) (.some e)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split <;> simp only [child, Option.bind_none]
  · rfl

private theorem rational_intTy_none (C : Contract) [FreshNames] (locals : ECtx)
    (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad)) :
    intTyOf C locals e = none := by
  cases e with
  | num n => rfl
  | unop op a =>
    cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
    cases ha : a.constRat? with
    | none => simp [ha] at raw
    | some pair => exact rational_intTy_none C locals a ha
  | binop op a b =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some leftPair =>
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at raw
      | some rightPair =>
        obtain ⟨na, da⟩ := leftPair
        obtain ⟨nb, db⟩ := rightPair
        have ia := rational_intTy_none C locals a ha
        have ib := rational_intTy_none C locals b hb
        cases op <;> try (simp only [RawExpr.constRat?, ha, hb,
          bind, Option.bind, reduceCtorEq] at raw)
        all_goals change joinIT (intTyOf C locals a) (intTyOf C locals b) = none
        all_goals rw [ia, ib]; rfl
  | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw
termination_by sizeOf e
 decreasing_by all_goals subst_vars; simp +arith

private theorem rational_shape_empty (C : Contract) [FreshNames] (locals : ECtx)
    (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad)) :
    scalarShape C locals e = [] := by
  cases e with
  | num n =>
    simp [scalarShape, rawFnTyOfExpr?_other, fnTyOfExpr_other, extMember?,
      widthPath?, exprShape, placeShape, markOf?, (bytesOf?_other C locals).1]
  | unop op a =>
    cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
    simp [scalarShape, rawFnTyOfExpr?_other, fnTyOfExpr_other, extMember?,
      widthPath?, exprShape, placeShape, markOf?, (bytesOf?_other C locals).2.2.1]
  | binop op a b =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some leftPair =>
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at raw
      | some rightPair =>
        obtain ⟨na, da⟩ := leftPair
        obtain ⟨nb, db⟩ := rightPair
        cases op <;> try (simp only [RawExpr.constRat?, ha, hb,
          bind, Option.bind, reduceCtorEq] at raw)
        all_goals simp [scalarShape, rawFnTyOfExpr?_other, fnTyOfExpr_other,
          extMember?, widthPath?, exprShape, placeShape, markOf?, bytesOf?_binop]
  | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw

private theorem rational_synth_bin_primitive (C : Contract) [FreshNames] (Γ : NCtx)
    (op : BinOp) (a b : RawExpr) {an ad : Int}
    (raw : (RawExpr.binop op a b).constRat? = some (an, ad))
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : synth C Γ (.binop op a b) = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    p = .uint ∨ p = .int := by
  have allowed : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div := by
    cases ha : a.constRat? <;> cases hb : b.constRat? <;>
      cases op <;> simp_all [RawExpr.constRat?]
  rw [synth] at hs <;> try (intro h; rcases allowed with rfl | rfl | rfl | rfl <;> contradiction)
  simp only [raw] at hs
  split at hs
  · cases hs
  · split at hs
    · cases hl : litAt C Γ .int (an / ad) <;>
        simp only [hl, bind, Except.bind, pure, Except.pure] at hs
      · cases hs
      · cases hs; cases hv; exact Or.inr rfl
    · cases hl : litAt C Γ .uint (an / ad) <;>
        simp only [hl, bind, Except.bind, pure, Except.pure] at hs
      · cases hs
      · cases hs; cases hv; exact Or.inl rfl

private theorem synth_neg_nonnum_primitive (C : Contract) [FreshNames] (Γ : NCtx)
    (a : RawExpr) (notnum : ∀ n, a ≠ .num n)
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : synth C Γ (.unop .neg a) = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    p = .int := by
  rw [synth] at hs <;> try (intro n _ hn; exact notnum n hn)
  simp only [bind, Except.bind] at hs
  split at hs
  · cases hs
  · split at hs
    · rename_i q w hval
      cases q <;> simp [UnOp.accepts, UnOp.ret, pure, Except.pure] at hs
      all_goals cases hs <;> cases hv <;> rfl
    · cases hs

private theorem simple_bind_primitive (C : Contract) (Γ : NCtx) (k : PrimTy)
    (r : Except String (Simple C Γ.ctx k))
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : (r >>= fun w => Except.ok (TExpr.val k (.simple w))) = .ok t)
    (hv : t.toVal? = some ⟨p, v⟩) : p = k := by
  cases r with
  | error err => cases hs
  | ok w =>
    have ht : TExpr.val k (.simple w) = t := Except.ok.inj hs
    have hp := congrArg (fun z => z.toVal?.map Sigma.fst) ht
    dsimp only at hp
    rw [hv] at hp
    simp only [TExpr.toVal?, Option.map_some] at hp
    exact (Option.some.inj hp).symm

private theorem synth_num_primitive (C : Contract) [FreshNames] (Γ : NCtx) (n : Nat)
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : synth C Γ (.num n) = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    p = .uint := by
  apply simple_bind_primitive C Γ .uint (litAt C Γ .uint (n : Int)) ?_ hv
  rw [synth] at hs
  exact hs

private theorem synth_neg_num_primitive (C : Contract) [FreshNames] (Γ : NCtx) (n : Nat)
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : synth C Γ (.unop .neg (.num n)) = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    p = .int := by
  rw [synth] at hs
  cases hl : litAt C Γ .int (-(n : Int)) <;>
    simp only [hl, bind, Except.bind, pure, Except.pure] at hs
  · cases hs
  · cases hs; cases hv; rfl

private theorem rational_synth_primitive (C : Contract) [FreshNames] (Γ : NCtx)
    (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    {t : TExpr C Γ.ctx} {p : PrimTy} {v : Val C Γ.ctx p}
    (hs : synth C Γ e = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    p = .uint ∨ p = .int := by
  cases e with
  | num n => exact Or.inl (synth_num_primitive C Γ n hs hv)
  | binop op a b => exact rational_synth_bin_primitive C Γ op a b raw hs hv
  | unop op a =>
    cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
    by_cases numeral : ∃ n, a = .num n
    · obtain ⟨n, rfl⟩ := numeral
      exact Or.inr (synth_neg_num_primitive C Γ n hs hv)
    · exact Or.inr (synth_neg_nonnum_primitive C Γ a
        (fun n eq => numeral ⟨n, eq⟩) hs hv)
  | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw

private theorem simple_bind_value (C : Contract) (Γ : NCtx) (k : PrimTy)
    (r : Except String (Simple C Γ.ctx k)) {t : TExpr C Γ.ctx}
    (hs : (r >>= fun w => Except.ok (TExpr.val k (.simple w))) = .ok t) :
    ∃ p v, t = TExpr.val p v := by
  cases r with
  | error err => cases hs
  | ok w => exact ⟨k, .simple w, (Except.ok.inj hs).symm⟩

private theorem synth_neg_nonnum_value (C : Contract) [FreshNames] (Γ : NCtx)
    (a : RawExpr) (notnum : ∀ n, a ≠ .num n) {t : TExpr C Γ.ctx}
    (hs : synth C Γ (.unop .neg a) = .ok t) : ∃ p v, t = TExpr.val p v := by
  rw [synth] at hs <;> try (intro n _ hn; exact notnum n hn)
  simp only [bind, Except.bind] at hs
  split at hs
  · cases hs
  · split at hs
    · split at hs
      · cases hs; exact ⟨_, _, rfl⟩
      · cases hs
    · cases hs

/-- A successful rational synthesis is a value, never a reference. -/
theorem rational_synth_value (C : Contract) [FreshNames] (Γ : NCtx)
    (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    {t : TExpr C Γ.ctx} (hs : synth C Γ e = .ok t) : ∃ p v, t = TExpr.val p v := by
  cases e with
  | num n =>
    apply simple_bind_value C Γ .uint (litAt C Γ .uint (n : Int))
    rw [synth] at hs
    exact hs
  | binop op a b =>
    have allowed : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div := by
      cases ha : a.constRat? <;> cases hb : b.constRat? <;>
        cases op <;> simp_all [RawExpr.constRat?]
    rw [synth] at hs <;> try (intro h; rcases allowed with rfl | rfl | rfl | rfl <;> contradiction)
    simp only [raw] at hs
    split at hs
    · cases hs
    · split at hs
      · exact simple_bind_value C Γ .int (litAt C Γ .int (an / ad)) hs
      · exact simple_bind_value C Γ .uint (litAt C Γ .uint (an / ad)) hs
  | unop op a =>
    cases op <;> try (simp only [RawExpr.constRat?, reduceCtorEq] at raw)
    by_cases numeral : ∃ n, a = .num n
    · obtain ⟨n, rfl⟩ := numeral
      apply simple_bind_value C Γ .int (litAt C Γ .int (-(n : Int)))
      rw [synth] at hs
      exact hs
    · exact synth_neg_nonnum_value C Γ a (fun n eq => numeral ⟨n, eq⟩) hs
  | _ => simp only [RawExpr.constRat?, reduceCtorEq] at raw

/-- Derive the actual rational child value from successful capture, preserving
bounded Source refusal. Captured type and initializer classification are separate. -/
theorem capture_rational_source_value (C : Contract) [FreshNames] (S : Source.Ctx)
    (T : Tables) (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    widthIn C locals e = 256 ∧ scalarShape C locals e = [] ∧
    memo' = memo ∧ Outcome C e locals next out locals' next' ∧
    ContextOutcome C e locals next out locals' next' ∧
    ∃ s, T.expr e = some s ∧
      ((∃ q, fold e = some q ∧ q.num * ad = an * (q.den : Int) ∧
          ∃ d : Source.Typed S s (.rational q), Source.Typed.infer S s = some ⟨_, d⟩) ∨
        Source.Typed.infer S s = none) := by
  obtain ⟨same, outcome, context, s, spelling, inference⟩ :=
    capture_rational_source C S T e raw run
  refine ⟨?_, rational_shape_empty C locals e raw, same, outcome, context, s, spelling, ?_⟩
  · simp only [widthIn, rational_intTy_none C locals e raw,
      Option.map_none, Option.getD_none]
  · rcases inference with ⟨q, folded, d, child⟩ | refused
    · exact Or.inl ⟨q, folded, rational_fold_cross e raw folded, d, child⟩
    · exact Or.inr refused

/-- Actual child inference and initializer conversion, including both refusal boundaries. -/
def RationalDeclResult (S : Source.Ctx) (L : List (String × Source.STy))
    (x : String) (i : Source.IntTy) (a : Source.Syn .expr) : Prop :=
  let decl := Source.Syn.declVar (.varDecl (.elem (.int i.signed i.bits i.valid)) none x) (.some a)
  (Source.Typed.infer (S.at L) a = none ∧
    Source.StmtD.inferSimple S (k := .body) L decl = none) ∨
  ∃ q, ∃ d : Source.Typed (S.at L) a (.rational q),
    Source.Typed.infer (S.at L) a = some ⟨_, d⟩ ∧
    ((q.FitsInt i ∧ ∃ sd, Source.StmtD.inferSimple S (k := .body) L decl =
      some ⟨(x, .int i) :: L, sd⟩) ∨
     (¬q.FitsInt i ∧ Source.StmtD.inferSimple S (k := .body) L decl = none))

/-- Actual rational capture preserves its whole producer outcome and derives
Source inference, exact fresh metadata, identifier inference, and declaration
acceptance/refusal. Retained input contexts extend conditionally; they do not
restrict the producer domain or imply acceptance of a refused declaration. -/
theorem capture_rational_correspondence (C : Contract) [FreshNames]
    (S : Source.Ctx) (L : List (String × Source.STy)) (T : Tables)
    (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    let x := toString (Var.fresh "se" next)
    memo' = memo ∧ Outcome C e locals next out locals' next' ∧
    ContextOutcome C e locals next out locals' next' ∧ ∃ a, T.expr e = some a ∧
    ((∃ q, fold e = some q ∧ q.num * ad = an * (q.den : Int) ∧
        ∃ d : Source.Typed (S.at L) a (.rational q),
          Source.Typed.infer (S.at L) a = some ⟨_, d⟩) ∨
      Source.Typed.infer (S.at L) a = none) ∧
    ((out = ([], e) ∧ locals' = locals ∧ next' = next) ∨
      ∃ signed : Bool, let i : Source.IntTy := ⟨signed, 256, by decide⟩
        out.2 = .name x ∧ locals' = (x, .val (ScalarKind.integer i).prim 256 []) :: locals ∧
        next' = next + 1 ∧ Var.ofName x = .fresh "se" next ∧
        (RetainedContext locals L → RetainedContext locals' ((x, .int i) :: L)) ∧
        (∃ d, Source.Typed.infer (S.at ((x, .int i) :: L)) (.ident x) = some ⟨.int i, d⟩) ∧
        RationalDeclResult S L x i a) := by
  obtain ⟨width, rows, same, outcome, context, a, spelling, inference⟩ :=
    capture_rational_source_value C (S.at L) T e raw run
  let x := toString (Var.fresh "se" next)
  have declaration (i : Source.IntTy) : RationalDeclResult S L x i a := by
    rcases inference with ⟨q, _, _, d, child⟩ | refused
    · refine Or.inr ⟨q, d, child, ?_⟩
      by_cases fits : q.FitsInt i
      · exact Or.inl ⟨fits, infer_rational_decl S L x i q child fits⟩
      · exact Or.inr ⟨fits, infer_rational_decl_refused S L x i q child fits⟩
    · exact Or.inl ⟨refused, infer_declInit_child_refused S L x refused⟩
  refine ⟨same, outcome, context, a, spelling, inference, ?_⟩
  cases outcome with
  | kept => exact Or.inl ⟨rfl, rfl, rfl⟩
  | scalar p v child fresh =>
    obtain ⟨t, synthesized, value⟩ := child
    have numeric := rational_synth_primitive C locals.toNCtx e raw synthesized value
    obtain ⟨signed, hp⟩ : ∃ b : Bool, p = (if b then .int else .uint) := by
      rcases numeric with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    subst p
    let i : Source.IntTy := ⟨signed, 256, by decide⟩
    refine Or.inr ⟨signed, rfl, ?_, rfl, fresh_roundTrip "se" (by simp) next, ?_, ?_, declaration i⟩
    · simp only [width, rows]; rfl
    · intro prior
      simpa only [width, rows] using RetainedContext.cons x
        (.existing (.scalar (.ofKind (.integer i) [] rfl))) prior
    · exact infer_capture S L x (.int i) (Source.Syn.ident x).nodes.length
  | storage R path child fresh =>
    obtain ⟨p, v, impossible⟩ := rational_synth_value C locals.toNCtx e raw child
    cases impossible
  | memory R path child fresh =>
    obtain ⟨p, v, impossible⟩ := rational_synth_value C locals.toNCtx e raw child
    cases impossible

/-! Evaluation of a captured rational initializer against its Source rational value, and of a
captured enum member, the other literal-valued head (`capture_enum_member`). -/
section RationalValue

variable (C : Contract) [FreshNames]

/-- `v` denotes the integer `n` in every state. -/
def DenotesInt {Γ : Ctx} {p : PrimTy} (v : Val C Γ p) (n : Int) : Prop :=
  ∀ σ : State C Γ, ∃ h, Val.evalT σ v = .ok (PrimTy.ofLit p n h)

/-- `v` denotes `n`, or reverts, in every state. -/
def DenotesIntOrReverts {Γ : Ctx} {p : PrimTy} (v : Val C Γ p) (n : Int) : Prop :=
  ∀ σ : State C Γ, (∃ h, Val.evalT σ v = .ok (PrimTy.ofLit p n h)) ∨
    Val.evalT σ v = .error .revert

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

/-- A literal rational initializer (`n` or `-n`) is kept as written, and every later successful
synthesis of it, in any context, is a value that denotes the exact quotient in every state. -/
theorem capture_rational_kept (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    (lit : e.isLit = true) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    out = ([], e) ∧ locals' = locals ∧ next' = next ∧ memo' = memo ∧
      ∀ (Γ : NCtx) (t : TExpr C Γ.ctx) (p : PrimTy) (v : Val C Γ.ctx p),
        synth C Γ e = .ok t → t.toVal? = some ⟨p, v⟩ →
          ad ≠ 0 ∧ an % ad = 0 ∧ DenotesInt C v (an / ad) := by
  have kept : captureExpr C e sc (locals, next) memo = .ok ((([], e), (locals, next)), memo) := by
    simp only [captureExpr, lit, Bool.true_or, ↓reduceIte]; rfl
  rw [kept] at run
  cases run
  refine ⟨rfl, rfl, rfl, rfl, fun Γ t p v hs hv => ?_⟩
  obtain ⟨nz, dv, _, leaf⟩ := rational_synth_denotes C Γ e raw hs hv
  refine ⟨nz, dv, leaf ?_⟩
  match e, lit with
  | .num _, _ => trivial
  | .unop .neg (.num _), _ => trivial

/-- A successful capture of an operator or member expression whose synthesis is a value
emits a declaration: only names and literals are kept. -/
theorem value_capture_emits (e : RawExpr)
    (head : (∃ op a b, e = .binop op a b) ∨ (∃ op a, e = .unop op a) ∨ (∃ a f, e = .field a f))
    (lit : e.isLit = false) {sc locals next memo out locals' next' memo'}
    (value : ∃ p v, synth C locals.toNCtx e = .ok (.val p v))
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    out.1 ≠ [] := by
  intro kept
  obtain ⟨p, v, hs⟩ := value
  obtain ⟨E, hE⟩ : ∃ E, e = E := ⟨e, rfl⟩
  rcases head with ⟨op, a, b, rfl⟩ | ⟨op, a, rfl⟩ | ⟨a, f, rfl⟩ <;>
    simp only [captureExpr, lit, synthM, nctx, ctx, bind, get, getThe,
      MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
      Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
      StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure] at run <;>
    rw [hE] at run hs
  all_goals
    simp only [hs, TExpr.toVal?] at run
    simp only [bind, pure, ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
      Except.bind, Except.pure] at run
    cases hfn : (rawFnTyOfExpr? C locals E).orElse (fun _ => fnTyOfExpr C locals E) <;>
      cases hb : bytesOf? C locals E <;>
      cases ha : markOf? C locals "#address" E <;>
      cases he : markOf? C locals "#enum" E <;>
      simp only [hfn, hb, ha, he, List.forIn_cons, List.forIn_nil,
        bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        Except.bind, Except.pure, captureAs_run] at run <;>
      cases hf : checkFresh C locals (toString (Var.fresh "se" next)) <;>
      simp only [hf, Except.map, declareShape_run, ECtx.setShape, beq_self_eq_true,
        ↓reduceIte] at run <;>
      (cases run <;> cases kept)

/-- A successful capture of a non-literal raw rational emits a declaration. -/
private theorem nonlit_not_kept (e : RawExpr) {an ad : Int} (raw : e.constRat? = some (an, ad))
    (lit : e.isLit = false) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    out.1 ≠ [] := by
  have value : ∃ p v, synth C locals.toNCtx e = .ok (.val p v) := by
    cases hs : synth C locals.toNCtx e with
    | error err =>
      cases e <;> (try (cases raw; done)) <;> (try (cases lit; done)) <;>
        simp only [captureExpr, lit, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
          pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or, Bool.false_eq_true,
          if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
          ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run <;> cases run
    | ok t =>
      obtain ⟨p, v, rfl⟩ := rational_synth_value C _ _ raw hs
      exact ⟨p, v, rfl⟩
  refine value_capture_emits C e ?_ lit value run
  cases e <;> (try (cases raw; done)) <;> (try (cases lit; done))
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl⟩)

/-- The kept outcome of a raw rational capture is exactly a literal (`n` or `-n`), so
`capture_rational_kept` covers it. -/
theorem capture_rational_kept_literal (e : RawExpr) {an ad : Int}
    (raw : e.constRat? = some (an, ad)) {sc locals next memo locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((([], e), (locals', next')), memo')) :
    e.isLit = true := by
  cases lit : e.isLit
  · exact absurd rfl (nonlit_not_kept C e raw lit run)
  · rfl

/-- Synthesis of an enum member `E.m` that `enumLit?` resolves is its position's literal. -/
private theorem synth_enum_member (Γ : NCtx) (E m : String) {i : Nat}
    (enum : enumLit? C Γ (.name E) m = some i) {t : TExpr C Γ.ctx}
    (hs : synth C Γ (.field (.name E) m) = .ok t) :
    (litAt C Γ .uint i >>= fun w => Except.ok (TExpr.val .uint (.simple w))) = .ok t := by
  rw [synth] at hs
  split at hs
  · rename_i j found
    rw [enum] at found
    cases found
    exact hs
  · rename_i none_found
    rw [enum] at none_found
    exact (none_found i rfl).elim

/-- An enum member `E.m` (an enum of the contract, `E` shadowed by no local or state variable)
is captured into a fresh `uint` slot whose value is the member's position in every state. -/
theorem capture_enum_member (E m : String) {i : Nat}
    {sc locals next memo out locals' next' memo'}
    (enum : enumLit? C locals.toNCtx (.name E) m = some i)
    (run : captureExpr C (.field (.name E) m) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ next' = next + 1 ∧ ∃ v : Val C locals.toNCtx.ctx .uint,
      out = ([.of locals.toNCtx (.declLocal .uint (.fresh "se" next) (some v))],
        .name (toString (Var.fresh "se" next))) ∧ DenotesInt C v i := by
  obtain ⟨memo_eq, outcome, _⟩ :=
    captureExpr_success C _ sc locals next memo out locals' next' memo' run
  have value : ∃ p v, synth C locals.toNCtx (.field (.name E) m) = .ok (.val p v) := by
    cases hs : synth C locals.toNCtx (.field (.name E) m) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok t =>
      obtain ⟨p, v, rfl⟩ := simple_bind_value C _ .uint _ (synth_enum_member C _ E m enum hs)
      exact ⟨p, v, rfl⟩
  cases outcome with
  | kept => exact absurd rfl (value_capture_emits C _ (.inr (.inr ⟨_, _, rfl⟩)) rfl value run)
  | scalar p v child fresh =>
    obtain ⟨t, hs, hv⟩ := child
    have bind := synth_enum_member C _ E m enum hs
    obtain ⟨q, w, rfl⟩ := simple_bind_value C _ .uint _ bind
    cases hl : litAt C locals.toNCtx .uint i with
    | error err => rw [hl] at bind; cases bind
    | ok lw =>
      rw [hl] at bind
      cases bind
      cases hv
      exact ⟨memo_eq, rfl, _, rfl, simple_lit_denotes C hl⟩
  | storage R sp child => obtain ⟨_, _, h⟩ := value; rw [h] at child; cases child
  | memory R mp child => obtain ⟨_, _, h⟩ := value; rw [h] at child; cases child

end RationalValue

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
