import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Normalization equations for the actual producer and Source inference.
The child inference equations remain local obligations at the indicated fuel.
Canonical raw-rational typing determines Source constant success and erasure.
Complete producer correspondence remains open. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize

open Source (Syn STy Typed)
open CallSpellExt ElabControlProof

variable {T : Tables} {R : Registry} {Γ : Source.Ctx}

/-- Whole-expression folding precedes all recursive callbacks. A numeric
result returns directly, preserving the complete elaborator state and memo. -/
theorem foldConst_hoist_num (C : Contract) [FreshNames] (rc : ElabRec C)
    {e : RawExpr} {k : Nat} (run : e.foldConst = .ok (.num k)) :
    hoistWith C rc e = pure ([], .num k) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.num k) := by rw [run]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]

/-- A negative folded literal retains the actual unary child and capture
computations; unlike a numeric node, it is not callback-free. -/
theorem foldConst_hoist_neg (C : Contract) [FreshNames] (rc : ElabRec C)
    {e : RawExpr} {k : Nat} (run : e.foldConst = .ok (.unop .neg (.num k))) :
    hoistWith C rc e = (do
      let (P, a) ← rc.hoist (.num k)
      let (Q, out) ← narrowCapture C (.unop .neg a)
      pure (P ++ Q, out)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.unop .neg (.num k)) := by
    rw [run]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  rfl

/-- A refusal in whole-expression folding stops before any callback runs. -/
theorem foldConst_hoist_error (C : Contract) [FreshNames] (rc : ElabRec C)
    {e : RawExpr} {msg : String} (run : e.foldConst = .error msg) :
    hoistWith C rc e = throw msg := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = throw msg := by rw [run]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  rfl

/-- Successful raw rational evaluation always has a nonzero denominator.
Division keeps its actual signed divisor numerator; positivity is not imposed. -/
theorem constRat_den_ne_zero (e : RawExpr) {an ad : Int}
    (run : e.constRat? = some (an, ad)) : ad ≠ 0 := by
  cases e with
  | num k =>
    simp [RawExpr.constRat?] at run
    rcases run with ⟨_, rfl⟩
    omega
  | unop op a =>
    cases op <;> try (simp [RawExpr.constRat?] at run)
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at run
    | some pair =>
      rcases pair with ⟨na, da⟩
      have nonzero := constRat_den_ne_zero a ha
      simp [RawExpr.constRat?, ha] at run
      exact run.2 ▸ nonzero
  | binop op a b =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at run
    | some pair =>
      rcases pair with ⟨na, da⟩
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at run
      | some pair =>
        rcases pair with ⟨nb, db⟩
        have left := constRat_den_ne_zero a ha
        have right := constRat_den_ne_zero b hb
        cases op <;> try (simp [RawExpr.constRat?, ha, hb] at run)
        case add | sub | mul => exact run.2 ▸ Int.mul_ne_zero left right
        case div =>
          by_cases zero : nb = 0
          · simp [RawExpr.constRat?, ha, hb, zero] at run
          · simp [RawExpr.constRat?, ha, hb, zero] at run
            exact run.2 ▸ Int.mul_ne_zero left zero
  | _ => simp [RawExpr.constRat?] at run
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp_all +arith

private theorem rational_reduce_eqv (a : Source.Q) : a.reduce.Eqv a := by
  let g := Nat.gcd a.num.natAbs a.den
  have hn : a.num / (g : Int) * g = a.num :=
    Int.ediv_mul_cancel_of_dvd (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
  have hd : ((a.den / g : Nat) : Int) * g = a.den := by
    simpa only [Int.natCast_mul] using congrArg (fun k : Nat => (k : Int))
      (Nat.div_mul_cancel (Nat.gcd_dvd_right a.num.natAbs a.den))
  change a.num / (g : Int) * (a.den : Int) = a.num * ((a.den / g : Nat) : Int)
  calc
    _ = a.num / (g : Int) * (((a.den / g : Nat) : Int) * g) := congrArg _ hd.symm
    _ = (a.num / (g : Int) * g) * ((a.den / g : Nat) : Int) := by ac_rfl
    _ = _ := congrArg (fun z : Int => z * ((a.den / g : Nat) : Int)) hn

private theorem rational_bounded_cross {a q : Source.Q} {n d : Int}
    (run : a.bounded = some q) (value : a.num * d = n * (a.den : Int)) :
    q.num * d = n * (q.den : Int) := by
  have eqv : q.Eqv a := by
    unfold Source.Q.bounded at run
    dsimp only at run
    split at run
    · cases Option.some.inj run; exact rational_reduce_eqv a
    · cases run
  apply Int.eq_of_mul_eq_mul_right (a := (a.den : Int)) (by have := a.den_pos; omega)
  calc
    _ = (q.num * (a.den : Int)) * d := by ac_rfl
    _ = (a.num * (q.den : Int)) * d := congrArg (· * d) eqv
    _ = (a.num * d) * (q.den : Int) := by ac_rfl
    _ = (n * (a.den : Int)) * (q.den : Int) := congrArg (· * (q.den : Int)) value
    _ = _ := by ac_rfl

private theorem rational_add_cross {a b : Source.Q} {an ad bn bd : Int}
    (ha : a.num * ad = an * (a.den : Int)) (hb : b.num * bd = bn * (b.den : Int)) :
    (a.add b).num * (ad * bd) = (an * bd + bn * ad) * ((a.add b).den : Int) := by
  simp only [Source.Q.add, Int.natCast_mul]
  calc
    _ = (a.num * ad) * (bd * (b.den : Int)) + (b.num * bd) * (ad * (a.den : Int)) := by
      simp only [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (an * (a.den : Int)) * (bd * (b.den : Int)) + (bn * (b.den : Int)) * (ad * (a.den : Int)) := by rw [ha, hb]
    _ = _ := by simp only [Int.add_mul]; congr 1 <;> ac_rfl

private theorem rational_sub_cross {a b : Source.Q} {an ad bn bd : Int}
    (ha : a.num * ad = an * (a.den : Int)) (hb : b.num * bd = bn * (b.den : Int)) :
    (a.sub b).num * (ad * bd) = (an * bd - bn * ad) * ((a.sub b).den : Int) := by
  have neg : b.neg.num * bd = (-bn) * (b.neg.den : Int) := by
    simpa only [Source.Q.neg, Int.neg_mul] using congrArg Neg.neg hb
  simpa only [Source.Q.sub, Source.Q.neg, Int.neg_mul, Int.sub_eq_add_neg] using rational_add_cross ha neg

private theorem rational_mul_cross {a b : Source.Q} {an ad bn bd : Int}
    (ha : a.num * ad = an * (a.den : Int)) (hb : b.num * bd = bn * (b.den : Int)) :
    (a.mul b).num * (ad * bd) = (an * bn) * ((a.mul b).den : Int) := by
  simp only [Source.Q.mul, Int.natCast_mul]
  calc
    _ = (a.num * ad) * (b.num * bd) := by ac_rfl
    _ = (an * (a.den : Int)) * (bn * (b.den : Int)) := by rw [ha, hb]
    _ = _ := by ac_rfl

private theorem rational_div_cross {a b q : Source.Q} {an ad bn bd : Int}
    (run : a.div b = some q)
    (ha : a.num * ad = an * (a.den : Int)) (hb : b.num * bd = bn * (b.den : Int)) :
    q.num * (ad * bn) = (an * bd) * (q.den : Int) := by
  unfold Source.Q.div at run
  split at run
  · cases run
  · cases Option.some.inj run
    simp only [Int.natCast_mul]
    calc
      _ = (a.num * ad) * (bn * (b.den : Int)) * b.num.sign := by ac_rfl
      _ = (an * (a.den : Int)) * (b.num * bd) * b.num.sign := by rw [ha, ← hb]
      _ = (an * bd) * ((a.den : Int) * (b.num * b.num.sign)) := by ac_rfl
      _ = _ := by rw [Int.mul_sign_self]

private theorem rational_bounded_coprime {a q : Source.Q} (run : a.bounded = some q) :
    Nat.gcd q.num.natAbs q.den = 1 := by
  unfold Source.Q.bounded at run
  dsimp only at run
  split at run
  · cases Option.some.inj run
    have hn : (Nat.gcd a.num.natAbs a.den : Int) ∣ a.num :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    simp only [Source.Q.reduce, Int.natAbs_ediv_of_dvd hn, Int.natAbs_natCast]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_right a.den_pos
  · cases run

private theorem constRat_source_normalform {e : RawExpr} {s : Syn .expr} {an ad : Int} {q : Source.Q}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad))
    (source : s.const = some q) :
    q.num * ad = an * (q.den : Int) ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  cases e with
  | num k =>
    cases spelling
    simp only [RawExpr.constRat?, Option.some.injEq, Prod.mk.injEq] at raw
    rcases raw with ⟨rfl, rfl⟩
    have hq : q = (Source.NumLit.dec k 0 0).value := Syn.const_lit_eq source
    rw [hq]
    simp [Source.NumLit.value]
  | unop op a =>
    cases op <;> try (simp [RawExpr.constRat?] at raw)
    cases spelling with
    | @neg _ a' child =>
      cases ha : a.constRat? with
      | none => simp [RawExpr.constRat?, ha] at raw
      | some pair =>
        rcases pair with ⟨na, da⟩
        change a'.const.map Source.Q.neg = some q at source
        cases hs : a'.const with
        | none => rw [hs] at source; cases source
        | some qa =>
          have value := constRat_source_normalform child ha hs
          simp only [RawExpr.constRat?, ha, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at raw
          rcases raw with ⟨rfl, rfl⟩
          simp only [hs, Option.map_some, Option.some.injEq] at source
          cases source
          constructor
          · simpa only [Source.Q.neg, Int.neg_mul] using congrArg Neg.neg value.1
          · simpa only [Source.Q.neg, Int.natAbs_neg] using value.2
  | binop op a b =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some pair =>
      rcases pair with ⟨na, da⟩
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at raw
      | some pair =>
        rcases pair with ⟨nb, db⟩
        cases spelling with
        | @binop _ f _ a' _ b' _ hop left right same =>
          cases op <;> try (simp [RawExpr.constRat?, ha, hb] at raw)
          all_goals
            simp only [Decode.binop, Option.some.injEq] at hop
            cases hop
            cases same
            first
              | change (a'.const >>= fun x => b'.const >>= fun y => (x.add y).bounded) = some q at source
              | change (a'.const >>= fun x => b'.const >>= fun y => (x.sub y).bounded) = some q at source
              | change (a'.const >>= fun x => b'.const >>= fun y => (x.mul y).bounded) = some q at source
              | change (a'.const >>= fun x => b'.const >>= fun y => x.div y >>= Source.Q.bounded) = some q at source
            cases hsa : a'.const with
            | none => rw [hsa] at source; cases source
            | some qa =>
              cases hsb : b'.const with
              | none => rw [hsa] at source; simp only [Option.bind_some, hsb, Option.bind_none] at source; cases source
              | some qb =>
                have va := constRat_source_normalform left ha hsa
                have vb := constRat_source_normalform right hb hsb
                simp only [hsa, hsb, Option.bind_eq_bind, Option.bind_some] at source
                all_goals first
                  | try simp only [RawExpr.constRat?, ha, hb, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at raw
                    rcases raw with ⟨rfl, rfl⟩
                    first
                      | exact ⟨rational_bounded_cross source (rational_add_cross va.1 vb.1), rational_bounded_coprime source⟩
                      | exact ⟨rational_bounded_cross source (rational_sub_cross va.1 vb.1), rational_bounded_coprime source⟩
                      | exact ⟨rational_bounded_cross source (rational_mul_cross va.1 vb.1), rational_bounded_coprime source⟩
                  | by_cases zero : nb = 0
                    · simp [RawExpr.constRat?, ha, hb, zero] at raw
                    · simp [RawExpr.constRat?, ha, hb, zero] at raw
                      rcases raw with ⟨rfl, rfl⟩
                      cases hd : qa.div qb with
                      | none => simp [hd] at source
                      | some pre =>
                        simp only [hd, Option.bind_eq_bind, Option.bind_some] at source
                        exact ⟨rational_bounded_cross source (rational_div_cross hd va.1 vb.1), rational_bounded_coprime source⟩
  | _ => simp [RawExpr.constRat?] at raw
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp +arith

/-- Canonical spelling and actual Source constant success preserve the complete
signed raw rational value. Raw success alone does not assert Source success. -/
theorem constRat_source_cross {e : RawExpr} {s : Syn .expr} {an ad : Int} {q : Source.Q}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad))
    (source : s.const = some q) : q.num * ad = an * (q.den : Int) :=
  (constRat_source_normalform spelling raw source).1

/-- Actual Source constants for successful canonical raw rational expressions
are reduced, including negative values and signed raw division. -/
theorem constRat_source_coprime {e : RawExpr} {s : Syn .expr} {an ad : Int} {q : Source.Q}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad))
    (source : s.const = some q) : Nat.gcd q.num.natAbs q.den = 1 :=
  (constRat_source_normalform spelling raw source).2

private theorem constRat_source_flags {e : RawExpr} {s : Syn .expr} {an ad : Int}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad)) :
    s.isAddressLit = false ∧ s.hexLen? = none := by
  cases spelling <;> try (exact ⟨rfl, rfl⟩) <;> try (simp [RawExpr.constRat?] at raw)
  case binop op f a a' b b' hop left right same =>
    cases op <;> simp only [Decode.binop] at hop <;> cases hop
    all_goals cases same; exact ⟨rfl, rfl⟩
  case claimed => cases raw
  case env => cases raw

/-- Actual constant collapse is inferred at every positive horizon and evaluates
as a constant for all modes, plans and calldata flags, without child inference. -/
theorem constRat_source_infer_eval {e : RawExpr} {s : Syn .expr} {an ad : Int} {q : Source.Q}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad))
    (source : s.const = some q) :
    ∃ d : Typed Γ s (.rational q),
      (∀ n, Typed.inferN (n + 1) Γ s = some ⟨.rational q, d⟩) ∧ d.toR = .const q ∧
      (∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk d.toR mode).eval G F (n + 1) plan known = pure (.const q)) := by
  obtain ⟨address, hex⟩ := constRat_source_flags spelling raw
  refine ⟨.const source address hex, fun _ => ArithmeticInference.inferN_const source address hex, rfl, ?_⟩
  intro mode G F n plan known
  change AnnotatedExpr.evalE G F (n + 1) mode (.const q) plan known = _
  cases known <;> rfl

private theorem typed_arith_source_const {s a b : Syn .expr} {τ : STy}
    (classified : s.binOp? = some (.arith, a, b)) (d : Typed Γ s τ)
    (left : ∀ {ρ}, Typed Γ a ρ → ∃ q, a.const = some q)
    (right : ∀ {ρ}, Typed Γ b ρ → ∃ q, b.const = some q) :
    ∃ q, s.const = some q := by
  cases d with
  | const constant _ _ => exact ⟨_, constant⟩
  | arith shape da db common _ _ =>
    obtain ⟨_, rfl, rfl⟩ := Source.bin_same classified shape
    obtain ⟨qa, ha⟩ := left da
    obtain ⟨qb, hb⟩ := right db
    exact (Source.bin_const_false ha hb da db common).elim
  | bit shape _ _ _ _ => cases (Source.bin_same classified shape).1
  | shift shape _ _ _ _ _ => cases (Source.bin_same classified shape).1
  | exp shape _ _ _ _ _ => cases (Source.bin_same classified shape).1
  | order shape _ _ _ _ => cases (Source.bin_same classified shape).1
  | eq shape _ _ _ _ => cases (Source.bin_same classified shape).1
  | logic shape _ _ => cases (Source.bin_same classified shape).1
  | compareConst shape kind _ _ =>
    obtain ⟨rfl, _, _⟩ := Source.bin_same classified shape
    rcases kind with h | h <;> cases h
  | _ => cases classified

private theorem typed_neg_source_const {s : Syn .expr} {τ : STy}
    (d : Typed Γ (.unaryPrefix .neg s) τ)
    (child : ∀ {ρ}, Typed Γ s ρ → ∃ q, s.const = some q) :
    ∃ q, (Syn.unaryPrefix .neg s).const = some q := by
  cases d with
  | const constant _ _ => exact ⟨_, constant⟩
  | neg de _ | negFixed de =>
    obtain ⟨q, hq⟩ := child de
    refine ⟨q.neg, ?_⟩
    change s.const.map Source.Q.neg = some q.neg
    rw [hq]; rfl
  | incDec op _ _ => rcases op with h | h <;> cases h
  | arith shape _ _ _ _ _ => cases shape
  | bit shape _ _ _ _ => cases shape
  | shift shape _ _ _ _ _ => cases shape
  | exp shape _ _ _ _ _ => cases shape
  | order shape _ _ _ _ => cases shape
  | eq shape _ _ _ _ => cases shape
  | compareConst shape _ _ _ => cases shape
  | logic shape _ _ => cases shape

private theorem constRat_typed_source_const {e : RawExpr} {s : Syn .expr} {an ad : Int} {τ : STy}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad)) (d : Typed Γ s τ) :
    ∃ q, s.const = some q := by
  cases e with
  | num k => cases spelling; exact ⟨(Source.NumLit.dec k 0 0).value, rfl⟩
  | unop op a =>
    cases op <;> try (simp [RawExpr.constRat?] at raw)
    cases spelling with
    | @neg _ a' child =>
      cases ha : a.constRat? with
      | none => simp [RawExpr.constRat?, ha] at raw
      | some pair =>
        rcases pair with ⟨na, da⟩
        exact typed_neg_source_const d (fun de => constRat_typed_source_const child ha de)
  | binop op a b =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some pair =>
      rcases pair with ⟨na, da⟩
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at raw
      | some pair =>
        rcases pair with ⟨nb, db⟩
        cases spelling with
        | @binop _ f _ a' _ b' _ hop left right same =>
          cases op <;> try (simp [RawExpr.constRat?, ha, hb] at raw)
          all_goals
            simp only [Decode.binop, Option.some.injEq] at hop
            cases hop
            cases same
            exact typed_arith_source_const rfl d
              (fun da => constRat_typed_source_const left ha da)
              (fun db => constRat_typed_source_const right hb db)
  | _ => simp [RawExpr.constRat?] at raw
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp +arith

/-- Typing a canonically spelled successful raw rational expression forces the
actual Source constant branch and its rational type and constant erasure.
No Source constant-success, inference-completeness or child typing premise is added. -/
theorem constRat_typed_constant {e : RawExpr} {s : Syn .expr} {an ad : Int} {τ : STy}
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad)) (d : Typed Γ s τ) :
    ∃ q, s.const = some q ∧ τ = .rational q ∧
      HEq d.toR (Source.RExpr.const (E := Γ.env) (Γ := Γ.tys) q) := by
  obtain ⟨q, constant⟩ := constRat_typed_source_const spelling raw d
  obtain ⟨_, hex⟩ := constRat_source_flags spelling raw
  rcases Typed.constShape d constant with ⟨rational, _, erased⟩ | ⟨nl, len, _, hx, _⟩
  · exact ⟨q, constant, rational, erased⟩
  · rw [hex] at hx
    cases hx

/-- A refused Source constant cannot be rescued by procedural inference on this
canonical raw rational fragment, at any inference horizon. -/
theorem constRat_infer_none {e : RawExpr} {s : Syn .expr} {an ad : Int} (n : Nat)
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad)) (refused : s.const = none) :
    Typed.inferN n Γ s = none := by
  cases run : Typed.inferN n Γ s with
  | none => rfl
  | some result =>
    rcases result with ⟨τ, d⟩
    obtain ⟨q, constant, _⟩ := constRat_typed_constant spelling raw d
    rw [refused] at constant
    cases constant

/-- Actual positive-horizon inference is available exactly when Source constant
evaluation succeeds; raw evaluation success does not erase Source's bounds. -/
theorem constRat_infer_isSome {e : RawExpr} {s : Syn .expr} {an ad : Int} (n : Nat)
    (spelling : ExprX T R e s) (raw : e.constRat? = some (an, ad)) :
    (Typed.inferN (n + 1) Γ s).isSome = s.const.isSome := by
  cases constant : s.const with
  | none => rw [constRat_infer_none (n + 1) spelling raw constant]; rfl
  | some q =>
    obtain ⟨address, hex⟩ := constRat_source_flags spelling raw
    rw [ArithmeticInference.inferN_const constant address hex]
    rfl

private theorem rational_integer_normalform (q : Source.Q) (k : Int)
    (coprime : Nat.gcd q.num.natAbs q.den = 1) (value : q.num = k * (q.den : Int)) :
    q = Source.Q.ofInt k := by
  have hd : q.den ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, by rw [value, Int.mul_comm]⟩
  have one : q.den = 1 := (Nat.gcd_eq_right_iff_dvd.mpr hd).symm.trans coprime
  cases q with
  | mk num den pos => dsimp at one value; subst den; simp at value; subst num; rfl

/-- Actual whole-fold success either leaves the input unchanged or returns the
same exact integer constant as actual Source constant evaluation of its spelling.
Every bounded Source intermediate remains justified by `source`. -/
theorem foldConst_source_value {e out : RawExpr} {s : Syn .expr} {q : Source.Q}
    (spelling : ExprX T R e s) (source : s.const = some q) (run : e.foldConst = .ok out) :
    out = e ∨ ∃ k : Int, q = Source.Q.ofInt k ∧
      out = if k < 0 then .unop .neg (.num k.natAbs) else .num k.toNat := by
  cases raw : e.constRat? with
  | none =>
    left
    have unchanged : e.foldConst = .ok e := by simp only [RawExpr.foldConst, raw]; rfl
    exact (Except.ok.inj (unchanged.symm.trans run)).symm
  | some pair =>
    rcases pair with ⟨n, d⟩
    have nonzero := constRat_den_ne_zero e raw
    have cross := constRat_source_cross spelling raw source
    have coprime := constRat_source_coprime spelling raw source
    unfold RawExpr.foldConst at run
    rw [raw] at run
    dsimp only at run
    split at run
    · cases run
    · rename_i accepted
      have integral : n % d = 0 := by
        by_cases h : n % d = 0
        · exact h
        · simp [h] at accepted
      have numerator : q.num = (n / d) * (q.den : Int) := by
        apply Int.eq_of_mul_eq_mul_right nonzero
        calc
          q.num * d = n * (q.den : Int) := cross
          _ = ((n / d) * d) * (q.den : Int) := by rw [Int.ediv_mul_cancel_of_emod_eq_zero integral]
          _ = ((n / d) * (q.den : Int)) * d := by ac_rfl
      exact .inr ⟨n / d, rational_integer_normalform q (n / d) coprime numerator, (Except.ok.inj run).symm⟩

private theorem integer_num_value (n : Nat) :
    (Source.NumLit.dec n 0 0).value = Source.Q.ofInt n := by
  simp [Source.NumLit.value, Source.Q.ofInt]

private theorem integer_literal_source (k : Int) :
    ∃ t : Syn .expr, ExprX T R (if k < 0 then .unop .neg (.num k.natAbs) else .num k.toNat) t ∧
      t.const = some (Source.Q.ofInt k) ∧ t.isAddressLit = false ∧ t.hexLen? = none := by
  cases k with
  | ofNat n =>
    refine ⟨Decode.num n, ?_, ?_, rfl, rfl⟩
    · simpa using (ExprX.num (T := T) (R := R) n)
    · change some (Source.NumLit.dec n 0 0).value = some (Source.Q.ofInt (n : Int))
      rw [integer_num_value]
  | negSucc n =>
    refine ⟨.unaryPrefix .neg (Decode.num (n + 1)), ?_, ?_, rfl, rfl⟩
    · simpa using (ExprX.neg (ExprX.num (T := T) (R := R) (n + 1)))
    · change (some (Source.NumLit.dec (n + 1) 0 0).value).map Source.Q.neg = some (Source.Q.ofInt (Int.negSucc n))
      rw [integer_num_value]
      simp [Source.Q.neg, Source.Q.ofInt, Int.negSucc_eq]

/-- Join the real fold result to actual inference on both canonical spellings
and equality of their complete annotated computations. Source constant success
is retained explicitly; it is not inferred from unbounded raw folding. -/
theorem foldConst_source_infer_eval {e out : RawExpr} {s : Syn .expr} {q : Source.Q}
    (spelling : ExprX T R e s) (source : s.const = some q) (run : e.foldConst = .ok out) :
    out = e ∨ ∃ t, ∃ original : Typed Γ s (.rational q), ∃ folded : Typed Γ t (.rational q),
      ExprX T R out t ∧
      (∀ n, Typed.inferN (n + 1) Γ s = some ⟨.rational q, original⟩) ∧
      (∀ n, Typed.inferN (n + 1) Γ t = some ⟨.rational q, folded⟩) ∧
      original.toR = .const q ∧ folded.toR = .const q ∧
      (∀ (before after : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk original.toR before).eval G F (n + 1) plan known =
          (AnnotatedExpr.Expr.mk folded.toR after).eval G F (n + 1) plan known) := by
  cases raw : e.constRat? with
  | none =>
    left
    have unchanged : e.foldConst = .ok e := by simp only [RawExpr.foldConst, raw]; rfl
    exact (Except.ok.inj (unchanged.symm.trans run)).symm
  | some pair =>
    rcases pair with ⟨an, ad⟩
    rcases foldConst_source_value spelling source run with unchanged | ⟨k, equal, output⟩
    · exact .inl unchanged
    · obtain ⟨original, infer, erased, evaluated⟩ := constRat_source_infer_eval (Γ := Γ) spelling raw source
      obtain ⟨t, spelled, constant, address, hex⟩ := integer_literal_source (T := T) (R := R) k
      rw [← equal] at constant
      refine .inr ⟨t, original, .const constant address hex, output ▸ spelled, infer,
        fun _ => ArithmeticInference.inferN_const constant address hex, erased, rfl, ?_⟩
      intro before after G F n plan known
      rw [evaluated]
      change pure (.const q) = AnnotatedExpr.evalE G F (n + 1) after (.const q) plan known
      cases known <;> rfl

/-- A successful fold of an actually typed canonical spelling preserves its type
and resolved computation. Source constant success is derived from typing, not
supplied. Chosen inference derivations are kept separate from the input derivation. -/
theorem foldConst_typed_infer_eval {e out : RawExpr} {s : Syn .expr} {τ : STy}
    (spelling : ExprX T R e s) (d : Typed Γ s τ) (run : e.foldConst = .ok out) :
    out = e ∨ ∃ t, ∃ original : Typed Γ s τ, ∃ folded : Typed Γ t τ,
      ExprX T R out t ∧ d.toR = original.toR ∧
      (∀ n, Typed.inferN (n + 1) Γ s = some ⟨τ, original⟩) ∧
      (∀ n, Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩) ∧
      (∀ (before after : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk d.toR before).eval G F (n + 1) plan known =
          (AnnotatedExpr.Expr.mk folded.toR after).eval G F (n + 1) plan known) := by
  cases raw : e.constRat? with
  | none =>
    left
    have unchanged : e.foldConst = .ok e := by simp only [RawExpr.foldConst, raw]; rfl
    exact (Except.ok.inj (unchanged.symm.trans run)).symm
  | some pair =>
    rcases pair with ⟨an, ad⟩
    obtain ⟨q, source, rfl, erased⟩ := constRat_typed_constant spelling raw d
    rcases foldConst_source_infer_eval (Γ := Γ) spelling source run with unchanged |
      ⟨t, original, folded, spelled, infer, inferFolded, originalErased, _, eval⟩
    · exact .inl unchanged
    · have aligned : d.toR = original.toR := (eq_of_heq erased).trans originalErased.symm
      refine .inr ⟨t, original, folded, spelled, aligned, infer, inferFolded, ?_⟩
      intro before after G F n plan known
      simpa only [aligned] using eval before after G F n plan known

private theorem constRat_input_spelling (C : Contract) {e : RawExpr} {s : Syn .expr} {an ad : Int}
    (input : Input T R C e s) (raw : e.constRat? = some (an, ad)) : ExprX T R e s := by
  cases input with
  | existing spelling => exact spelling
  | @neg a a' child =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some pair =>
      rcases pair with ⟨na, da⟩
      exact .neg (constRat_input_spelling C child ha)
  | @binary op f a b a' b' classified left right =>
    cases ha : a.constRat? with
    | none => simp [RawExpr.constRat?, ha] at raw
    | some pair =>
      rcases pair with ⟨na, da⟩
      cases hb : b.constRat? with
      | none => simp [RawExpr.constRat?, ha, hb] at raw
      | some pair =>
        rcases pair with ⟨nb, db⟩
        exact .binop classified (constRat_input_spelling C left ha) (constRat_input_spelling C right hb) rfl
  | cast signed _ => cases signed <;> simp [RawExpr.constRat?] at raw
  | wrapping op _ _ =>
    cases op <;> simp [WrapOp.raw, RawExpr.constRat?, Option.bind_eq_bind, Option.bind_fun_none] at raw
  | _ => simp [RawExpr.constRat?] at raw
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp +arith

/-- Across every original Input form, a successful fold preserves the actual
inferred type, carrier and resolved tree. Using the same complete mode function
therefore preserves the entire computation at every runtime horizon, including zero. -/
theorem foldConst_input_inferN_preserves (C : Contract) {e out : RawExpr} {s : Syn .expr} {τ : STy}
    {d : Typed Γ s τ} (n : Nat) (input : Input T R C e s)
    (inference : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩) (run : e.foldConst = .ok out) :
    ∃ t, ∃ folded : Typed Γ t τ, Nonempty (Input T R C out t) ∧
      Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩ ∧ d.toR = folded.toR ∧
      (∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk d.toR mode).eval G F fuel plan known =
          (AnnotatedExpr.Expr.mk folded.toR mode).eval G F fuel plan known) := by
  have unchanged : out = e → ∃ t, ∃ folded : Typed Γ t τ, Nonempty (Input T R C out t) ∧
      Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩ ∧ d.toR = folded.toR ∧
      (∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk d.toR mode).eval G F fuel plan known =
          (AnnotatedExpr.Expr.mk folded.toR mode).eval G F fuel plan known) := by
    intro same
    subst out
    exact ⟨s, d, ⟨input⟩, inference, rfl, fun _ _ _ _ _ _ => rfl⟩
  cases raw : e.constRat? with
  | none =>
    apply unchanged
    have same : e.foldConst = .ok e := by simp only [RawExpr.foldConst, raw]; rfl
    exact (Except.ok.inj (same.symm.trans run)).symm
  | some pair =>
    rcases pair with ⟨an, ad⟩
    have spelling := constRat_input_spelling C input raw
    obtain ⟨q, source, rfl, erased⟩ := constRat_typed_constant spelling raw d
    rcases foldConst_source_infer_eval (Γ := Γ) spelling source run with same |
      ⟨t, original, folded, spelled, _, inferFolded, _, foldedErased, _⟩
    · exact unchanged same
    · have aligned : d.toR = folded.toR := (eq_of_heq erased).trans foldedErased.symm
      refine ⟨t, folded, ⟨.existing spelled⟩, inferFolded n, aligned, ?_⟩
      intro mode G F fuel plan known
      rw [aligned]

/-- Successful folding preserves canonical spelling, including registered calls. -/
theorem foldConst_spells (Γ : Source.Ctx) {e out s} (he : ExprX T R e s)
    (run : e.foldConst = .ok out) : ∃ t, ExprX T R out t := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, τ, d, ht, _⟩
  · exact ⟨s, h ▸ he⟩
  · exact ⟨t, ht⟩

/-- The unchanged branch uses its child's actual inference equation; a folded
literal is inferred at every positive fuel, without an assumed decoder result. -/
theorem foldConst_inferN {e out s τ} {d : Typed Γ s τ} (n : Nat)
    (he : ExprX T R e s) (hi : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩)
    (run : e.foldConst = .ok out) :
    ∃ t ρ, ∃ dt : Typed Γ t ρ,
      ExprX T R out t ∧ Typed.inferN (n + 1) Γ t = some ⟨ρ, dt⟩ := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, ρ, dt, ht, hi⟩
  · exact ⟨s, τ, d, h ▸ he, hi⟩
  · exact ⟨t, ρ, dt, ht, hi n⟩

/-- Folding also preserves the original-input carrier, retaining wrapping and
named annotations when unchanged; folded literals use its existing constructor. -/
theorem foldConst_input_inferN (C : Contract) {e out s τ}
    {d : Typed Γ s τ} (n : Nat) (he : Input T R C e s)
    (hi : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩)
    (run : e.foldConst = .ok out) :
    ∃ t ρ, ∃ dt : Typed Γ t ρ,
      Nonempty (Input T R C out t) ∧
        Typed.inferN (n + 1) Γ t = some ⟨ρ, dt⟩ := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, ρ, dt, ht, hi⟩
  · exact ⟨s, τ, d, h ▸ ⟨he⟩, hi⟩
  · exact ⟨t, ρ, dt, ⟨.existing ht⟩, hi n⟩

/-- Successful named preparation orders arguments by the contract declaration.
The callback's actual output carries its own spelling and inference equation;
neither the original order nor v1 spelling is imposed on that output. -/
theorem named_inferN (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (n : Nat)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr)
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (child : ∀ p st₁ m₁,
      rc.hoist (.call f (((C.structFields f).map (·.1)).map fun g =>
        (Semantics.lookupBy g (ns.zip args)).getD (.num 0))) sc st m =
          .ok ((p, st₁), m₁) →
      ∃ t τ, ∃ d : Typed Γ t τ,
        ExprX T R p.2 t ∧ Typed.inferN n Γ t = some ⟨τ, d⟩) :
    ∃ t τ, ∃ d : Typed Γ t τ,
      ExprX T R out.2 t ∧ Typed.inferN n Γ t = some ⟨τ, d⟩ := by
  exact child out st' m' ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.2

universe u

private def conversionDispatch (Γ : Source.Ctx)
    (motive : Option STy → (args : Syn (.list .expr)) → (σs : List STy) →
      Source.TypedArgs Γ args σs → (Σ τs, Source.TypedArgs Γ args τs) → Sort u)
    (x : Option STy) (args : Syn (.list .expr)) (σs : List STy)
    (da : Source.TypedArgs Γ args σs) (discr : Σ τs, Source.TypedArgs Γ args τs)
    (convert : ∀ (τ : STy) (a : Syn .expr) (σ : STy) (dx : Typed Γ a σ)
      (discr : Σ τs, Source.TypedArgs Γ (.cons a .nil) τs),
      x = some τ → motive (some τ) (.cons a .nil) [σ] (.cons dx .nil) discr)
    (fallback : ∀ (x' : Option STy) (args : Syn (.list .expr)) (σs : List STy)
      (da : Source.TypedArgs Γ args σs) (discr : Σ τs, Source.TypedArgs Γ args τs),
      x = x' → motive x' args σs da discr) : motive x args σs da discr :=
  show motive (id x) args σs da discr from
    match h : id x, args, σs, da with
    | some τ, .cons _ .nil, [σ], .cons dx .nil => convert τ _ σ dx discr h
    | _, args, σs, da => fallback _ args σs da discr h


private theorem conversion_some {motive : Syn (.list .expr) → Sort u}
    {x : Option STy} {τ : STy} {a : Syn .expr} {σ : STy} {dx : Typed Γ a σ}
    {discr : Σ τs, Source.TypedArgs Γ (.cons a .nil) τs} {h_1 h_2} (hx : x = some τ) :
    conversionDispatch Γ (fun _ args _ _ _ => motive args) x (.cons a .nil) [σ]
      (.cons dx .nil) discr h_1 h_2 = h_1 τ a σ dx discr hx := by
  subst hx
  rfl

private theorem conversion_none {motive x args σs da discr h_1 h_2} (hx : x = none) :
    conversionDispatch Γ motive x args σs da discr h_1 h_2 = h_2 x args σs da discr rfl := by
  subst hx; rfl
/-- A fixed dispatch head for the actual call procedure; proved by reduction. -/
private theorem call_dispatch {Γ : Source.Ctx} {n f args} :
    Typed.inferN (n+1) Γ (.call (.ident f) (.positional args)) =
      (Source.TypedArgs.inferN n Γ args >>= fun ⟨σs, da⟩ =>
        conversionDispatch Γ
          (fun _ args _ _ _ => Option (Σ τ, Typed Γ (.call (.ident f) (.positional args)) τ))
          (Γ.convTarget f) args σs da ⟨σs, da⟩
          (fun τ _ σ dx _ hct =>
            if he : STy.explicit Γ.isBase Γ.mapFree σ τ = true then
              pure ⟨τ, .convUser hct dx he⟩ else none)
          (fun _ _ σs da _ _ =>
            match hs : Γ.structOf f with
            | some dn =>
              match hf : Γ.env.structFields dn .memory with
              | some fs =>
                if hfit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true then
                  pure ⟨_, .structNew hs hf da hfit⟩ else none
              | none => none
            | none =>
              match hr : Γ.resolve f with
              | some (.builtin b) =>
                match hst : b.status, ht : b.callTy Γ.isBase Γ.mapFree σs with
                | .admitted _, some τ => pure ⟨τ, .builtinCall hr hst da ht⟩
                | _, _ => none
              | _ => Source.inferCall Γ f _ σs da)) := by
  rfl'

/-- Named-type conversion uses the actual singleton argument procedure before
conversion dispatch. Its child and nil tail consume the original inference ticks. -/
theorem inferN_convUser {f a σ τ n} {dx : Typed Γ a σ}
    (child : Typed.inferN (n + 1) Γ a = some ⟨σ, dx⟩)
    (target : Γ.convTarget f = some τ) (explicit : σ.explicit Γ.isBase Γ.mapFree τ = true) :
    Typed.inferN (n + 3) Γ (.call (.ident f) (.positional (.cons a .nil))) =
      some ⟨τ, .convUser target dx explicit⟩ := by
  have args : Source.TypedArgs.inferN (n + 2) Γ (.cons a .nil) =
      some ⟨[σ], .cons dx .nil⟩ := by
    show (Typed.inferN (n + 1) Γ a >>= _) = _
    rw [child]
    rfl
  rw [call_dispatch, args]
  dsimp only [bind, Option.bind]
  rw [conversion_some target]
  simp only [explicit, ↓reduceDIte]
  rfl

/-- The positional Source struct constructor uses actual argument inference,
conversion resolution, declaration lookup, and member-fit guards. -/
theorem inferN_structNew {n : Nat} {f : String} {args : Syn (.list .expr)}
    {σs : List STy} {da : Source.TypedArgs Γ args σs} {dn : Source.DeclName}
    {fs : List (String × STy)}
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩)
    (hc : Γ.convTarget f = none) (hs : Γ.structOf f = some dn)
    (hf : Γ.env.structFields dn .memory = some fs)
    (hfit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) =
      some ⟨_, .structNew hs hf da hfit⟩ := by
  rw [call_dispatch, ha]
  dsimp only [bind, Option.bind]
  rw [conversion_none hc]
  split <;> rename_i h <;> have he := h.symm.trans hs <;> cases he
  split <;> rename_i h <;> have he := h.symm.trans hf <;> cases he
  simp [hfit]

/-- Fractional constants are refused before typing or capture; no success
hypothesis can silently admit a nonintegral rational result. -/
theorem foldConst_fraction_refused {e : RawExpr} {a b : Int}
    (h : e.constRat? = some (a, b))
    (bad : (b == 0 || a % b != 0) = true) :
    e.foldConst = .error "a non-integral rational constant" := by
  simp [RawExpr.foldConst, h, bad]
  rfl

/-- Out-of-order effects cannot reach the struct callback. -/
theorem named_effect_refused (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr)
    (bad : (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = true)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr) :
    hoistWith C rc (.named f ns args) sc st m ≠ .ok ((out, st'), m') := by
  intro run
  have h := ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.1
  rw [bad] at h
  cases h

/-- The existing node callback, exposed only to state its recursive child
obligations. The definitional bridge below ties it to the actual producer. -/
def orderNamedStep (funs : List (Name × FunDecl)) : RawExpr → Except String RawExpr := fun
    | .call f as =>
      if funs.any (·.1 == f) then pure (.call f as)
      else if let some op := ModOp.ofName? f then
        match as with
        | [a, b, k] => pure (.modular op a b k)
        | _ => throw s!"{f} takes three uint arguments"
      else pure (.call f as)
    | .named f ns as => match funs.find? (·.1 == f) with
      | some (_, d) => do
        let ps := d.params.map (·.1)
        unless ns.length == ps.length && ps.all ns.contains do
          throw s!"{f}(\{…}) names each parameter of {f} once: {ps}"
        if ns != ps && as.any (·.hasIncDec) then
          throw s!"{f}(\{…}): an argument with an effect, out of the parameters' order"
        pure (.call f (ps.map fun p => (Semantics.lookupBy p (ns.zip as)).getD (.num 0)))
      | none => pure (.named f ns as)
    | e => pure e

/-- No new normalizer: this is the actual producer's node callback. -/
theorem orderNamed_eq_mapM (funs : List (Name × FunDecl)) (e : RawExpr) :
    e.orderNamed funs = e.mapM (orderNamedStep funs) := rfl

/-- Fuel passed to the children after the actual normalizer rewrites a node. -/
def orderNamedFuel (e : RawExpr) : Nat := RawExpr.mapMSlack + e.fuel - 1

/-- Every input has the successor fuel needed for the producer's root step. -/
theorem orderNamedFuel_succ (e : RawExpr) :
    orderNamedFuel e + 1 = RawExpr.mapMSlack + e.fuel := by
  unfold orderNamedFuel
  have h : 0 < RawExpr.mapMSlack + e.fuel := by unfold RawExpr.mapMSlack; omega
  omega

/-- Unfold the actual normalizer once; recursive calls retain its actual fuel. -/
theorem orderNamed_unfold (funs : List (Name × FunDecl)) (e : RawExpr) :
    e.orderNamed funs = RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel e + 1) e := by
  rw [orderNamed_eq_mapM]
  unfold RawExpr.mapM
  rw [orderNamedFuel_succ]

/-- Successful declared-function ordering retains both refusal guards and
recursively normalizes exactly the declaration-ordered arguments. Zero padding
and duplicate selections remain the producer's behavior, without a size premise. -/
theorem orderNamed_named_run (funs : List (Name × FunDecl)) (f g : String)
    (ns : List String) (args : List RawExpr) (out : RawExpr) (d : FunDecl)
    (found : funs.find? (·.1 == f) = some (g, d)) :
    (.named f ns args : RawExpr).orderNamed funs = .ok out ↔
    let ps := d.params.map (·.1)
    (ns.length == ps.length && ps.all ns.contains) = true ∧
      (ns != ps && args.any (·.hasIncDec)) = false ∧
      ∃ es, out = .call f es ∧
        (ps.map fun p => (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
          (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es := by
  dsimp only
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ]
  by_cases hn : (ns.length == (d.params.map (·.1)).length &&
    (d.params.map (·.1)).all ns.contains) = true
  · by_cases he : (ns != d.params.map (·.1) && args.any (·.hasIncDec)) = true
    · simp only [orderNamedStep, found, hn, he,
          ↓reduceIte, bind, pure, Except.bind,
          Except.pure, Bool.true_eq_false, false_and, and_false] <;> simp
    · cases child : ((d.params.map (·.1)).map fun p =>
        (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
          (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) <;>
        simp only [orderNamedStep, found, hn, he,
          ↓reduceIte, bind, pure, Except.bind,
          Except.pure, Bool.false_eq_true, true_and, child] <;> simp [eq_comm]
  · simp only [orderNamedStep, found, hn, ↓reduceIte,
          bind, Except.bind, Bool.false_eq_true, false_and] <;> simp

/-- Determinism identifies the actual transformed argument list supplied by the
local child equation; the producer success supplies all parent refusal guards. -/
theorem orderNamed_output {funs f g ns args out d es}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es) :
    out = .call f es := by
  obtain ⟨_, _, xs, hx, hc⟩ := (orderNamed_named_run funs f g ns args out d found).mp run
  have he : xs = es := Except.ok.inj (hc.symm.trans children)
  exact he ▸ hx

/-- Unclaimed normalized calls use canonical spellings of the actual recursive
outputs. The registry remains arbitrary, including claimed children. -/
theorem orderNamed_spells {funs f g ns args out d es ts}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts) :
    ExprX T R out (.call (.ident f) (.positional ts)) := by
  rw [orderNamed_output found run children]
  exact .call f unclaimed spells

/-- Actual Source call inference after named ordering: arguments use their
local inference equation, and callee dispatch is the existing procedure, not
an inference-completeness hypothesis. -/
theorem orderNamed_inferN {funs f g ns args out d es ts σs τ n}
    {da : Source.TypedArgs Γ ts σs}
    {dt : Typed Γ (.call (.ident f) (.positional ts)) τ}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (argsInfer : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (dispatch : CalleeInference.NotOther Γ f)
    (callee : Source.inferCall Γ f ts σs da = some ⟨τ, dt⟩) :
    ExprX T R out (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨τ, dt⟩ :=
  ⟨orderNamed_spells found run children unclaimed spells,
    (CalleeInference.inferN_call_dispatch argsInfer dispatch).trans callee⟩

/-- Claimed parents retain the actual registered callback's transformed-argument
spelling and its local Source inference equation; no v1 restriction or shared
semantic faithfulness assumption is introduced. -/
theorem orderNamed_claimed_inferN {funs f g ns args out d es c s τ n}
    {dt : Typed Γ s τ}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (registered : R.lookup f = some c) (spell : c.spell es = some s)
    (infer : Typed.inferN n Γ s = some ⟨τ, dt⟩) :
    ExprX T R out s ∧ Typed.inferN n Γ s = some ⟨τ, dt⟩ := by
  rw [orderNamed_output found run children]
  exact ⟨.claimed registered spell, infer⟩

/-- Undeclared names are retained for struct hoisting, with children recursively
normalized in their original order. This branch introduces no function guards. -/
theorem orderNamed_unresolved_run (funs : List (Name × FunDecl)) (f : String)
    (ns : List String) (args : List RawExpr) (out : RawExpr)
    (found : funs.find? (·.1 == f) = none) :
    (.named f ns args : RawExpr).orderNamed funs = .ok out ↔
      ∃ es, out = .named f ns es ∧ args.mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es := by
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ]
  simp only [orderNamedStep, found, pure_bind]
  cases child : args.mapM
    (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) <;>
    simp only [bind, pure, Except.bind, Except.pure] <;> simp [eq_comm]

/-- A declared function's name-set refusal prevents every successful output. -/
theorem orderNamed_names_refused {funs f g ns args out d}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (bad : (ns.length == (d.params.map (·.1)).length &&
      (d.params.map (·.1)).all ns.contains) = false) :
    (.named f ns args : RawExpr).orderNamed funs ≠ .ok out := by
  intro run
  have h := ((orderNamed_named_run funs f g ns args out d found).mp run).1
  rw [bad] at h
  cases h

/-- Out-of-order effects are refused before recursive function-argument work. -/
theorem orderNamed_effect_refused {funs f g ns args out d}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (bad : (ns != d.params.map (·.1) && args.any (·.hasIncDec)) = true) :
    (.named f ns args : RawExpr).orderNamed funs ≠ .ok out := by
  intro run
  have h := ((orderNamed_named_run funs f g ns args out d found).mp run).2.1
  rw [bad] at h
  cases h

/-- Actual selected declarations discharge call dispatch and call inference after
named ordering. Only child inference and the real overload/signature lookup
facts are supplied; no callee-inference success premise is required. -/
theorem orderNamed_selected_inferN {funs f g ns args out d es ts σs n ps rs}
    {da : Source.TypedArgs Γ ts σs} {fd : Source.Decl}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (argsInfer : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : (Γ.functions f).filter (CalleeSelection.fits Γ σs) = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) :
    ExprX T R out (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) =
        some ⟨STy.ret rs, CalleeSelection.typedCall da selected signature⟩ :=
  let member : fd ∈ (Γ.functions f).filter (CalleeSelection.fits Γ σs) :=
    selected.symm ▸ List.mem_cons_self
  orderNamed_inferN found run children unclaimed spells argsInfer
    (CalleeInference.notOther_of_functions (List.mem_filter.mp member).1)
    (CalleeSelection.inferCall_selected da selected signature)

/-- Actual Source children keep their frame; only the parent wraps. Claimed placement remains separate. -/
def evalWrapE {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (op : WrapOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ)
    (plan : Source.FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    Source.EM E Δ (Source.RVal E.layout τ) := do
  let (x, y) ← Source.evalPair G F n a b plan calldataKnown
  return .val (← Source.EM.lift (op.apply (← Source.getV x) y))

/-- Any actual child halt propagates with its resulting state, before wrapping. -/
theorem evalWrapE_child_halt {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (op : WrapOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ) (plan) (known : Bool)
    (st st' : Source.Locals E.layout Δ × Source.St E) (h : Source.Halt)
    (child : Source.evalPair G F n a b plan known st = (.error h, st')) :
    evalWrapE op G F n a b plan known st = (.error h, st') := by
  simp [evalWrapE, bind, ExceptT.bind, ExceptT.mk, StateT.bind, child, ExceptT.bindCont, pure, StateT.pure]

/-- Successful actual children supply the parent operands without changing their modes. -/
theorem evalWrapE_child_values {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (op : WrapOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ) (plan) (known : Bool)
    (st st' : Source.Locals E.layout Δ × Source.St E)
    (x : Source.Val E.layout τ) (y : Source.RVal E.layout σ)
    (child : Source.evalPair G F n a b plan known st = (.ok (.val x, y), st')) :
    evalWrapE op G F n a b plan known st = ((op.apply x y).map Source.RVal.val, st') := by
  simp [evalWrapE, bind, ExceptT.bind, ExceptT.mk, StateT.bind, child,
    ExceptT.bindCont, Source.getV, Source.EM.lift, Source.RVal.get,
    pure, Except.pure, ExceptT.pure, StateT.pure]
  cases op.apply x y <;> rfl

/-- Rebuild one producer node from actual child computations, without a second root rewrite. -/
def descend (H : RawExpr → Except String RawExpr) : RawExpr → Except String RawExpr
  | .field a g => return .field (← H a) g
  | .index a b => return .index (← H a) (← H b)
  | .binop op a b => return .binop op (← H a) (← H b)
  | .unop op a => return .unop op (← H a)
  | .ternary c a b => return .ternary (← H c) (← H a) (← H b)
  | .incDec op a => return .incDec op (← H a)
  | .newArr U k => return .newArr U (← H k)
  | .call f args => return .call f (← args.mapM H)
  | .modular op a b k => return .modular op (← H a) (← H b) (← H k)
  | .named f ns args => return .named f ns (← args.mapM H)
  | .tuple args => return .tuple (← args.mapM H)
  | .assign l r => return .assign (← H l) (← H r)
  | .opAssign op l r => return .opAssign op (← H l) (← H r)
  | e => pure e

/-- Every root shape uses the actual callback result and original input's child fuel. -/
theorem orderNamed_children {funs e root}
    (step : orderNamedStep funs e = .ok root) :
    e.orderNamed funs = descend
      (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel e)) root := by
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ, step]
  rfl

/-- A normalized field retains the actual recursive child's canonical spelling. -/
theorem orderNamed_field {funs a a' f s}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.field a f)) a = .ok a')
    (spell : ExprX T R a' s) :
    (.field a f : RawExpr).orderNamed funs = .ok (.field a' f) ∧
      ExprX T R (.field a' f) (.member s f) := by
  refine ⟨?_, .field f spell⟩
  rw [orderNamed_children (show orderNamedStep funs (.field a f) = .ok (.field a f) from rfl)]
  simp only [descend, child, bind, pure, Except.bind, Except.pure]

/-- An index rebuild uses separate equations for base and index at actual child fuel. -/
theorem orderNamed_index {funs a a' k k' s t}
    (base : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a k)) a = .ok a')
    (index : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a k)) k = .ok k')
    (sa : ExprX T R a' s) (sk : ExprX T R k' t) :
    (.index a k : RawExpr).orderNamed funs = .ok (.index a' k') ∧
      ExprX T R (.index a' k') (.index s (.some t)) := by
  refine ⟨?_, .index sa sk⟩
  rw [orderNamed_children (show orderNamedStep funs (.index a k) = .ok (.index a k) from rfl)]
  simp only [descend, base, index, bind, pure, Except.bind, Except.pure]

/-- Ordinary binary normalization retains the decoded operator and actual child spellings. -/
theorem orderNamed_binary {funs op f a b a' b' sa sb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (hop : Decode.binop op = some f) (hs : ExprX T R a' sa) (ht : ExprX T R b' sb) :
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      ExprX T R (.binop op a' b') (f sa sb) := by
  refine ⟨?_, .binop hop hs ht rfl⟩
  rw [orderNamed_children (show orderNamedStep funs (.binop op a b) = .ok (.binop op a b) from rfl)]
  simp only [descend, ha, hb, bind, pure, Except.bind, Except.pure]

/-- All five unary forms retain the canonical spelling of their normalized child. -/
theorem orderNamed_unary {funs op a a' sa}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.unop op a)) a = .ok a')
    (hs : ExprX T R a' sa) :
    (.unop op a : RawExpr).orderNamed funs = .ok (.unop op a') ∧
      ∃ t, ExprX T R (.unop op a') t := by
  constructor
  · rw [orderNamed_children (show orderNamedStep funs (.unop op a) = .ok (.unop op a) from rfl)]
    simp only [descend, ha, bind, pure, Except.bind, Except.pure]
  · cases op <;> first | exact ⟨_, .neg hs⟩ | exact ⟨_, .not hs⟩ | exact ⟨_, .bnot hs⟩ |
      exact ⟨_, .toInt hs⟩ | exact ⟨_, .toUint hs⟩

/-- Both prefix and suffix increment/decrement retain their actual normalized lvalue syntax. -/
theorem orderNamed_incDec {funs op a a' sa}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.incDec op a)) a = .ok a')
    (hs : ExprX T R a' sa) :
    (.incDec op a : RawExpr).orderNamed funs = .ok (.incDec op a') ∧
      ∃ t, ExprX T R (.incDec op a') t := by
  constructor
  · rw [orderNamed_children (show orderNamedStep funs (.incDec op a) = .ok (.incDec op a) from rfl)]
    simp only [descend, ha, bind, pure, Except.bind, Except.pure]
  · cases op <;> first | exact ⟨_, .preInc hs⟩ | exact ⟨_, .preDec hs⟩ |
      exact ⟨_, .postInc hs⟩ | exact ⟨_, .postDec hs⟩

/-- Conditional normalization reconstructs all three independently normalized syntax children. -/
theorem orderNamed_ternary {funs c a b c' a' b' sc sa sb}
    (hc : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) c = .ok c')
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) b = .ok b')
    (hs : ExprX T R c' sc) (ht : ExprX T R a' sa) (hu : ExprX T R b' sb) :
    (.ternary c a b : RawExpr).orderNamed funs = .ok (.ternary c' a' b') ∧
      ExprX T R (.ternary c' a' b') (.cond sc sa sb) := by
  refine ⟨?_, .ternary hs ht hu⟩
  rw [orderNamed_children (show orderNamedStep funs (.ternary c a b) = .ok (.ternary c a b) from rfl)]
  simp only [descend, hc, ha, hb, bind, pure, Except.bind, Except.pure]

/-- Ordinary assignment keeps separate actual child runs for lvalue and right side. -/
theorem orderNamed_assign {funs l r l' r' sl sr}
    (hl : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) l = .ok l')
    (hr : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) r = .ok r')
    (hs : ExprX T R l' sl) (ht : ExprX T R r' sr) :
    (.assign l r : RawExpr).orderNamed funs = .ok (.assign l' r') ∧
      ExprX T R (.assign l' r') (.assign .assign sl sr) := by
  refine ⟨?_, .assign hs ht⟩
  rw [orderNamed_children (show orderNamedStep funs (.assign l r) = .ok (.assign l r) from rfl)]
  simp only [descend, hl, hr, bind, pure, Except.bind, Except.pure]

/-- Compound assignment retains its actual decoded operator and normalized children. -/
theorem orderNamed_opAssign {funs op o l r l' r' sl sr}
    (hl : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.opAssign op l r)) l = .ok l')
    (hr : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.opAssign op l r)) r = .ok r')
    (hop : Decode.assignOp op = some o) (hs : ExprX T R l' sl) (ht : ExprX T R r' sr) :
    (.opAssign op l r : RawExpr).orderNamed funs = .ok (.opAssign op l' r') ∧
      ExprX T R (.opAssign op l' r') (.assign o sl sr) := by
  refine ⟨?_, .opAssign hop hs ht⟩
  rw [orderNamed_children (show orderNamedStep funs (.opAssign op l r) = .ok (.opAssign op l r) from rfl)]
  simp only [descend, hl, hr, bind, pure, Except.bind, Except.pure]

/-- Ordinary calls retain actual declaration/modular dispatch and recursively normalized arguments. -/
theorem orderNamed_call {funs f args es ts}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts) :
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident f) (.positional ts)) := by
  refine ⟨?_, .call f unclaimed spells⟩
  rw [orderNamed_children step]
  simp only [descend, children, bind, pure, Except.bind, Except.pure]

/-- Claimed positional calls use the registered spelling of the actual transformed argument list. -/
theorem orderNamed_claimed_call {funs f args es c t}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some c) (spell : c.spell es = some t) :
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧ ExprX T R (.call f es) t := by
  refine ⟨?_, .claimed registered spell⟩
  rw [orderNamed_children step]
  simp only [descend, children, bind, pure, Except.bind, Except.pure]

/-- A normalized registered call may generate a Source deletion. Actual lvalue
inference and both original refusal guards derive the parent inference; raw data
arguments need no fabricated typing or bijection with the generated location. -/
theorem orderNamed_claimed_delete_infer_eval {funs f args es entry sa τ n}
    {lhs : Source.LVal Γ sa τ}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.unaryPrefix .delete sa))
    (inference : Source.LVal.inferN n Γ sa = some ⟨τ, lhs⟩)
    (notMapping : τ.isMapping = false) (allowed : Γ.deleteRefused τ sa = false)
    (locationMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.unaryPrefix .delete sa) (.tuple []) := .delete lhs notMapping allowed
    let loc : AnnotatedExpr.LValue Γ.env Γ.tys τ := ⟨lhs.toR, locationMode⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.tuple []) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => locationMode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.unaryPrefix .delete sa) ∧
      Typed.inferN (n + 1) Γ (.unaryPrefix .delete sa) = some ⟨.tuple [], dt⟩ ∧
      (AnnotatedExpr.Term.expr built.erase).at [0] = some (.lval lhs.toR) ∧
      built.mode.child 0 = locationMode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.tuple []) (do
            Source.deleteLoc {F with checked := ambient} fuel
              (← loc.eval G {F with checked := ambient} fuel plan known)
            pure Source.RVal.unit)) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, inferN_delete inference notMapping allowed, rfl, rfl, ?_⟩
  · intro G F fuel plan known
    rfl

/-- Tuple spelling uses the actual normalized list, retaining its first two components and tail. -/
theorem orderNamed_tuple {funs args a b rest sa sb ts}
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.tuple args))) = .ok (a::b::rest))
    (ha : ExprX T R a sa) (hb : ExprX T R b sb) (tail : ComponentsX T R rest ts) :
    (.tuple args : RawExpr).orderNamed funs = .ok (.tuple (a::b::rest)) ∧
      ExprX T R (.tuple (a::b::rest)) (.tuple (.some sa) (.cons (.some sb) ts)) := by
  refine ⟨?_, .tuple ha hb tail⟩
  rw [orderNamed_children (show orderNamedStep funs (.tuple args) = .ok (.tuple args) from rfl)]
  simp only [descend, children, bind, pure, Except.bind, Except.pure]

/-- Normalizing an existing modular node retains all three actual child spellings. -/
theorem orderNamed_modular_node {funs op a b k a' b' k' sa sb sk}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.modular op a b k)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.modular op a b k)) b = .ok b')
    (hk : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.modular op a b k)) k = .ok k')
    (hs : ExprX T R a' sa) (ht : ExprX T R b' sb) (hu : ExprX T R k' sk) :
    (.modular op a b k : RawExpr).orderNamed funs = .ok (.modular op a' b' k') ∧
      ExprX T R (.modular op a' b' k')
        (.call (.ident op.toStr) (.positional (.cons sa (.cons sb (.cons sk .nil))))) := by
  refine ⟨?_, .modular op hs ht hu⟩
  rw [orderNamed_children (show orderNamedStep funs (.modular op a b k) = .ok (.modular op a b k) from rfl)]
  simp only [descend, ha, hb, hk, bind, pure, Except.bind, Except.pure]

/-- Wrapping normalization retains the operation tag and each child's own carrier. -/
theorem orderNamed_wrapping (C : Contract) (op : WrapOp) {funs a b a' b' sa sb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op.raw a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op.raw a b)) b = .ok b')
    (hs : Input T R C a' sa) (ht : Input T R C b' sb) :
    (.binop op.raw a b : RawExpr).orderNamed funs = .ok (.binop op.raw a' b') ∧
      Nonempty (Input T R C (.binop op.raw a' b') (op.syntax sa sb)) := by
  refine ⟨?_, ⟨.wrapping op hs ht⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.binop op.raw a b) = .ok (.binop op.raw a b) from rfl)]
  simp only [descend, ha, hb, bind, pure, Except.bind, Except.pure]

/-- Actual normalized arithmetic wrapping constructs both real common-type
conversions and independent child modes. All Source branch guards remain local. -/
theorem orderNamed_wrapping_arith (C : Contract) (op : WrapOp)
    {funs a b a' b' sa sb τa τb τ n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op.raw a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op.raw a b)) b = .ok b')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (kind : (op.syntax sa sb).binOp? = some (.arith, sa, sb))
    (constant : (op.syntax sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩)
    (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ)
    (numeric : τ.isNumeric = true)
    (division : ((op.syntax sa sb).isDivMod && τb.isZeroConst) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (op.syntax sa sb) τ := .arith kind da db common numeric division
    let left := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      (Source.common?_left common)
    let right := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      (Source.common?_right common)
    let built := AnnotatedExpr.Expr.binary (op.syntax sa sb).binOpName false left right
    (.binop op.raw a b : RawExpr).orderNamed funs = .ok (.binop op.raw a' b') ∧
      Nonempty (Input T R C (.binop op.raw a' b') (op.syntax sa sb)) ∧
      Typed.inferN (n + 1) Γ (op.syntax sa sb) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode [] = false ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: 0 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τ (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← right.eval G F fuel plan known
                            let x ← left.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← left.eval G F fuel plan known
                           let y ← right.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.binVal false (op.syntax sa sb).binOpName
            (← Source.getV x) (← Source.getV y))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_wrapping C op ha hb ca cb
  refine ⟨run, carrier, ?_, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    exact ArithmeticInference.inferBin_arith kind common numeric division
  · intro G F fuel plan known
    apply AnnotatedExpr.Expr.eval_binary
    cases op <;> rfl

/-- Constant collapse is an actual separate branch: no inferred child or
runtime child slot is required, even when the raw wrapping carrier survives. -/
theorem orderNamed_wrapping_const (C : Contract) (op : WrapOp)
    {funs a b a' b' sa sb q}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op.raw a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op.raw a b)) b = .ok b')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (constant : (op.syntax sa sb).const = some q) :
    ∃ dt : Typed Γ (op.syntax sa sb) (.rational q),
      (.binop op.raw a b : RawExpr).orderNamed funs = .ok (.binop op.raw a' b') ∧
      Nonempty (Input T R C (.binop op.raw a' b') (op.syntax sa sb)) ∧
      (∀ n, Typed.inferN (n + 1) Γ (op.syntax sa sb) = some ⟨.rational q, dt⟩) ∧
      dt.toR = .const q ∧
      (∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk dt.toR mode).eval G F (fuel + 1) plan known = pure (.const q)) := by
  have address : (op.syntax sa sb).isAddressLit = false := by cases op <;> rfl
  have hex : (op.syntax sa sb).hexLen? = none := by cases op <;> rfl
  obtain ⟨run, carrier⟩ := orderNamed_wrapping C op ha hb ca cb
  refine ⟨.const constant address hex, run, carrier, ?_, rfl, ?_⟩
  · intro n
    exact ArithmeticInference.inferN_const constant address hex
  · intro mode G F fuel plan known
    change AnnotatedExpr.evalE G F (fuel + 1) mode (.const q) plan known = _
    cases known <;> rfl

/-- Wrapping power retains the real base conversion, the amount's original
index and both independent child modes, with the actual inference guards. -/
theorem orderNamed_wrapping_pow (C : Contract)
    {funs a b a' b' sa sb τa τb n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop .powW a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop .powW a b)) b = .ok b')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (constant : (Syn.exp sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩)
    (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (integer : τa.shiftTy.isInt = true) (amount : τb.isAmount = true)
    (both : (sa.const.isSome && sb.const.isSome) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.exp sa sb) τa.shiftTy := .exp rfl da db integer amount both
    let base := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.shiftTy_conv
    let exponent : AnnotatedExpr.Expr Γ.env Γ.tys τb := ⟨db.toR, mb⟩
    let built := AnnotatedExpr.Expr.shiftLike .exp false base exponent amount
    (.binop .powW a b : RawExpr).orderNamed funs = .ok (.binop .powW a' b') ∧
      Nonempty (Input T R C (.binop .powW a' b') (.exp sa sb)) ∧
      Typed.inferN (n + 1) Γ (.exp sa sb) = some ⟨τa.shiftTy, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode [] = false ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τa.shiftTy (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← exponent.eval G F fuel plan known
                            let x ← base.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← base.eval G F fuel plan known
                           let y ← exponent.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.shiftVal false .exp
            (← Source.EM.lift y.amount) (← Source.getV x))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_wrapping C .pow ha hb ca cb
  refine ⟨run, carrier, ?_, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin rfl, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    exact ArithmeticInference.inferBin_exp rfl integer amount both
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_shiftLike G F fuel .exp false _ _ amount plan known

/-- Array allocation normalization keeps the actual type-name lookup and size carrier. -/
theorem orderNamed_newArr (C : Contract) {funs U n n' t s}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.newArr U n)) n = .ok n')
    (typeName : T.typeName U = some t) (size : Input T R C n' s) :
    (.newArr U n : RawExpr).orderNamed funs = .ok (.newArr U n') ∧
      Nonempty (Input T R C (.newArr U n') (.call (.new t) (.positional (.cons s .nil)))) := by
  refine ⟨?_, ⟨.newArr typeName size⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.newArr U n) = .ok (.newArr U n) from rfl)]
  simp only [descend, child, bind, pure, Except.bind, Except.pure]

/-- Normalized allocation derives actual inference from its size at the immediate
fuel. The size annotation survives intact, including allocation refusal and state. -/
theorem orderNamed_newArr_infer_eval (C : Contract) {funs U raw raw' t s σ τ n}
    {d : Typed Γ s σ}
    (child : RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.newArr U raw)) raw = .ok raw')
    (typeName : T.typeName U = some t) (size : Input T R C raw' s)
    (memoryType : t.ty Γ.env Γ.scope .memory = some τ) (newable : τ.newable = true)
    (inference : Typed.inferN n Γ s = some ⟨σ, d⟩) (index : σ.isIndex = true)
    (sizeMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.new t) (.positional (.cons s .nil))) τ :=
      .newArray memoryType newable d index
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => sizeMode)⟩
    (.newArr U raw : RawExpr).orderNamed funs = .ok (.newArr U raw') ∧
      Nonempty (Input T R C (.newArr U raw') (.call (.new t) (.positional (.cons s .nil)))) ∧
      Typed.inferN (n + 1) Γ (.call (.new t) (.positional (.cons s .nil))) = some ⟨τ, dt⟩ ∧
      built.at [0] = some ⟨σ, ⟨d.toR, sizeMode⟩⟩ ∧
      (∀ path, built.mode (0 :: path) = sizeMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let k ← Source.indexNat
            (← AnnotatedExpr.evalE G {F with checked := ambient} fuel sizeMode d.toR plan known)
          if 2 ^ 64 ≤ k then Source.EM.lift (Source.panic .alloc)
          else pure (.val (← Source.allocRef (← Source.EM.lift (Source.newData τ k)))))) := by
  dsimp only
  have run := orderNamed_newArr C child typeName size
  refine ⟨run.1, run.2, inferN_newArray memoryType newable inference index,
    rfl, (fun _ => rfl), ?_⟩
  · intro G F fuel plan known
    rfl

/-- Literal, name and environment leaves are retained by the actual normalizer. -/
theorem orderNamed_leaf {funs : List (Name × FunDecl)} {e : RawExpr}
    (leaf : match e with | .num _ | .name _ | .bool _ | .env _ => True | _ => False) :
    e.orderNamed funs = .ok e := by
  cases e <;> cases leaf <;> rw [orderNamed_children rfl] <;> rfl

/-- Boolean leaves use the actual positive-fuel Source branch and complete EM. -/
theorem orderNamed_bool_infer_eval {funs} (v : Bool) (n : Nat) (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (.lit (.bool v)) .bool := .bool v
    let built : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨dt.toR, mode⟩
    (RawExpr.bool v).orderNamed funs = .ok (.bool v) ∧
      ExprX T R (.bool v) (.lit (.bool v)) ∧
      Typed.inferN (n + 1) Γ (.lit (.bool v)) = some ⟨.bool, dt⟩ ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = pure (.val (.bool v))) := by
  refine ⟨orderNamed_leaf trivial, .bool v, rfl, rfl, ?_⟩
  intro G F fuel plan known
  cases known <;> rfl

/-- Numeric leaves retain the actual literal rational, without a word-size bound. -/
theorem orderNamed_num_infer_eval {funs} (k n : Nat) (mode : AnnotatedExpr.Mode) :
    let q := (Source.NumLit.dec k 0 0).value
    let dt : Typed Γ (Decode.num k) (.rational q) := .const rfl rfl rfl
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.rational q) := ⟨dt.toR, mode⟩
    (RawExpr.num k).orderNamed funs = .ok (.num k) ∧ ExprX T R (.num k) (Decode.num k) ∧
      Typed.inferN (n + 1) Γ (Decode.num k) = some ⟨.rational q, dt⟩ ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = pure (.const q)) := by
  refine ⟨orderNamed_leaf trivial, .num k, rfl, rfl, ?_⟩
  intro G F fuel plan known
  cases known <;> rfl

/-- A local leaf uses actual name/slot resolution, retaining the calldata guard. -/
theorem orderNamed_local_infer_eval {funs x i τ n}
    (resolved : Γ.resolve x = some (.loc i)) (slot : Γ.tys[i]? = some τ)
    (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (.ident x) τ := .loc resolved slot
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨dt.toR, mode⟩
    (RawExpr.name x).orderNamed funs = .ok (.name x) ∧ ExprX T R (.name x) (.ident x) ∧
      Typed.inferN (n + 1) Γ (.ident x) = some ⟨τ, dt⟩ ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (do return .val ((← Source.EM.locals).get (Source.Idx.ofGet? Γ.tys i slot)))) := by
  refine ⟨orderNamed_leaf trivial, .name x, ArgumentInference.inferN_loc resolved slot, rfl, ?_⟩
  intro G F fuel plan known
  change Source.withLibraryCalldata known τ (Source.withLibraryCalldata known τ _) = Source.withLibraryCalldata known τ _
  cases known <;> simp only [Source.withLibraryCalldata] <;> first | rfl | (split <;> rfl)

/-- State leaves preserve constant initializer delegation and storage read/reference
branches. Initializers are not children of the written expression's mode tree. -/
theorem orderNamed_state_infer_eval {funs x d τ n}
    (resolved : Γ.resolve x = some (.decls [d])) (variableType : d.varTy Γ.env = some τ)
    (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (.ident x) τ := .state resolved variableType
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨dt.toR, mode⟩
    (RawExpr.name x).orderNamed funs = .ok (.name x) ∧ ExprX T R (.name x) (.ident x) ∧
      Typed.inferN (n + 1) Γ (.ident x) = some ⟨τ, dt⟩ ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.evalE G {F with checked := mode []} (fuel + 1)
            (.state d variableType) plan known) := by
  refine ⟨orderNamed_leaf trivial, .name x, inferN_state resolved variableType, rfl, ?_⟩
  intro G F fuel plan known
  change Source.withLibraryCalldata known τ (Source.withLibraryCalldata known τ _) = Source.withLibraryCalldata known τ _
  cases known <;> simp only [Source.withLibraryCalldata] <;> first | rfl | (split <;> rfl)

/-- `this` is inferred from actual builtin resolution and scope, not its spelling alone. -/
theorem orderNamed_this_infer_eval {funs c n}
    (resolved : Γ.resolve "this" = some (.builtin .this)) (scope : Γ.scope = some c)
    (mode : AnnotatedExpr.Mode) :
    let τ := STy.contract ⟨none, c⟩
    let dt : Typed Γ (.ident "this") τ := .this resolved scope
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨dt.toR, mode⟩
    (RawExpr.name "this").orderNamed funs = .ok (.name "this") ∧
      ExprX T R (.name "this") (.ident "this") ∧
      Typed.inferN (n + 1) Γ (.ident "this") = some ⟨τ, dt⟩ ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = pure (.val (.contract F.this))) := by
  refine ⟨orderNamed_leaf trivial, .name "this", inferN_this resolved scope, rfl, ?_⟩
  intro G F fuel plan known
  cases known <;> rfl

/-- Environment tables remain arbitrary: an actual magic spelling and live Source
resolution/status/type/value guards derive the leaf, without child inference. -/
theorem orderNamed_env_magic_infer_eval {funs k g m b τ feature n}
    (spelled : T.env k = some (.member (.ident g) m))
    (resolved : Γ.resolve g = some (.builtin b))
    (admitted : b.memberStatus m = some (.admitted feature)) (memberType : b.memberTy m = some τ)
    (valueGuard : (b == .msg && m == "value" && !Γ.msgValue) = false)
    (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (.member (.ident g) m) τ := .magic resolved admitted memberType valueGuard
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨dt.toR, mode⟩
    (RawExpr.env k).orderNamed funs = .ok (.env k) ∧
      ExprX T R (.env k) (.member (.ident g) m) ∧
      Typed.inferN (n + 1) Γ (.member (.ident g) m) = some ⟨τ, dt⟩ ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (match (motive := (b : Source.Builtin) → (m : String) → (r : STy) → Source.EM Γ.env Γ.tys (Source.RVal Γ.env.layout r)) b, m, τ with
          | .msg, "sender", .address _ => pure (.val (.address F.sender))
          | .msg, "value", .int t => do return .val (← Source.EM.lift (Source.mkInt t F.value.val))
          | .block, "timestamp", .int t => do return .val (← Source.EM.lift (Source.mkInt t G.timestamp.val))
          | _, _, _ => Source.EM.halt (.stuck "magic member"))) := by
  refine ⟨orderNamed_leaf trivial, .env spelled,
    inferN_magic resolved admitted memberType valueGuard, rfl, ?_⟩
  intro G F fuel plan known
  unfold Source.Builtin.memberTy at memberType
  split at memberType <;> cases memberType <;> cases known <;> rfl

/-- An arbitrary environment table may select the self-address spelling.
Actual builtin/scope resolution derives inference; the real cast child and its
entire mode subtree remain, without a raw-key faithfulness assumption. -/
theorem orderNamed_env_selfAddress_infer_eval {funs k c n}
    (spelled : T.env k = some Decode.thisAddress)
    (resolved : Γ.resolve "this" = some (.builtin .this)) (scope : Γ.scope = some c)
    (mode : AnnotatedExpr.Mode) :
    let dt := Version.Self.typedAddress Γ resolved scope
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.address false) := ⟨dt.toR, mode⟩
    (RawExpr.env k).orderNamed funs = .ok (.env k) ∧ ExprX T R (.env k) Decode.thisAddress ∧
      Typed.inferN (n + 2) Γ Decode.thisAddress = some ⟨.address false, dt⟩ ∧
      built.at [0] = some ⟨.contract ⟨none, c⟩, ⟨.this c, mode.child 0⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = pure (.val (.address F.this))) := by
  refine ⟨orderNamed_leaf trivial, .env spelled, inferN_thisAddress resolved scope, rfl, ?_⟩
  intro G F fuel plan known
  cases known <;> rfl

/-- The selected own-balance spelling retains the actual address cast and both
mode subtrees. Complete state observations preserve world-code/ledger dispatch. -/
theorem orderNamed_env_selfBalance_infer_eval {funs k c n}
    (spelled : T.env k = some Decode.thisBalance)
    (resolved : Γ.resolve "this" = some (.builtin .this)) (scope : Γ.scope = some c)
    (mode : AnnotatedExpr.Mode) :
    let address := Version.Self.typedAddress Γ resolved scope
    let dt := Version.Self.typedBalance Γ resolved scope
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.int Source.IntTy.u256) := ⟨dt.toR, mode⟩
    (RawExpr.env k).orderNamed funs = .ok (.env k) ∧ ExprX T R (.env k) Decode.thisBalance ∧
      Typed.inferN (n + 3) Γ Decode.thisBalance = some ⟨.int Source.IntTy.u256, dt⟩ ∧
      built.at [0] = some ⟨.address false, ⟨address.toR, mode.child 0⟩⟩ ∧
      built.at [0, 0] = some ⟨.contract ⟨none, c⟩, ⟨.this c, fun path => mode (0 :: 0 :: path)⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
        (locals : Source.Locals Γ.env.layout Γ.tys) (state : Source.St Γ.env),
        built.eval G F (fuel + 3) plan known (locals, state) =
          (.ok (.val (Source.intWrap Source.IntTy.u256 (Version.Relation.ownBalance G F state).val)), (locals, state))) := by
  refine ⟨orderNamed_leaf trivial, .env spelled, inferN_thisBalance resolved scope, rfl, rfl, ?_⟩
  intro G F fuel plan known locals state
  cases known <;> rfl

/-- Unshadowed modular builtins normalize their actual recursive children. -/
theorem orderNamed_modular {funs f op a b k a' b' k' sa sb sk}
    (hs : funs.any (fun p : Name × FunDecl => p.1 == f) = false)
    (hm : ModOp.ofName? f = some op)
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a,b,k])) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a,b,k])) b = .ok b')
    (hk : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a,b,k])) k = .ok k')
    (sa' : ExprX T R a' sa) (sb' : ExprX T R b' sb) (sk' : ExprX T R k' sk) :
    (.call f [a,b,k] : RawExpr).orderNamed funs = .ok (.modular op a' b' k') ∧
      ExprX T R (.modular op a' b' k')
        (.call (.ident op.toStr) (.positional (.cons sa (.cons sb (.cons sk .nil))))) := by
  refine ⟨?_, .modular op sa' sb' sk'⟩
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ]
  simp only [orderNamedStep, hs, hm, Bool.false_eq_true, ↓reduceIte, bind, pure, Except.bind, Except.pure, ha, hb, hk]


/-- Actual builtin inference uses child inference and the real status/type guards. -/
theorem inferN_builtin {Γ : Source.Ctx} {n f args σs b τ feature}
    {da : Source.TypedArgs Γ args σs}
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩)
    (hr : Γ.resolve f = some (.builtin b)) (hst : b.status = .admitted feature)
    (ht : b.callTy Γ.isBase Γ.mapFree σs = some τ) :
    Typed.inferN (n+1) Γ (.call (.ident f) (.positional args)) =
      some ⟨τ, .builtinCall hr hst da ht⟩ := by
  rw [call_dispatch, ha]
  dsimp only [bind, Option.bind]
  rw [conversion_none (show Γ.convTarget f = none by simp [Source.Ctx.convTarget, hr])]
  have hs : Γ.structOf f = none := by simp only [Source.Ctx.structOf, hr]
  split
  · rename_i dn hs'; rw [hs] at hs'; cases hs'
  · split
    · rename_i b' hr'
      have he : b' = b := by cases hr'.symm.trans hr; rfl
      subst b'
      split
      · rename_i feature' τ' hst' ht'
        have hf : feature' = feature := by cases hst'.symm.trans hst; rfl
        have ht' : τ' = τ := Option.some.inj (ht'.symm.trans ht)
        subst feature'; subst τ'; rfl
      · simp_all
    · rename_i h
      exact False.elim (h b hr)



/-- A positional call retains every successful child carrier and uses actual
Source argument inference and builtin guards. The callback equation is one node,
not a parent normalization or inference certificate; its original fuel is kept. -/
theorem orderNamed_call_builtin_infer_eval (C : Contract)
    {funs f args σs b τ feature n} (pairs : List (RawExpr × Syn .expr))
    {da : Source.TypedArgs Γ (pairs.foldr (fun p ts => .cons p.2 ts) .nil) σs}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok (pairs.map Prod.fst))
    (unclaimed : R.claims f = false)
    (carriers : ∀ i : Fin pairs.length, Input T R C (pairs[i]).1 (pairs[i]).2)
    (inference : Source.TypedArgs.inferN n Γ
      (pairs.foldr (fun p ts => .cons p.2 ts) .nil) = some ⟨σs, da⟩)
    (resolved : Γ.resolve f = some (.builtin b)) (admitted : b.status = .admitted feature)
    (callType : b.callTy Γ.isBase Γ.mapFree σs = some τ)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let ts := pairs.foldr (fun p ts => .cons p.2 ts) .nil
    let dt : Typed Γ (.call (.ident f) (.positional ts)) τ :=
      .builtinCall resolved admitted da callType
    let built := AnnotatedExpr.Expr.builtin ambient b ⟨da.toR, argumentMode⟩ callType
    (.call f args : RawExpr).orderNamed funs = .ok (.call f (pairs.map Prod.fst)) ∧
      Nonempty (Input T R C (.call f (pairs.map Prod.fst)) (.call (.ident f) (.positional ts))) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode [] = ambient ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (AnnotatedExpr.evalBuiltin G {F with checked := ambient} fuel argumentMode
            b da.toR τ plan known)) := by
  dsimp only
  refine ⟨?_, ⟨.call f unclaimed carriers⟩,
    inferN_builtin inference resolved admitted callType, rfl, rfl, (fun _ => rfl), ?_⟩
  · rw [orderNamed_children step]
    simp only [descend, children, bind, pure, Except.bind, Except.pure]
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_builtin G F fuel ambient b _ callType plan known

/-- Positional internal construction from actual child carriers, argument inference
and real selection guards; converted occurrences and full helper EM are retained. -/
theorem orderNamed_call_internal_infer_eval (C : Contract)
    {funs f args es ts σs n ps rs}
    {da : Source.TypedArgs Γ ts σs} {fd : Source.Decl}
    (pairs : List (RawExpr × Syn .expr))
    (values : pairs.map Prod.fst = es)
    (terms : pairs.foldr (fun p ts => .cons p.2 ts) .nil = ts)
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (unclaimed : R.claims f = false)
    (carriers : ∀ i : Fin pairs.length, Input T R C (pairs[i]).1 (pairs[i]).2)
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : (Γ.functions f).filter (CalleeSelection.fits Γ σs) = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs))
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let fit : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
      have hp := Source.mem_of_filter_eq selected
      simpa only [CalleeSelection.fits, signature] using hp
    let converted := da.toR.convert ps fit
    let dt := CalleeSelection.typedCall da selected signature
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (STy.ret rs) :=
      ⟨.call fd signature converted, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      Nonempty (Input T R C (.call f es) (.call (.ident f) (.positional ts))) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨STy.ret rs, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ path σ (e : Source.RExpr Γ.env Γ.tys σ),
        (AnnotatedExpr.Term.convArgs converted).at path = some (.expr e) ↔
          (AnnotatedExpr.Term.args da.toR).at path = some (.expr e)) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (STy.ret rs) (do
          let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
            argumentMode converted plan known
          let (r, _) ← Source.EM.sub (Source.L0 Γ.env)
            (Source.callInternal G {F with checked := ambient} fuel fd vs rs plan known)
          pure r)) := by
  have inputs : Nonempty (Input T R C (.call f es) (.call (.ident f) (.positional ts))) := by
    rw [← values, ← terms]
    exact ⟨.call f unclaimed carriers⟩
  have run : (.call f args : RawExpr).orderNamed funs = .ok (.call f es) := by
    rw [orderNamed_children step]
    simp only [descend, children, bind, pure, Except.bind, Except.pure]
  dsimp only
  have member : fd ∈ (Γ.functions f).filter (CalleeSelection.fits Γ σs) :=
    selected.symm ▸ List.mem_cons_self
  have inferred := (CalleeInference.inferN_call_dispatch inference
    (CalleeInference.notOther_of_functions (List.mem_filter.mp member).1)).trans
      (CalleeSelection.inferCall_selected da selected signature)
  refine ⟨run, inputs, inferred, rfl, (fun _ => rfl), ?_, ?_⟩
  · intro path σ e
    exact AnnotatedExpr.Term.convert_occurrence da.toR _ path e
  · intro G F fuel plan known
    rfl


/-- Positional struct construction from actual child carriers, argument inference
and real selection guards; converted occurrences and full helper EM are retained. -/
theorem orderNamed_call_struct_infer_eval (C : Contract)
    {funs f args es ts σs n dn fs}
    {da : Source.TypedArgs Γ ts σs}
    (pairs : List (RawExpr × Syn .expr))
    (values : pairs.map Prod.fst = es)
    (terms : pairs.foldr (fun p ts => .cons p.2 ts) .nil = ts)
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (unclaimed : R.claims f = false)
    (carriers : ∀ i : Fin pairs.length, Input T R C (pairs[i]).1 (pairs[i]).2)
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (conversion : Γ.convTarget f = none) (selected : Γ.structOf f = some dn)
    (fields : Γ.env.structFields dn .memory = some fs)
    (fit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident f) (.positional ts)) (.struct .memory dn) :=
      .structNew selected fields da fit
    let converted := da.toR.convert (fs.map Prod.snd) fit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.struct .memory dn) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      Nonempty (Input T R C (.call f es) (.call (.ident f) (.positional ts))) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨_, dt⟩ ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ path σ (e : Source.RExpr Γ.env Γ.tys σ),
        (AnnotatedExpr.Term.convArgs converted).at path = some (.expr e) ↔
          (AnnotatedExpr.Term.args da.toR).at path = some (.expr e)) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.struct .memory dn) (do
            let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
              argumentMode converted plan known
            let values ← Source.fieldsOf vs (Γ.env.layout.fields dn)
            pure (.val (← Source.allocRef (Source.Data.struct values))))) := by
  have inputs : Nonempty (Input T R C (.call f es) (.call (.ident f) (.positional ts))) := by
    rw [← values, ← terms]
    exact ⟨.call f unclaimed carriers⟩
  have run : (.call f args : RawExpr).orderNamed funs = .ok (.call f es) := by
    rw [orderNamed_children step]
    simp only [descend, children, bind, pure, Except.bind, Except.pure]
  dsimp only
  refine ⟨run, inputs, inferN_structNew inference conversion selected fields fit,
    (fun _ => rfl), ?_, ?_⟩
  · intro path σ e
    exact AnnotatedExpr.Term.convert_occurrence da.toR _ path e
  · intro G F fuel plan known
    rfl


/-- Ordinary named-type casts use actual child normalization/inference and live
conversion selection. Inference has list ticks; runtime retains one cast child. -/
theorem orderNamed_call_convUser_infer_eval (C : Contract) {funs f a a' sa σ τ n}
    {dx : Typed Γ sa σ}
    (step : orderNamedStep funs (.call f [a]) = .ok (.call f [a]))
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a])) a = .ok a')
    (unclaimed : R.claims f = false) (carrier : Input T R C a' sa)
    (inference : Typed.inferN (n + 1) Γ sa = some ⟨σ, dx⟩)
    (target : Γ.convTarget f = some τ) (explicit : σ.explicit Γ.isBase Γ.mapFree τ = true)
    (childMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident f) (.positional (.cons sa .nil))) τ := .convUser target dx explicit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => childMode)⟩
    (RawExpr.call f [a]).orderNamed funs = .ok (.call f [a']) ∧
      Nonempty (Input T R C (.call f [a']) (.call (.ident f) (.positional (.cons sa .nil)))) ∧
      Typed.inferN (n + 3) Γ (.call (.ident f) (.positional (.cons sa .nil))) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode [] = ambient ∧
      built.at [0] = some ⟨σ, ⟨dx.toR, childMode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let value ← (⟨dx.toR, childMode⟩ : AnnotatedExpr.Expr Γ.env Γ.tys σ).eval G F fuel plan known
          Source.convExplicitRV {F with checked := ambient} fuel τ value)) := by
  have carriers : ∀ i : Fin [(a', sa)].length, Input T R C ([(a', sa)][i]).1 ([(a', sa)][i]).2 := by
    intro ⟨i, hi⟩
    have hz : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst i
    exact carrier
  refine ⟨?_, ⟨.call f unclaimed carriers⟩, inferN_convUser inference target explicit, rfl, rfl, rfl, ?_⟩
  · rw [orderNamed_children step]
    simp only [descend, child, List.mapM_cons, List.mapM_nil, bind, pure, Except.bind, Except.pure]
  · intro G F fuel plan known
    change Source.withLibraryCalldata known τ (do
      let value ← AnnotatedExpr.evalE G {F with checked := ambient} fuel childMode dx.toR plan known
      Source.convExplicitRV {F with checked := ambient} fuel τ value) = _
    rw [AnnotatedExpr.evalE_checked]
    rfl

/-- A registered spelling can generate a different named-type conversion and
source argument; opaque raw payloads are never given fabricated child typing. -/
theorem orderNamed_claimed_call_convUser_infer_eval {funs f args es entry name sa σ τ n}
    {dx : Typed Γ sa σ}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident name) (.positional (.cons sa .nil))))
    (inference : Typed.inferN (n + 1) Γ sa = some ⟨σ, dx⟩)
    (target : Γ.convTarget name = some τ) (explicit : σ.explicit Γ.isBase Γ.mapFree τ = true)
    (childMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident name) (.positional (.cons sa .nil))) τ := .convUser target dx explicit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => childMode)⟩
    (RawExpr.call f args).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident name) (.positional (.cons sa .nil))) ∧
      Typed.inferN (n + 3) Γ (.call (.ident name) (.positional (.cons sa .nil))) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode [] = ambient ∧
      built.at [0] = some ⟨σ, ⟨dx.toR, childMode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let value ← (⟨dx.toR, childMode⟩ : AnnotatedExpr.Expr Γ.env Γ.tys σ).eval G F fuel plan known
          Source.convExplicitRV {F with checked := ambient} fuel τ value)) := by
  obtain ⟨run, spelling⟩ := orderNamed_claimed_call step children registered spelled
  refine ⟨run, spelling, inferN_convUser inference target explicit, rfl, rfl, rfl, ?_⟩
  intro G F fuel plan known
  change Source.withLibraryCalldata known τ (do
    let value ← AnnotatedExpr.evalE G {F with checked := ambient} fuel childMode dx.toR plan known
    Source.convExplicitRV {F with checked := ambient} fuel τ value) = _
  rw [AnnotatedExpr.evalE_checked]
  rfl

/-- Named ordering followed by live builtin resolution derives actual parent
inference and the entire annotated builtin action from the selected children. -/
theorem orderNamed_builtin_infer_eval {funs f g ns args d es ts σs b τ feature n}
    {da : Source.TypedArgs Γ ts σs}
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length &&
      (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false)
    (children : ((d.params.map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (resolved : Γ.resolve f = some (.builtin b)) (admitted : b.status = .admitted feature)
    (callType : b.callTy Γ.isBase Γ.mapFree σs = some τ)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident f) (.positional ts)) τ :=
      .builtinCall resolved admitted da callType
    let built := AnnotatedExpr.Expr.builtin ambient b ⟨da.toR, argumentMode⟩ callType
    (.named f ns args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode [] = ambient ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (AnnotatedExpr.evalBuiltin G {F with checked := ambient} fuel argumentMode
            b da.toR τ plan known)) := by
  dsimp only
  refine ⟨?_, .call f unclaimed spells, inferN_builtin inference resolved admitted callType,
    rfl, rfl, (fun _ => rfl), ?_⟩
  · exact (orderNamed_named_run funs f g ns args (.call f es) d found).mpr
      ⟨names, effects, es, rfl, children⟩
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_builtin G F fuel ambient b _ callType plan known

/-- A registered named result may spell a different Source builtin and may hide
raw data. Only its actual selected spelling and child inference are required. -/
theorem orderNamed_claimed_builtin_infer_eval
    {funs f g ns args d es entry target ts σs b τ feature n}
    {da : Source.TypedArgs Γ ts σs}
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length &&
      (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false)
    (children : ((d.params.map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (selected : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (resolved : Γ.resolve target = some (.builtin b)) (admitted : b.status = .admitted feature)
    (callType : b.callTy Γ.isBase Γ.mapFree σs = some τ)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident target) (.positional ts)) τ :=
      .builtinCall resolved admitted da callType
    let built := AnnotatedExpr.Expr.builtin ambient b ⟨da.toR, argumentMode⟩ callType
    (.named f ns args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (AnnotatedExpr.evalBuiltin G {F with checked := ambient} fuel argumentMode
            b da.toR τ plan known)) := by
  dsimp only
  refine ⟨?_, .claimed selected spelled, inferN_builtin inference resolved admitted callType,
    rfl, (fun _ => rfl), ?_⟩
  · exact (orderNamed_named_run funs f g ns args (.call f es) d found).mpr
      ⟨names, effects, es, rfl, children⟩
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_builtin G F fuel ambient b _ callType plan known

/-- Actual selected named calls retain converted arguments and the full internal
call action. Callee-body dispatch, its extra tick and checked reset stay delegated. -/
theorem orderNamed_internal_infer_eval {funs f g ns args d es ts σs n ps rs}
    {da : Source.TypedArgs Γ ts σs} {fd : Source.Decl}
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length &&
      (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false)
    (children : ((d.params.map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : (Γ.functions f).filter (CalleeSelection.fits Γ σs) = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs))
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let fit : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
      have hp := Source.mem_of_filter_eq selected
      simpa only [CalleeSelection.fits, signature] using hp
    let converted := da.toR.convert ps fit
    let dt := CalleeSelection.typedCall da selected signature
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (STy.ret rs) :=
      ⟨.call fd signature converted, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.named f ns args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨STy.ret rs, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ path σ (e : Source.RExpr Γ.env Γ.tys σ),
        (AnnotatedExpr.Term.convArgs converted).at path = some (.expr e) ↔
          (AnnotatedExpr.Term.args da.toR).at path = some (.expr e)) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (STy.ret rs) (do
          let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
            argumentMode converted plan known
          let (r, _) ← Source.EM.sub (Source.L0 Γ.env)
            (Source.callInternal G {F with checked := ambient} fuel fd vs rs plan known)
          pure r)) := by
  dsimp only
  have run := (orderNamed_named_run funs f g ns args (.call f es) d found).mpr
    ⟨names, effects, es, rfl, children⟩
  have inferred := orderNamed_selected_inferN found run children unclaimed spells
    inference selected signature
  refine ⟨run, inferred.1, inferred.2, rfl, (fun _ => rfl), ?_, ?_⟩
  · intro path σ e
    exact AnnotatedExpr.Term.convert_occurrence da.toR _ path e
  · intro G F fuel plan known
    rfl

/-- Registered named calls retain the actual selected internal target and helper
conversions, without identifying raw data arguments with Source argument slots. -/
theorem orderNamed_claimed_internal_infer_eval
    {funs f g ns args d es entry target ts σs n ps rs}
    {da : Source.TypedArgs Γ ts σs} {fd : Source.Decl}
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length &&
      (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false)
    (children : ((d.params.map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : (Γ.functions target).filter (CalleeSelection.fits Γ σs) = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs))
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let fit : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
      have hp := Source.mem_of_filter_eq selected
      simpa only [CalleeSelection.fits, signature] using hp
    let converted := da.toR.convert ps fit
    let dt := CalleeSelection.typedCall da selected signature
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (STy.ret rs) :=
      ⟨.call fd signature converted, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.named f ns args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨STy.ret rs, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (STy.ret rs) (do
          let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
            argumentMode converted plan known
          let (r, _) ← Source.EM.sub (Source.L0 Γ.env)
            (Source.callInternal G {F with checked := ambient} fuel fd vs rs plan known)
          pure r)) := by
  dsimp only
  have member : fd ∈ (Γ.functions target).filter (CalleeSelection.fits Γ σs) :=
    selected.symm ▸ List.mem_cons_self
  have inferred := (CalleeInference.inferN_call_dispatch inference
    (CalleeInference.notOther_of_functions (List.mem_filter.mp member).1)).trans
      (CalleeSelection.inferCall_selected da selected signature)
  refine ⟨?_, .claimed registered spelled, inferred, rfl, (fun _ => rfl), ?_⟩
  · exact (orderNamed_named_run funs f g ns args (.call f es) d found).mpr
      ⟨names, effects, es, rfl, children⟩
  · intro G F fuel plan known
    rfl

/-- Named ordering and actual Source struct selection preserve the converted
member arguments, their complete modes, and the allocation computation. -/
theorem orderNamed_struct_infer_eval {funs f g ns args d es ts σs n dn fs}
    {da : Source.TypedArgs Γ ts σs}
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length &&
      (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false)
    (children : ((d.params.map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (conversion : Γ.convTarget f = none) (selected : Γ.structOf f = some dn)
    (fields : Γ.env.structFields dn .memory = some fs)
    (fit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident f) (.positional ts)) (.struct .memory dn) :=
      .structNew selected fields da fit
    let converted := da.toR.convert (fs.map Prod.snd) fit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.struct .memory dn) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.named f ns args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨_, dt⟩ ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ path σ (e : Source.RExpr Γ.env Γ.tys σ),
        (AnnotatedExpr.Term.convArgs converted).at path = some (.expr e) ↔
          (AnnotatedExpr.Term.args da.toR).at path = some (.expr e)) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.struct .memory dn) (do
            let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
              argumentMode converted plan known
            let values ← Source.fieldsOf vs (Γ.env.layout.fields dn)
            pure (.val (← Source.allocRef (Source.Data.struct values))))) := by
  dsimp only
  refine ⟨?_, .call f unclaimed spells,
    inferN_structNew inference conversion selected fields fit, (fun _ => rfl), ?_, ?_⟩
  · exact (orderNamed_named_run funs f g ns args (.call f es) d found).mpr
      ⟨names, effects, es, rfl, children⟩
  · intro path σ e
    exact AnnotatedExpr.Term.convert_occurrence da.toR _ path e
  · intro G F fuel plan known
    rfl

/-- Registered named spellings may generate a different struct and argument list.
Only the actual spelling and immediate Source inference/selection are consumed. -/
theorem orderNamed_claimed_struct_infer_eval
    {funs f g ns args d es entry target ts σs n dn fs}
    {da : Source.TypedArgs Γ ts σs}
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length &&
      (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false)
    (children : ((d.params.map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (conversion : Γ.convTarget target = none) (selected : Γ.structOf target = some dn)
    (fields : Γ.env.structFields dn .memory = some fs)
    (fit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident target) (.positional ts)) (.struct .memory dn) :=
      .structNew selected fields da fit
    let converted := da.toR.convert (fs.map Prod.snd) fit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.struct .memory dn) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.named f ns args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨_, dt⟩ ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.struct .memory dn) (do
            let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
              argumentMode converted plan known
            let values ← Source.fieldsOf vs (Γ.env.layout.fields dn)
            pure (.val (← Source.allocRef (Source.Data.struct values))))) := by
  dsimp only
  refine ⟨?_, .claimed registered spelled,
    inferN_structNew inference conversion selected fields fit, (fun _ => rfl), ?_⟩
  · exact (orderNamed_named_run funs f g ns args (.call f es) d found).mpr
      ⟨names, effects, es, rfl, children⟩
  · intro G F fuel plan known
    rfl

/-- A registered positional spelling may generate builtin syntax and ignore
raw data. Only the transformed argument spelling and actual Source child procedure
and selection guards are used; full independent argument modes and EM remain. -/
theorem orderNamed_claimed_call_builtin_infer_eval
    {funs f args es entry target ts σs b τ feature n}
    {da : Source.TypedArgs Γ ts σs}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (selected : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (resolved : Γ.resolve target = some (.builtin b)) (admitted : b.status = .admitted feature)
    (callType : b.callTy Γ.isBase Γ.mapFree σs = some τ)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident target) (.positional ts)) τ :=
      .builtinCall resolved admitted da callType
    let built := AnnotatedExpr.Expr.builtin ambient b ⟨da.toR, argumentMode⟩ callType
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (AnnotatedExpr.evalBuiltin G {F with checked := ambient} fuel argumentMode
            b da.toR τ plan known)) := by
  dsimp only
  refine ⟨?_, .claimed selected spelled, inferN_builtin inference resolved admitted callType,
    rfl, (fun _ => rfl), ?_⟩
  · exact (orderNamed_claimed_call (T := T) step children selected spelled).1
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_builtin G F fuel ambient b _ callType plan known


/-- A registered positional spelling may generate internal syntax and ignore
raw data. Only the transformed argument spelling and actual Source child procedure
and selection guards are used; full independent argument modes and EM remain. -/
theorem orderNamed_claimed_call_internal_infer_eval
    {funs f args es entry target ts σs n ps rs}
    {da : Source.TypedArgs Γ ts σs} {fd : Source.Decl}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : (Γ.functions target).filter (CalleeSelection.fits Γ σs) = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs))
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let fit : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
      have hp := Source.mem_of_filter_eq selected
      simpa only [CalleeSelection.fits, signature] using hp
    let converted := da.toR.convert ps fit
    let dt := CalleeSelection.typedCall da selected signature
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (STy.ret rs) :=
      ⟨.call fd signature converted, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨STy.ret rs, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (STy.ret rs) (do
          let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
            argumentMode converted plan known
          let (r, _) ← Source.EM.sub (Source.L0 Γ.env)
            (Source.callInternal G {F with checked := ambient} fuel fd vs rs plan known)
          pure r)) := by
  dsimp only
  have member : fd ∈ (Γ.functions target).filter (CalleeSelection.fits Γ σs) :=
    selected.symm ▸ List.mem_cons_self
  have inferred := (CalleeInference.inferN_call_dispatch inference
    (CalleeInference.notOther_of_functions (List.mem_filter.mp member).1)).trans
      (CalleeSelection.inferCall_selected da selected signature)
  refine ⟨?_, .claimed registered spelled, inferred, rfl, (fun _ => rfl), ?_⟩
  · exact (orderNamed_claimed_call (T := T) step children registered spelled).1
  · intro G F fuel plan known
    rfl


/-- A registered positional spelling may generate struct syntax and ignore
raw data. Only the transformed argument spelling and actual Source child procedure
and selection guards are used; full independent argument modes and EM remain. -/
theorem orderNamed_claimed_call_struct_infer_eval
    {funs f args es entry target ts σs n dn fs}
    {da : Source.TypedArgs Γ ts σs}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (conversion : Γ.convTarget target = none) (selected : Γ.structOf target = some dn)
    (fields : Γ.env.structFields dn .memory = some fs)
    (fit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident target) (.positional ts)) (.struct .memory dn) :=
      .structNew selected fields da fit
    let converted := da.toR.convert (fs.map Prod.snd) fit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.struct .memory dn) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨_, dt⟩ ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.struct .memory dn) (do
            let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
              argumentMode converted plan known
            let values ← Source.fieldsOf vs (Γ.env.layout.fields dn)
            pure (.val (← Source.allocRef (Source.Data.struct values))))) := by
  dsimp only
  refine ⟨?_, .claimed registered spelled,
    inferN_structNew inference conversion selected fields fit, (fun _ => rfl), ?_⟩
  · exact (orderNamed_claimed_call (T := T) step children registered spelled).1
  · intro G F fuel plan known
    rfl


/-- Ordinary fields preserve a nested original-input carrier, including wrapping tags. -/
theorem orderNamed_input_field (C : Contract) {funs a a' f s}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.field a f)) a = .ok a')
    (carrier : Input T R C a' s) :
    (.field a f : RawExpr).orderNamed funs = .ok (.field a' f) ∧
      Nonempty (Input T R C (.field a' f) (.member s f)) := by
  refine ⟨?_, ⟨.field f carrier⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.field a f) = .ok (.field a f) from rfl)]
  simp only [descend, child, bind, pure, Except.bind, Except.pure]

/-- The actual magic-namespace prefix tried before ordinary member inference. -/
def memberMagic (Γ : Source.Ctx) (a : Syn .expr) (m : String) :
    Option (Source.Inferred Γ (.member a m)) :=
  match a with | .ident g => Source.tryMagic Γ g m | _ => none

private theorem inferN_length {a τ ρ n} {da : Typed Γ a τ}
    (magic : memberMagic Γ a "length" = none)
    (child : Typed.inferN n Γ a = some ⟨τ, da⟩) (length : τ.lengthTy = some ρ) :
    Typed.inferN (n + 1) Γ (.member a "length") = some ⟨ρ, .length da length⟩ := by
  show (memberMagic Γ a "length").orElse _ = _
  rw [magic, Option.orElse_none, child]
  dsimp only [bind, Option.bind]
  split
  · rename_i ρ' selected
    cases Option.some.inj (selected.symm.trans length)
    rfl
  · rename_i failed
    cases failed.symm.trans length

/-- Length normalization derives actual inference and retains the complete child
annotation, all admitted source types, and Source's length result/refusal branches. -/
theorem orderNamed_length_infer_eval (C : Contract) {funs a a' sa τ ρ n}
    {da : Typed Γ sa τ}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.field a "length")) a = .ok a')
    (carrier : Input T R C a' sa) (magic : memberMagic Γ sa "length" = none)
    (inference : Typed.inferN n Γ sa = some ⟨τ, da⟩) (length : τ.lengthTy = some ρ)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.member sa "length") ρ := .length da length
    let base : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨da.toR, mode⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys ρ :=
      ⟨.length base.erase length, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.field a "length" : RawExpr).orderNamed funs = .ok (.field a' "length") ∧
      Nonempty (Input T R C (.field a' "length") (.member sa "length")) ∧
      Typed.inferN (n + 1) Γ (.member sa "length") = some ⟨ρ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0] = some ⟨τ, base⟩ ∧ (∀ path, built.mode (0 :: path) = mode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known ρ (do
          let k ← Source.lengthOf {F with checked := ambient} (← Source.getV (← base.eval G F fuel plan known))
          match (motive := (r : STy) → Source.EM Γ.env Γ.tys (Source.RVal Γ.env.layout r)) ρ with
          | .int t => return .val (Source.intWrap t k)
          | _ => Source.EM.halt (.stuck "length type"))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_field C child carrier
  refine ⟨run, carrier, inferN_length magic inference length, rfl, rfl, (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  cases τ <;> cases length
  all_goals simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked]

private theorem inferN_balance {a p n} {da : Typed Γ a (.address p)}
    (magic : memberMagic Γ a "balance" = none)
    (child : Typed.inferN n Γ a = some ⟨.address p, da⟩) :
    Typed.inferN (n + 1) Γ (.member a "balance") = some ⟨.int Source.IntTy.u256, .balance da⟩ := by
  show (memberMagic Γ a "balance").orElse _ = _
  rw [magic, Option.orElse_none, child]
  rfl

/-- Balance uses the real world-account or ledger branch and preserves the child mode. -/
theorem orderNamed_balance_infer_eval (C : Contract) {funs a a' sa p n}
    {da : Typed Γ sa (.address p)}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.field a "balance")) a = .ok a')
    (carrier : Input T R C a' sa) (magic : memberMagic Γ sa "balance" = none)
    (inference : Typed.inferN n Γ sa = some ⟨.address p, da⟩)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.member sa "balance") (.int Source.IntTy.u256) := .balance da
    let base : AnnotatedExpr.Expr Γ.env Γ.tys (.address p) := ⟨da.toR, mode⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.int Source.IntTy.u256) :=
      ⟨.balance base.erase, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.field a "balance" : RawExpr).orderNamed funs = .ok (.field a' "balance") ∧
      Nonempty (Input T R C (.field a' "balance") (.member sa "balance")) ∧
      Typed.inferN (n + 1) Γ (.member sa "balance") = some ⟨.int Source.IntTy.u256, dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0] = some ⟨.address p, base⟩ ∧
      (∀ path, built.mode (0 :: path) = mode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (.int Source.IntTy.u256) (do
          match ← Source.getV (← base.eval G F fuel plan known) with
          | .address x =>
            let s ← Source.EM.st
            let w := match (s.ex.world.accounts x).code with
              | some _ => Source.Monetary.wordView (s.ex.world.accounts x).balance
              | none => G.fixed.ledger G.balance0 s.events x
            return .val (Source.intWrap Source.IntTy.u256 w.val))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_field C child carrier
  refine ⟨run, carrier, inferN_balance magic inference, rfl, rfl, (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked]
  congr 1
  congr 1
  funext av
  congr 1
  funext v
  cases v <;> try rfl
  all_goals rename_i impossible
  all_goals cases impossible

private theorem inferN_member {a l dn f i τ n} {da : Typed Γ a (.struct l dn)}
    (magic : memberMagic Γ a f = none)
    (child : Typed.inferN n Γ a = some ⟨.struct l dn, da⟩)
    (field : Γ.env.fieldAt dn l f = some (i, τ)) :
    Typed.inferN (n + 1) Γ (.member a f) = some ⟨τ, .member da field⟩ := by
  show (memberMagic Γ a f).orElse _ = _
  rw [magic, Option.orElse_none, child]
  dsimp only [bind, Option.bind, STy.lengthTy]
  split
  · rename_i j σ selected
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (selected.symm.trans field))
    rfl
  · rename_i failed
    cases failed.symm.trans field

/-- Struct member inference keeps actual field selection and memory/storage/calldata behavior. -/
theorem orderNamed_member_infer_eval (C : Contract) {funs a a' sa l dn f i τ n}
    {da : Typed Γ sa (.struct l dn)}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.field a f)) a = .ok a')
    (carrier : Input T R C a' sa) (magic : memberMagic Γ sa f = none)
    (inference : Typed.inferN n Γ sa = some ⟨.struct l dn, da⟩)
    (field : Γ.env.fieldAt dn l f = some (i, τ))
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.member sa f) τ := .member da field
    let base : AnnotatedExpr.Expr Γ.env Γ.tys (.struct l dn) := ⟨da.toR, mode⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨.member base.erase i (Source.Env.fieldTy?_of_fieldAt field), AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.field a f : RawExpr).orderNamed funs = .ok (.field a' f) ∧
      Nonempty (Input T R C (.field a' f) (.member sa f)) ∧
      Typed.inferN (n + 1) Γ (.member sa f) = some ⟨τ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0] = some ⟨.struct l dn, base⟩ ∧ (∀ path, built.mode (0 :: path) = mode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          match ← Source.getV (← base.eval G F fuel plan known) with
          | .storRef _ p => return .val (← Source.readLoc {F with checked := ambient} (Source.Loc.stor (τ := τ) (p.go (.field i))))
          | .memRef _ addr => return .val (← Source.readLoc {F with checked := ambient} (Source.Loc.mem (τ := τ) addr i))
          | _ => Source.EM.halt (.stuck "member of calldata"))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_field C child carrier
  refine ⟨run, carrier, inferN_member magic inference field, rfl, rfl, (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked]
  congr 1
  congr 1
  funext av
  congr 1
  funext v
  cases v <;> rfl

/-- Successful magic members precede ordinary child typing. The normalized raw
namespace survives, but its actual resolved parent has no evaluated child slot. -/
theorem orderNamed_magic_infer_eval (C : Contract) {funs a a' g m b τ feature n}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.field a m)) a = .ok a')
    (carrier : Input T R C a' (.ident g))
    (resolved : Γ.resolve g = some (.builtin b))
    (admitted : b.memberStatus m = some (.admitted feature)) (memberType : b.memberTy m = some τ)
    (valueGuard : (b == .msg && m == "value" && !Γ.msgValue) = false)
    (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (.member (.ident g) m) τ := .magic resolved admitted memberType valueGuard
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨dt.toR, mode⟩
    (.field a m : RawExpr).orderNamed funs = .ok (.field a' m) ∧
      Nonempty (Input T R C (.field a' m) (.member (.ident g) m)) ∧
      Typed.inferN (n + 1) Γ (.member (.ident g) m) = some ⟨τ, dt⟩ ∧
      built.erase = .magic b m memberType ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (match (motive := (b : Source.Builtin) → (m : String) → (r : STy) → Source.EM Γ.env Γ.tys (Source.RVal Γ.env.layout r)) b, m, τ with
          | .msg, "sender", .address _ => pure (.val (.address F.sender))
          | .msg, "value", .int t => do return .val (← Source.EM.lift (Source.mkInt t F.value.val))
          | .block, "timestamp", .int t => do return .val (← Source.EM.lift (Source.mkInt t G.timestamp.val))
          | _, _, _ => Source.EM.halt (.stuck "magic member"))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_field C child carrier
  refine ⟨run, carrier, inferN_magic resolved admitted memberType valueGuard, rfl, rfl, ?_⟩
  intro G F fuel plan known
  unfold Source.Builtin.memberTy at memberType
  split at memberType <;> cases memberType <;> cases known <;> rfl

/-- Base and index retain independent nested carriers at the producer's actual child fuel. -/
theorem orderNamed_input_index (C : Contract) {funs a a' k k' s t}
    (base : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a k)) a = .ok a')
    (index : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a k)) k = .ok k')
    (ha : Input T R C a' s) (hk : Input T R C k' t) :
    (.index a k : RawExpr).orderNamed funs = .ok (.index a' k') ∧
      Nonempty (Input T R C (.index a' k') (.index s (.some t))) := by
  refine ⟨?_, ⟨.index ha hk⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.index a k) = .ok (.index a k) from rfl)]
  simp only [descend, base, index, bind, pure, Except.bind, Except.pure]

/-- Normalized array reads retain actual static bounds, all locations and both child modes. -/
theorem orderNamed_indexArray_infer_eval (C : Contract) {funs a i a' i' sa si l τ len σ n}
    {da : Typed Γ sa (.array l τ len)} {di : Typed Γ si σ}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a i)) a = .ok a')
    (hi : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a i)) i = .ok i')
    (ca : Input T R C a' sa) (ci : Input T R C i' si)
    (ia : Typed.inferN n Γ sa = some ⟨.array l τ len, da⟩)
    (ii : Typed.inferN n Γ si = some ⟨σ, di⟩)
    (index : σ.isIndex = true) (bounds : Source.inBounds σ len = true)
    (ma mi : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.index sa (.some si)) τ := .indexArray da di index bounds
    let base : AnnotatedExpr.Expr Γ.env Γ.tys (.array l τ len) := ⟨da.toR, ma⟩
    let key : AnnotatedExpr.Expr Γ.env Γ.tys σ := ⟨di.toR, mi⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨.indexArray base.erase key.erase index,
        AnnotatedExpr.Mode.node ambient (fun j => if j = 0 then ma else mi)⟩
    (.index a i : RawExpr).orderNamed funs = .ok (.index a' i') ∧
      Nonempty (Input T R C (.index a' i') (.index sa (.some si))) ∧
      Typed.inferN (n + 1) Γ (.index sa (.some si)) = some ⟨τ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0] = some ⟨.array l τ len, base⟩ ∧ built.at [1] = some ⟨σ, key⟩ ∧
      (∀ path, built.mode (0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: path) = mi path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let av ← Source.getV (← base.eval G F fuel plan known)
          let k ← Source.indexNat (← key.eval G F fuel plan known)
          let loc ← Source.indexLoc {F with checked := ambient} av k
          return .val (← Source.readLoc {F with checked := ambient} loc))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_index C ha hi ca ci
  refine ⟨run, carrier, inferN_indexArray ia ii index bounds, rfl, rfl, rfl,
    (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked,
    Nat.one_ne_zero, ↓reduceIte]

/-- Mapping normalization preserves the real key conversion and storage/refusal computation. -/
theorem orderNamed_indexMapping_infer_eval (C : Contract) {funs a i a' i' sa si κ τ σ n}
    {da : Typed Γ sa (.mapping κ τ)} {di : Typed Γ si σ}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a i)) a = .ok a')
    (hi : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a i)) i = .ok i')
    (ca : Input T R C a' sa) (ci : Input T R C i' si)
    (ia : Typed.inferN n Γ sa = some ⟨.mapping κ τ, da⟩)
    (ii : Typed.inferN n Γ si = some ⟨σ, di⟩)
    (conversion : σ.implicit Γ.isBase Γ.mapFree κ = true)
    (ma mi : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.index sa (.some si)) τ := .indexMapping da di conversion
    let base : AnnotatedExpr.Expr Γ.env Γ.tys (.mapping κ τ) := ⟨da.toR, ma⟩
    let key := (⟨di.toR, mi⟩ : AnnotatedExpr.Expr Γ.env Γ.tys σ).convert ambient (.inl conversion)
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨.indexMapping base.erase key.erase,
        AnnotatedExpr.Mode.node ambient (fun j => if j = 0 then ma else key.mode)⟩
    (.index a i : RawExpr).orderNamed funs = .ok (.index a' i') ∧
      Nonempty (Input T R C (.index a' i') (.index sa (.some si))) ∧
      Typed.inferN (n + 1) Γ (.index sa (.some si)) = some ⟨τ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0] = some ⟨.mapping κ τ, base⟩ ∧ built.at [1, 0] = some ⟨σ, ⟨di.toR, mi⟩⟩ ∧
      (∀ path, built.mode (0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: 0 :: path) = mi path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          match ← Source.getV (← base.eval G F fuel plan known) with
          | .storRef _ p =>
            let s ← Source.keyStep {F with checked := ambient} fuel (← key.eval G F fuel plan known)
            return .val (← Source.readLoc {F with checked := ambient} (Source.Loc.stor (τ := τ) (p.go s)))
          | _ => Source.EM.halt (.stuck "mapping not in storage"))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_index C ha hi ca ci
  refine ⟨run, carrier, inferN_indexMapping ia ii conversion, rfl, rfl, rfl,
    (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked,
    Nat.one_ne_zero, ↓reduceIte]
  congr 1
  congr 1
  funext av
  congr 1
  funext v
  cases v <;> rfl

/-- Dynamic/fixed byte indexing retains every Source reference branch and original bounds guard. -/
theorem orderNamed_indexBytes_infer_eval (C : Contract) {funs a i a' i' sa si τ σ n}
    {da : Typed Γ sa τ} {di : Typed Γ si σ}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a i)) a = .ok a')
    (hi : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.index a i)) i = .ok i')
    (ca : Input T R C a' sa) (ci : Input T R C i' si)
    (ia : Typed.inferN n Γ sa = some ⟨τ, da⟩) (ii : Typed.inferN n Γ si = some ⟨σ, di⟩)
    (bytes : (match (generalizing := false) τ with | .bytes _ => true | .fixedBytes _ _ => true | _ => false) = true)
    (index : σ.isIndex = true)
    (bounds : Source.inBounds σ (match (generalizing := false) τ with | .fixedBytes k _ => some k | _ => none) = true)
    (ma mi : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.index sa (.some si)) (.fixedBytes 1 (by decide)) := .indexBytes da bytes di index bounds
    let base : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨da.toR, ma⟩
    let key : AnnotatedExpr.Expr Γ.env Γ.tys σ := ⟨di.toR, mi⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.fixedBytes 1 (by decide)) :=
      ⟨.indexBytes base.erase key.erase index,
        AnnotatedExpr.Mode.node ambient (fun j => if j = 0 then ma else mi)⟩
    (.index a i : RawExpr).orderNamed funs = .ok (.index a' i') ∧
      Nonempty (Input T R C (.index a' i') (.index sa (.some si))) ∧
      Typed.inferN (n + 1) Γ (.index sa (.some si)) = some ⟨.fixedBytes 1 (by decide), dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0] = some ⟨τ, base⟩ ∧ built.at [1] = some ⟨σ, key⟩ ∧
      (∀ path, built.mode (0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: path) = mi path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (.fixedBytes 1 (by decide)) (do
          let av ← base.eval G F fuel plan known
          let k ← Source.indexNat (← key.eval G F fuel plan known)
          match av with
          | .val (.fixedBytes bs _) =>
            match bs[k]? with
            | some b => return .val (.fixedBytes [b] rfl)
            | none => Source.EM.lift (Source.panic .index)
          | .val (.memRef _ addr) =>
            return .val (← Source.readLoc {F with checked := ambient} (Source.Loc.memByte addr k))
          | .val (.storRef _ p) =>
            if k < (← Source.readLen {F with checked := ambient} p) then
              return .val (← Source.readAt {F with checked := ambient} (p.go (.index k)) (.fixedBytes 1 (by decide)))
            else Source.EM.lift (Source.panic .index)
          | .val (.cdRef _ off len) =>
            return .val (← Source.EM.lift (Source.cdByte {F with checked := ambient} off len k))
          | _ => Source.EM.halt (.stuck "byte index"))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_index C ha hi ca ci
  refine ⟨run, carrier, inferN_indexBytes ia ii bytes index bounds, rfl, rfl, rfl,
    (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked,
    Nat.one_ne_zero, ↓reduceIte]
  congr 1
  congr 1
  funext av
  congr 1
  funext iv
  congr 1
  funext k
  cases av <;> try rfl
  rename_i v
  cases v <;> try rfl
  all_goals cases τ <;> cases bytes <;> rfl

/-- Conditional reconstruction keeps each nested carrier, without imposing its root's mode. -/
theorem orderNamed_input_ternary (C : Contract) {funs c a b c' a' b' sc sa sb}
    (hc : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) c = .ok c')
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) b = .ok b')
    (cs : Input T R C c' sc) (ca : Input T R C a' sa) (bs : Input T R C b' sb) :
    (.ternary c a b : RawExpr).orderNamed funs = .ok (.ternary c' a' b') ∧
      Nonempty (Input T R C (.ternary c' a' b') (.cond sc sa sb)) := by
  refine ⟨?_, ⟨.ternary cs ca bs⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.ternary c a b) = .ok (.ternary c a b) from rfl)]
  simp only [descend, hc, ha, hb, bind, pure, Except.bind, Except.pure]

/-- Actual normalized conditional inference inserts both mobile and common-type
conversions. The test and both branch mode subtrees remain independent. -/
theorem orderNamed_ternary_infer_eval (C : Contract)
    {funs c a b c' a' b' sc sa sb τa τb τ n}
    {dc : Typed Γ sc .bool} {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (hc : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) c = .ok c')
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.ternary c a b)) b = .ok b')
    (cs : Input T R C c' sc) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (ic : Typed.inferN n Γ sc = some ⟨.bool, dc⟩)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩)
    (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = some τ)
    (mc ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.cond sc sa sb) τ := .cond dc da db common
    let test : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨dc.toR, mc⟩
    let left := ((⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      Source.mobile_conv).convert ambient (Source.common?_left common)
    let right := ((⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      Source.mobile_conv).convert ambient (Source.common?_right common)
    let built := AnnotatedExpr.Expr.conditional ambient test left right
    (.ternary c a b : RawExpr).orderNamed funs = .ok (.ternary c' a' b') ∧
      Nonempty (Input T R C (.ternary c' a' b') (.cond sc sa sb)) ∧
      Typed.inferN (n + 1) Γ (.cond sc sa sb) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = mc path) ∧
      (∀ path, built.mode (1 :: 0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (2 :: 0 :: 0 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          match ← Source.getV (← test.eval G F fuel plan known) with
          | .bool true => left.eval G F fuel plan known
          | _ => right.eval G F fuel plan known)) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_ternary C hc ha hb cs ca cb
  refine ⟨run, carrier, ?_, rfl, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ?_⟩
  · show (Typed.inferN n Γ sc >>= _) = _
    rw [ic]
    show (Typed.inferN n Γ sa >>= _) = _
    rw [ia]
    show (Typed.inferN n Γ sb >>= _) = _
    simp only [ib, Option.bind_eq_bind, Option.bind_some]
    split <;> rename_i h <;> have he := h.symm.trans common <;> cases he <;> rfl
  · intro G F fuel plan known
    simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase,
      AnnotatedExpr.Expr.conditional, AnnotatedExpr.evalE, AnnotatedExpr.Mode.node_root,
      AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked, Nat.reduceEqDiff, ↓reduceIte]
    congr 1
    congr 1
    funext x
    congr 1
    funext v
    cases v <;> try rfl
    rename_i v
    cases v <;> rfl

/-- A refused root cannot run any child normalization or produce a successful output. -/
theorem orderNamed_step_error {funs e msg}
    (step : orderNamedStep funs e = .error msg) :
    e.orderNamed funs = .error msg := by
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ, step]
  rfl


/-- An ordinary binary parent retains independently annotated normalized children. -/
theorem orderNamed_input_binary (C : Contract) {funs op f a b a' b' sa sb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (hop : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb) :
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) := by
  refine ⟨?_, ⟨.binary hop ca cb⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.binop op a b) = .ok (.binop op a b) from rfl)]
  simp only [descend, ha, hb, bind, pure, Except.bind, Except.pure]

private theorem arith_nonlogical {s a b : Syn .expr}
    (kind : s.binOp? = some (.arith, a, b)) :
    (s.binOpName = .and || s.binOpName = .or) = false := by
  cases s <;> try cases kind
  all_goals first | rfl | (cases ‹Source.MulOp› <;> rfl) | (cases ‹Source.AddOp› <;> rfl)

/-- Ordinary arithmetic normalization derives the actual parent from immediate
child equations and real guards; both common-type conversions retain full child modes. -/
theorem orderNamed_arith_infer_eval (C : Contract) {funs op f a b a' b' sa sb τa τb τ n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (decoded : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (kind : (f sa sb).binOp? = some (.arith, sa, sb)) (constant : (f sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (numeric : τ.isNumeric = true)
    (division : ((f sa sb).isDivMod && τb.isZeroConst) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (f sa sb) τ := .arith kind da db common numeric division
    let left := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      (Source.common?_left common)
    let right := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      (Source.common?_right common)
    let built := AnnotatedExpr.Expr.binary (f sa sb).binOpName ambient left right
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) ∧
      Typed.inferN (n + 1) Γ (f sa sb) = some ⟨τ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0, 0] = some ⟨τa, ⟨da.toR, ma⟩⟩ ∧
      built.at [1, 0] = some ⟨τb, ⟨db.toR, mb⟩⟩ ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: 0 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τ (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← right.eval G F fuel plan known
                            let x ← left.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← left.eval G F fuel plan known
                           let y ← right.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.binVal ambient (f sa sb).binOpName
            (← Source.getV x) (← Source.getV y))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb decoded ca cb
  refine ⟨run, carrier, ?_, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    exact ArithmeticInference.inferBin_arith kind common numeric division
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_binary G F fuel _ (arith_nonlogical kind) ambient _ _ plan known

/-- The actual ordered/equality branch chooses its own unchanged Source constructor. -/
def comparisonTyped (equality : Bool) {s a b : Syn .expr} {τa τb τ : STy}
    {da : Typed Γ a τa} {db : Typed Γ b τb}
    (kind : s.binOp? = some (if equality then .eq else .order, a, b))
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ)
    (allowed : (if equality then τ.hasEq else τ.isOrdered) = true) : Typed Γ s .bool := by
  cases equality
  · exact .order kind da db common allowed
  · exact .eq kind da db common allowed

/-- Comparisons retain both real common-type conversions and entire child modes.
The nonconstant branch uses actual immediate inference, rather than a parent certificate. -/
theorem orderNamed_compare_infer_eval (C : Contract) (equality : Bool)
    {funs op f a b a' b' sa sb τa τb τ n} {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (decoded : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (kind : (f sa sb).binOp? = some (if equality then .eq else .order, sa, sb))
    (constant : (f sa sb).const = none) (both : (sa.const.isSome && sb.const.isSome) = false)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ)
    (allowed : (if equality then τ.hasEq else τ.isOrdered) = true)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt := comparisonTyped equality (da := da) (db := db) kind common allowed
    let left := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      (Source.common?_left common)
    let right := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      (Source.common?_right common)
    let built : AnnotatedExpr.Expr Γ.env Γ.tys .bool :=
      ⟨.compare (f sa sb).binOpName left.erase right.erase,
        AnnotatedExpr.Mode.node ambient (fun i => if i = 0 then left.mode else right.mode)⟩
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) ∧
      Typed.inferN (n + 1) Γ (f sa sb) = some ⟨.bool, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0, 0] = some ⟨τa, ⟨da.toR, ma⟩⟩ ∧
      built.at [1, 0] = some ⟨τb, ⟨db.toR, mb⟩⟩ ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: 0 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known .bool (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← right.eval G F fuel plan known
                            let x ← left.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← left.eval G F fuel plan known
                           let y ← right.eval G F fuel plan known
                           pure (x, y)
          return .val (.bool (← Source.EM.lift (Source.cmpVal (f sa sb).binOpName
            (← Source.getV x) (← Source.getV y)))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb decoded ca cb
  refine ⟨run, carrier, ?_, ?_, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    cases equality
    · exact ArithmeticInference.inferBin_order kind both common allowed
    · exact ArithmeticInference.inferBin_eq kind both common allowed
  · cases equality <;> rfl
  · intro G F fuel plan known
    simp only [AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
      AnnotatedExpr.Mode.node_root, AnnotatedExpr.evalPair, AnnotatedExpr.Mode.child_node,
      AnnotatedExpr.evalE_checked]
    cases G.pipeline <;> simp only [bind_assoc, Nat.one_ne_zero, ↓reduceIte, pure_bind]

/-- Constant comparisons have an actual Source derivation without typed runtime children. -/
def comparisonConstTyped (equality : Bool) {s a b : Syn .expr} {qa qb : Source.Q}
    (kind : s.binOp? = some (if equality then .eq else .order, a, b))
    (left : a.const = some qa) (right : b.const = some qb) : Typed Γ s .bool := by
  cases equality
  · exact .compareConst kind (Or.inl rfl) left right
  · exact .compareConst kind (Or.inr rfl) left right

/-- The actual constant-comparison branch precedes child inference, retains raw
carriers, has no resolved child slot, and keeps Source's complete failure computation. -/
theorem orderNamed_compare_const_infer_eval (C : Contract) (equality : Bool)
    {funs op f a b a' b' sa sb qa qb n}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (decoded : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (kind : (f sa sb).binOp? = some (if equality then .eq else .order, sa, sb))
    (constant : (f sa sb).const = none) (left : sa.const = some qa) (right : sb.const = some qb)
    (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (f sa sb) .bool := comparisonConstTyped equality kind left right
    let built : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨dt.toR, mode⟩
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) ∧
      Typed.inferN (n + 1) Γ (f sa sb) = some ⟨.bool, dt⟩ ∧
      built.erase = .compareConst (f sa sb).binOpName qa qb ∧ built.at [0] = none ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known .bool (do
          return .val (.bool (← Source.EM.lift (Source.cmpConst (f sa sb).binOpName qa qb))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb decoded ca cb
  refine ⟨run, carrier, ?_, ?_, ?_, ?_⟩
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none]
    cases equality
    · exact ArithmeticInference.inferBin_order_const kind left right
    · exact ArithmeticInference.inferBin_eq_const kind left right
  · cases equality <;> rfl
  · cases equality <;> rfl
  · intro G F fuel plan known
    cases known <;> cases equality <;> rfl

private theorem bit_nonlogical {s a b : Syn .expr}
    (kind : s.binOp? = some (.bit, a, b)) :
    (s.binOpName = .and || s.binOpName = .or) = false := by
  cases s <;> try cases kind
  all_goals rfl

/-- Bitwise normalization retains actual common-type conversions and the bits
check, including fixed bytes; independent operand modes and full EM effects survive. -/
theorem orderNamed_bit_infer_eval (C : Contract) {funs op f a b a' b' sa sb τa τb τ n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (decoded : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (kind : (f sa sb).binOp? = some (.bit, sa, sb)) (constant : (f sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (bits : τ.isBits = true)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (f sa sb) τ := .bit kind da db common bits
    let left := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      (Source.common?_left common)
    let right := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      (Source.common?_right common)
    let built := AnnotatedExpr.Expr.binary (f sa sb).binOpName ambient left right
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) ∧
      Typed.inferN (n + 1) Γ (f sa sb) = some ⟨τ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0, 0] = some ⟨τa, ⟨da.toR, ma⟩⟩ ∧
      built.at [1, 0] = some ⟨τb, ⟨db.toR, mb⟩⟩ ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: 0 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τ (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← right.eval G F fuel plan known
                            let x ← left.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← left.eval G F fuel plan known
                           let y ← right.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.binVal ambient (f sa sb).binOpName
            (← Source.getV x) (← Source.getV y))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb decoded ca cb
  refine ⟨run, carrier, ?_, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    exact ArithmeticInference.inferBin_bit kind common bits
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_binary G F fuel _ (bit_nonlogical kind) ambient _ _ plan known

/-- Whole binary constant inference is independent of child inference and runtime slots.
The actual Source constant and literal guards are retained, not an original-fold correspondence premise. -/
theorem orderNamed_binary_const_infer_eval (C : Contract) {funs op f a b a' b' sa sb q n}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (decoded : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (constant : (f sa sb).const = some q) (address : (f sa sb).isAddressLit = false)
    (hex : (f sa sb).hexLen? = none) (mode : AnnotatedExpr.Mode) :
    let dt : Typed Γ (f sa sb) (.rational q) := .const constant address hex
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.rational q) := ⟨dt.toR, mode⟩
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) ∧
      Typed.inferN (n + 1) Γ (f sa sb) = some ⟨.rational q, dt⟩ ∧ built.erase = .const q ∧
      (∀ i, built.at [i] = none) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = pure (.const q)) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb decoded ca cb
  refine ⟨run, carrier, ArithmeticInference.inferN_const constant address hex, rfl,
    (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  cases known <;> rfl

/-- Ordinary shifts preserve the actual base conversion and unconverted amount,
including independent whole modes and the original bits/amount/constant guards. -/
theorem orderNamed_shift_infer_eval (C : Contract) {funs op f a b a' b' sa sb τa τb n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop op a b)) b = .ok b')
    (decoded : Decode.binop op = some f) (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (kind : (f sa sb).binOp? = some (.shift, sa, sb)) (constant : (f sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (bits : τa.shiftTy.isBits = true) (amount : τb.isAmount = true)
    (both : (sa.const.isSome && sb.const.isSome) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (f sa sb) τa.shiftTy := .shift kind da db bits amount both
    let base := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.shiftTy_conv
    let count : AnnotatedExpr.Expr Γ.env Γ.tys τb := ⟨db.toR, mb⟩
    let built := AnnotatedExpr.Expr.shiftLike (f sa sb).binOpName ambient base count amount
    (.binop op a b : RawExpr).orderNamed funs = .ok (.binop op a' b') ∧
      Nonempty (Input T R C (.binop op a' b') (f sa sb)) ∧
      Typed.inferN (n + 1) Γ (f sa sb) = some ⟨τa.shiftTy, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0, 0] = some ⟨τa, ⟨da.toR, ma⟩⟩ ∧ built.at [1] = some ⟨τb, count⟩ ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τa.shiftTy (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← count.eval G F fuel plan known
                            let x ← base.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← base.eval G F fuel plan known
                           let y ← count.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.shiftVal ambient (f sa sb).binOpName
            (← Source.EM.lift y.amount) (← Source.getV x))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb decoded ca cb
  refine ⟨run, carrier, ?_, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    exact ArithmeticInference.inferBin_shift kind bits amount both
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_shiftLike G F fuel _ ambient _ _ amount plan known

/-- Ordinary power has the actual integer-base guard and parent mode; the amount
keeps its original type and complete subtree rather than an invented conversion. -/
theorem orderNamed_pow_infer_eval (C : Contract) {funs a b a' b' sa sb τa τb n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop .pow a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.binop .pow a b)) b = .ok b')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb) (constant : (Syn.exp sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (integer : τa.shiftTy.isInt = true) (amount : τb.isAmount = true)
    (both : (sa.const.isSome && sb.const.isSome) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.exp sa sb) τa.shiftTy := .exp rfl da db integer amount both
    let base := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.shiftTy_conv
    let exponent : AnnotatedExpr.Expr Γ.env Γ.tys τb := ⟨db.toR, mb⟩
    let built := AnnotatedExpr.Expr.shiftLike .exp ambient base exponent amount
    (.binop .pow a b : RawExpr).orderNamed funs = .ok (.binop .pow a' b') ∧
      Nonempty (Input T R C (.binop .pow a' b') (.exp sa sb)) ∧
      Typed.inferN (n + 1) Γ (.exp sa sb) = some ⟨τa.shiftTy, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0, 0] = some ⟨τa, ⟨da.toR, ma⟩⟩ ∧ built.at [1] = some ⟨τb, exponent⟩ ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τa.shiftTy (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← exponent.eval G F fuel plan known
                            let x ← base.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← base.eval G F fuel plan known
                           let y ← exponent.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.shiftVal ambient .exp
            (← Source.EM.lift y.amount) (← Source.getV x))))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb rfl ca cb
  refine ⟨run, carrier, ?_, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [ArithmeticInference.inferN_bin rfl, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    exact ArithmeticInference.inferBin_exp rfl integer amount both
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_shiftLike G F fuel .exp ambient _ _ amount plan known

/-- Logical normalization retains both child annotations while actual inference
checks both children. Runtime evaluation uses only the selected short-circuit path. -/
theorem orderNamed_logical_infer_eval (C : Contract) (disjunction : Bool)
    {funs a b a' b' sa sb n} {da : Typed Γ sa .bool} {db : Typed Γ sb .bool}
    (ha : RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.binop (if disjunction then .or else .and) a b)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.binop (if disjunction then .or else .and) a b)) b = .ok b')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb)
    (ia : Typed.inferN n Γ sa = some ⟨.bool, da⟩)
    (ib : Typed.inferN n Γ sb = some ⟨.bool, db⟩)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let source := if disjunction then Syn.or sa sb else Syn.and sa sb
    let dt : Typed Γ source .bool := .logic (by cases disjunction <;> rfl) da db
    let left : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨da.toR, ma⟩
    let right : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨db.toR, mb⟩
    let built := AnnotatedExpr.Expr.binary source.binOpName ambient left right
    (.binop (if disjunction then .or else .and) a b : RawExpr).orderNamed funs =
        .ok (.binop (if disjunction then .or else .and) a' b') ∧
      Nonempty (Input T R C (.binop (if disjunction then .or else .and) a' b') source) ∧
      Typed.inferN (n + 1) Γ source = some ⟨.bool, dt⟩ ∧ built.erase = dt.toR ∧
      (∀ path, built.mode (0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known .bool (do
          let x ← Source.getV (← left.eval G F fuel plan known)
          match x.key with
          | some k =>
            if (source.binOpName = .and && k = 0) || (source.binOpName = .or && k = 1)
              then pure (.val x)
              else do return .val (← Source.getV (← right.eval G F fuel plan known))
          | none => Source.EM.halt (.stuck "logical operand"))) := by
  dsimp only
  have kind : (if disjunction then Syn.or sa sb else Syn.and sa sb).binOp? =
      some (.logic, sa, sb) := by cases disjunction <;> rfl
  have constant : (if disjunction then Syn.or sa sb else Syn.and sa sb).const = none := by
    cases disjunction <;> rfl
  have spelling : Decode.binop (if disjunction then .or else .and) =
      some (if disjunction then Syn.or else Syn.and) := by cases disjunction <;> rfl
  obtain ⟨run, carrier⟩ := orderNamed_input_binary C ha hb spelling ca cb
  refine ⟨run, ?_, ?_, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · cases disjunction <;> exact carrier
  · rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, ia, ib]
    rfl
  · intro G F fuel plan known
    apply AnnotatedExpr.Expr.eval_logical
    cases disjunction <;> rfl

/-- All unary constructors preserve the original carrier of their normalized child. -/
theorem orderNamed_input_unary (C : Contract) {funs op a a' sa}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.unop op a)) a = .ok a')
    (ca : Input T R C a' sa) :
    (.unop op a : RawExpr).orderNamed funs = .ok (.unop op a') ∧
      ∃ t, Nonempty (Input T R C (.unop op a') t) := by
  constructor
  · rw [orderNamed_children (show orderNamedStep funs (.unop op a) = .ok (.unop op a) from rfl)]
    simp only [descend, ha, bind, pure, Except.bind, Except.pure]
  · cases op <;> first | exact ⟨_, ⟨.neg ca⟩⟩ | exact ⟨_, ⟨.not ca⟩⟩ |
      exact ⟨_, ⟨.bnot ca⟩⟩ | exact ⟨_, ⟨.cast true ca⟩⟩ | exact ⟨_, ⟨.cast false ca⟩⟩

/-- Actual unary kernel with only its parent mode changed; the entire child mode survives. -/
def annotatedUnary {E Δ τ} (op : Source.PrefixOp) (ambient : Bool)
    (child : AnnotatedExpr.Expr E Δ τ) : AnnotatedExpr.Expr E Δ τ :=
  ⟨.unary op child.erase, AnnotatedExpr.Mode.node ambient (fun _ => child.mode)⟩

/-- Unary evaluation keeps the original helper horizon, child annotation and complete EM result. -/
theorem annotatedUnary_eval {E Δ τ} (op : Source.PrefixOp) (ambient : Bool)
    (child : AnnotatedExpr.Expr E Δ τ) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (annotatedUnary op ambient child).eval G F (fuel + 1) plan known =
      Source.withLibraryCalldata known τ (do
        let x ← Source.getV (← child.eval G F fuel plan known)
        pure (.val (← Source.EM.lift (Source.unaryVal ambient op x)))) := by
  simp only [annotatedUnary, AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase,
    AnnotatedExpr.evalE, AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node,
    AnnotatedExpr.evalE_checked]

/-- Boolean negation uses actual child inference without a nonconstant restriction. -/
theorem orderNamed_not_infer_eval (C : Contract) {funs a a' sa n} {da : Typed Γ sa .bool}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.unop .not a)) a = .ok a')
    (carrier : Input T R C a' sa) (inference : Typed.inferN n Γ sa = some ⟨.bool, da⟩)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.unaryPrefix .not sa) .bool := .not da
    let ca : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨da.toR, mode⟩
    let built := annotatedUnary .not ambient ca
    (.unop .not a : RawExpr).orderNamed funs = .ok (.unop .not a') ∧
      Nonempty (Input T R C (.unop .not a') (.unaryPrefix .not sa)) ∧
      Typed.inferN (n + 1) Γ (.unaryPrefix .not sa) = some ⟨.bool, dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0] = some ⟨.bool, ca⟩ ∧
      built.mode.child 0 = mode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known .bool (do
          let x ← Source.getV (← ca.eval G F fuel plan known)
          pure (.val (← Source.EM.lift (Source.unaryVal ambient .not x))))) := by
  dsimp only
  refine ⟨(orderNamed_input_unary C child carrier).1, ⟨.not carrier⟩,
    ArgumentInference.inferN_not inference, rfl, rfl, rfl, ?_⟩
  exact fun G F fuel plan known => annotatedUnary_eval _ _ _ G F fuel plan known

/-- Signed negation's procedural branch retains the actual signedness and nonconstant guards. -/
theorem orderNamed_neg_int_infer_eval (C : Contract) {funs a a' sa t n} {da : Typed Γ sa (.int t)}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.unop .neg a)) a = .ok a')
    (carrier : Input T R C a' sa) (inference : Typed.inferN n Γ sa = some ⟨.int t, da⟩)
    (nonconstant : sa.const = none) (signed : t.signed = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.unaryPrefix .neg sa) (.int t) := .neg da signed
    let ca : AnnotatedExpr.Expr Γ.env Γ.tys (.int t) := ⟨da.toR, mode⟩
    let built := annotatedUnary .neg ambient ca
    (.unop .neg a : RawExpr).orderNamed funs = .ok (.unop .neg a') ∧
      Nonempty (Input T R C (.unop .neg a') (.unaryPrefix .neg sa)) ∧
      Typed.inferN (n + 1) Γ (.unaryPrefix .neg sa) = some ⟨.int t, dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0] = some ⟨.int t, ca⟩ ∧ built.mode.child 0 = mode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (.int t) (do
          let x ← Source.getV (← ca.eval G F fuel plan known)
          pure (.val (← Source.EM.lift (Source.unaryVal ambient .neg x))))) := by
  dsimp only
  refine ⟨(orderNamed_input_unary C child carrier).1, ⟨.neg carrier⟩, ?_, rfl, rfl, rfl, ?_⟩
  · rw [Typed.inferN, ArithmeticInference.tryConst_none (ArithmeticInference.const_neg nonconstant)]
    dsimp only [Option.orElse]
    rw [inference]; simp [signed]
  · exact fun G F fuel plan known => annotatedUnary_eval _ _ _ G F fuel plan known

/-- Fixed negation's actual procedural branch has no invented integer conversion. -/
theorem orderNamed_neg_fixed_infer_eval (C : Contract) {funs a a' sa t n} {da : Typed Γ sa (.fixed t)}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.unop .neg a)) a = .ok a')
    (carrier : Input T R C a' sa) (inference : Typed.inferN n Γ sa = some ⟨.fixed t, da⟩)
    (nonconstant : sa.const = none) (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.unaryPrefix .neg sa) (.fixed t) := .negFixed da
    let ca : AnnotatedExpr.Expr Γ.env Γ.tys (.fixed t) := ⟨da.toR, mode⟩
    let built := annotatedUnary .neg ambient ca
    (.unop .neg a : RawExpr).orderNamed funs = .ok (.unop .neg a') ∧
      Nonempty (Input T R C (.unop .neg a') (.unaryPrefix .neg sa)) ∧
      Typed.inferN (n + 1) Γ (.unaryPrefix .neg sa) = some ⟨.fixed t, dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0] = some ⟨.fixed t, ca⟩ ∧ built.mode.child 0 = mode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (.fixed t) (do
          let x ← Source.getV (← ca.eval G F fuel plan known)
          pure (.val (← Source.EM.lift (Source.unaryVal ambient .neg x))))) := by
  dsimp only
  refine ⟨(orderNamed_input_unary C child carrier).1, ⟨.neg carrier⟩, ?_, rfl, rfl, rfl, ?_⟩
  · rw [Typed.inferN, ArithmeticInference.tryConst_none (ArithmeticInference.const_neg nonconstant)]
    dsimp only [Option.orElse]
    rw [inference]; rfl
  · exact fun G F fuel plan known => annotatedUnary_eval _ _ _ G F fuel plan known

/-- Bitwise negation retains the actual bits guard and its independent child mode. -/
theorem orderNamed_bnot_infer_eval (C : Contract) {funs a a' sa τ n} {da : Typed Γ sa τ}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.unop .bnot a)) a = .ok a')
    (carrier : Input T R C a' sa) (inference : Typed.inferN n Γ sa = some ⟨τ, da⟩)
    (nonconstant : sa.const = none) (bits : τ.isBits = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.unaryPrefix .bitNot sa) τ := .bitNot da bits
    let ca : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨da.toR, mode⟩
    let built := annotatedUnary .bitNot ambient ca
    (.unop .bnot a : RawExpr).orderNamed funs = .ok (.unop .bnot a') ∧
      Nonempty (Input T R C (.unop .bnot a') (.unaryPrefix .bitNot sa)) ∧
      Typed.inferN (n + 1) Γ (.unaryPrefix .bitNot sa) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0] = some ⟨τ, ca⟩ ∧ built.mode.child 0 = mode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let x ← Source.getV (← ca.eval G F fuel plan known)
          pure (.val (← Source.EM.lift (Source.unaryVal ambient .bitNot x))))) := by
  dsimp only
  refine ⟨(orderNamed_input_unary C child carrier).1, ⟨.bnot carrier⟩,
    ArithmeticInference.inferN_bitNot nonconstant da bits inference, rfl, rfl, rfl, ?_⟩
  exact fun G F fuel plan known => annotatedUnary_eval _ _ _ G F fuel plan known

/-- Actual constant collapse of arithmetic/bitwise negation is a separate branch:
no child inference or runtime child occurrence is fabricated. -/
theorem orderNamed_unary_const_infer_eval (C : Contract) (bitwise : Bool)
    {funs a a' sa q n}
    (child : RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.unop (if bitwise then .bnot else .neg) a)) a = .ok a')
    (carrier : Input T R C a' sa)
    (constant : (Syn.unaryPrefix (if bitwise then .bitNot else .neg) sa).const = some q)
    (mode : AnnotatedExpr.Mode) :
    let source := Syn.unaryPrefix (if bitwise then .bitNot else .neg) sa
    let dt : Typed Γ source (.rational q) := .const constant rfl rfl
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.rational q) := ⟨dt.toR, mode⟩
    (.unop (if bitwise then .bnot else .neg) a : RawExpr).orderNamed funs =
      .ok (.unop (if bitwise then .bnot else .neg) a') ∧
      Nonempty (Input T R C (.unop (if bitwise then .bnot else .neg) a') source) ∧
      Typed.inferN (n + 1) Γ source = some ⟨.rational q, dt⟩ ∧
      built.erase = .const q ∧ (∀ i, built.at [i] = none) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = pure (.const q)) := by
  dsimp only
  refine ⟨(orderNamed_input_unary C child carrier).1, ?_,
    ArithmeticInference.inferN_const constant rfl rfl, rfl, (fun _ => rfl), ?_⟩
  · cases bitwise
    · exact ⟨.neg carrier⟩
    · exact ⟨.bnot carrier⟩
  · intro G F fuel plan known
    cases known <;> rfl

/-- The two cast-shaped raw unary forms use their actual elementary-call spelling. -/
def castSpelling (signed : Bool) (a : Syn .expr) : Syn .expr :=
  .call (.elemType (if signed then intElem else uintElem) (by cases signed <;> decide))
    (.positional (.cons a .nil))

/-- Actual normalized casts retain the explicit-conversion guard and real resolved
conversion, with the original child mode and full conversion EM computation. -/
theorem orderNamed_cast_infer_eval (C : Contract) (signed : Bool) {funs a a' sa σ n}
    {da : Typed Γ sa σ}
    (child : RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.unop (if signed then .toInt else .toUint) a)) a = .ok a')
    (carrier : Input T R C a' sa) (inference : Typed.inferN n Γ sa = some ⟨σ, da⟩)
    (explicit : σ.explicit Γ.isBase Γ.mapFree
      ((if signed then intElem else uintElem).ty σ.convLoc) = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let target := (if signed then intElem else uintElem).ty σ.convLoc
    let dt : Typed Γ (castSpelling signed sa) target := .convElem da rfl explicit
    let ca : AnnotatedExpr.Expr Γ.env Γ.tys σ := ⟨da.toR, mode⟩
    let built : AnnotatedExpr.Expr Γ.env Γ.tys target :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.unop (if signed then .toInt else .toUint) a : RawExpr).orderNamed funs =
      .ok (.unop (if signed then .toInt else .toUint) a') ∧
      Nonempty (Input T R C (.unop (if signed then .toInt else .toUint) a') (castSpelling signed sa)) ∧
      Typed.inferN (n + 1) Γ (castSpelling signed sa) = some ⟨target, dt⟩ ∧
      built.erase = .convExplicit da.toR explicit ∧ built.at [0] = some ⟨σ, ca⟩ ∧
      built.mode.child 0 = mode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known target (do
          Source.convExplicitRV {F with checked := ambient} fuel target
            (← ca.eval G F fuel plan known))) := by
  dsimp only
  refine ⟨(orderNamed_input_unary C child carrier).1, ⟨.cast signed carrier⟩, ?_, rfl, rfl, rfl, ?_⟩
  · cases signed <;>
      (simp only [Bool.false_eq_true, ↓reduceIte] at explicit
       show (Typed.inferN n Γ sa >>= _) = _
       rw [inference]
       simp [explicit, Source.STy.convLoc]
       exact ⟨explicit, rfl⟩)
  · intro G F fuel plan known
    simp only [Typed.toR, AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
      AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, AnnotatedExpr.evalE_checked]

/-- Prefix and suffix effects retain the nested lvalue carrier, without claiming it is writable. -/
theorem orderNamed_input_incDec (C : Contract) {funs op a a' sa}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.incDec op a)) a = .ok a')
    (ca : Input T R C a' sa) :
    (.incDec op a : RawExpr).orderNamed funs = .ok (.incDec op a') ∧
      ∃ t, Nonempty (Input T R C (.incDec op a') t) := by
  constructor
  · rw [orderNamed_children (show orderNamedStep funs (.incDec op a) = .ok (.incDec op a) from rfl)]
    simp only [descend, ha, bind, pure, Except.bind, Except.pure]
  · cases op <;> first | exact ⟨_, ⟨.preInc ca⟩⟩ | exact ⟨_, ⟨.preDec ca⟩⟩ |
      exact ⟨_, ⟨.postInc ca⟩⟩ | exact ⟨_, ⟨.postDec ca⟩⟩

/-- Canonical Source spelling of the four existing update tags. -/
def updateSpelling (op : IncDec) (a : Syn .expr) : Syn .expr :=
  match op with
  | .preInc => .unaryPrefix .inc a
  | .preDec => .unaryPrefix .dec a
  | .postInc => .unarySuffix .inc a
  | .postDec => .unarySuffix .dec a

private theorem inferN_update {a τ n} {lhs : Source.LVal Γ a τ} (op : IncDec)
    (inference : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩) (numeric : τ.isNumeric = true) :
    ∃ dt : Typed Γ (updateSpelling op a) τ,
      Typed.inferN (n + 1) Γ (updateSpelling op a) = some ⟨τ, dt⟩ ∧
      dt.toR = .incDec op.isIncrement op.isPre lhs.toR := by
  cases op
  · exact ⟨_, inferN_preInc inference numeric, rfl⟩
  · exact ⟨_, inferN_preDec inference numeric, rfl⟩
  · exact ⟨_, inferN_suffix .inc inference numeric, rfl⟩
  · exact ⟨_, inferN_suffix .dec inference numeric, rfl⟩

/-- Actual normalized updates infer from the immediate numeric lvalue child.
The lvalue remains a helper with its complete mode, evaluated in the parent frame;
both forms write the new value and only the prefix/postfix result differs. -/
theorem orderNamed_update_infer_eval (C : Contract) (op : IncDec) {funs a a' sa τ n}
    {lhs : Source.LVal Γ sa τ}
    (child : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.incDec op a)) a = .ok a')
    (carrier : Input T R C a' sa)
    (inference : Source.LVal.inferN n Γ sa = some ⟨τ, lhs⟩) (numeric : τ.isNumeric = true)
    (locationMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let loc : AnnotatedExpr.LValue Γ.env Γ.tys τ := ⟨lhs.toR, locationMode⟩
    let built := AnnotatedExpr.Expr.incDec op.isIncrement op.isPre ambient loc
    (.incDec op a : RawExpr).orderNamed funs = .ok (.incDec op a') ∧
      Nonempty (Input T R C (.incDec op a') (updateSpelling op sa)) ∧
      ∃ dt : Typed Γ (updateSpelling op sa) τ,
        Typed.inferN (n + 1) Γ (updateSpelling op sa) = some ⟨τ, dt⟩ ∧
        built.erase = dt.toR ∧
        (AnnotatedExpr.Term.expr built.erase).at [0] = some (.lval lhs.toR) ∧
        built.mode.child 0 = locationMode ∧
        (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
          (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
          built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
            let target ← loc.eval G {F with checked := ambient} fuel plan known
            let old ← Source.readLoc {F with checked := ambient} target
            let new ← Source.EM.lift (Source.incDecVal ambient op.isIncrement old)
            Source.writeLoc {F with checked := ambient} fuel target new
            pure (.val (if op.isPre then new else old)))) := by
  dsimp only
  obtain ⟨dt, inferred, resolved⟩ := inferN_update op inference numeric
  refine ⟨(orderNamed_input_incDec C child carrier).1, ?_, dt, inferred,
    resolved.symm, rfl, rfl, ?_⟩
  · cases op <;> first | exact ⟨.preInc carrier⟩ | exact ⟨.preDec carrier⟩ |
      exact ⟨.postInc carrier⟩ | exact ⟨.postDec carrier⟩
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_incDec G F fuel op.isIncrement op.isPre ambient _ plan known

/-- Assignment reconstructs each original carrier after its own actual child run. -/
theorem orderNamed_input_assign (C : Contract) {funs l r l' r' sl sr}
    (hl : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) l = .ok l')
    (hr : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) r = .ok r')
    (cl : Input T R C l' sl) (cr : Input T R C r' sr) :
    (.assign l r : RawExpr).orderNamed funs = .ok (.assign l' r') ∧
      Nonempty (Input T R C (.assign l' r') (.assign .assign sl sr)) := by
  refine ⟨?_, ⟨.assign cl cr⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.assign l r) = .ok (.assign l r) from rfl)]
  simp only [descend, hl, hr, bind, pure, Except.bind, Except.pure]

/-- Actual normalized assignment derives its Source procedure from separate
location/value inference. The real RHS conversion preserves the whole child mode;
location resolution and writes retain the caller frame at the immediate helper horizon. -/
theorem orderNamed_assign_infer_eval (C : Contract) {funs l r l' r' sl sr τ σ n}
    {lhs : Source.LVal Γ sl τ} {rhs : Typed Γ sr σ}
    (left : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) l = .ok l')
    (right : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) r = .ok r')
    (location : Input T R C l' sl) (value : Input T R C r' sr)
    (locationInference : Source.LVal.inferN n Γ sl = some ⟨τ, lhs⟩)
    (valueInference : Typed.inferN n Γ sr = some ⟨σ, rhs⟩)
    (implicit : σ.implicit Γ.isBase Γ.mapFree τ = true)
    (allowed : Γ.assignRefused τ sl = false)
    (locationMode valueMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.assign .assign sl sr) τ := .assign lhs rhs implicit allowed
    let converted := (AnnotatedExpr.Expr.mk rhs.toR valueMode).convert ambient (.inl implicit)
    let loc : AnnotatedExpr.LValue Γ.env Γ.tys τ := ⟨lhs.toR, locationMode⟩
    let built := AnnotatedExpr.Expr.assign ambient loc converted
    (.assign l r : RawExpr).orderNamed funs = .ok (.assign l' r') ∧
      Nonempty (Input T R C (.assign l' r') (.assign .assign sl sr)) ∧
      Typed.inferN (n + 1) Γ (.assign .assign sl sr) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧
      (AnnotatedExpr.Term.expr built.erase).at [0] = some (.lval lhs.toR) ∧
      built.mode.child 0 = locationMode ∧
      built.at [1, 0] = some ⟨σ, ⟨rhs.toR, valueMode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let v ← converted.eval G F fuel plan known
          let target ← loc.eval G {F with checked := ambient} fuel plan known
          let x ← Source.getV v
          Source.writeLoc {F with checked := ambient} fuel target x
          pure (.val x))) := by
  dsimp only
  have run := orderNamed_input_assign C left right location value
  refine ⟨run.1, run.2, inferN_assign locationInference valueInference implicit allowed,
    rfl, rfl, rfl, rfl, ?_⟩
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_assign G F fuel ambient _ _ plan known

/-- Actual normalized copy assignment keeps the original RHS type and full mode.
The failed implicit conversion and nonlocal-target guards select the real copy branch. -/
theorem orderNamed_assignCopy_infer_eval (C : Contract) {funs l r l' r' sl sr τ σ n}
    {lhs : Source.LVal Γ sl τ} {rhs : Typed Γ sr σ}
    (left : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) l = .ok l')
    (right : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.assign l r)) r = .ok r')
    (location : Input T R C l' sl) (value : Input T R C r' sr)
    (locationInference : Source.LVal.inferN n Γ sl = some ⟨τ, lhs⟩)
    (valueInference : Typed.inferN n Γ sr = some ⟨σ, rhs⟩)
    (implicit : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (copies : σ.copiesTo τ = true) (notLocal : Γ.namesLocal sl = false)
    (locationMode valueMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.assign .assign sl sr) τ := .assignCopy lhs rhs copies notLocal
    let loc : AnnotatedExpr.LValue Γ.env Γ.tys τ := ⟨lhs.toR, locationMode⟩
    let source := AnnotatedExpr.Expr.mk rhs.toR valueMode
    let built := AnnotatedExpr.Expr.assignCopy ambient loc source copies
    (.assign l r : RawExpr).orderNamed funs = .ok (.assign l' r') ∧
      Nonempty (Input T R C (.assign l' r') (.assign .assign sl sr)) ∧
      Typed.inferN (n + 1) Γ (.assign .assign sl sr) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode.child 0 = locationMode ∧
      built.at [1] = some ⟨σ, source⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let v ← source.eval G F fuel plan known
          match ← loc.eval G {F with checked := ambient} fuel plan known with
          | .stor target =>
            Source.copyInto {F with checked := ambient} fuel τ target v
            pure (.val (← Source.storRef τ target))
          | _ => Source.EM.halt (.stuck "copy target"))) := by
  dsimp only
  have run := orderNamed_input_assign C left right location value
  refine ⟨run.1, run.2,
    inferN_assignCopy locationInference valueInference implicit copies notLocal, rfl, rfl, rfl, ?_⟩
  · intro G F fuel plan known
    rw [AnnotatedExpr.Expr.eval_assignCopy]
    congr 1
    congr 1
    funext v
    congr 1
    funext target
    cases target <;> rfl

/-- Compound assignment preserves both carriers and the actual decoded operator. -/
theorem orderNamed_input_opAssign (C : Contract) {funs op o l r l' r' sl sr}
    (hl : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.opAssign op l r)) l = .ok l')
    (hr : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.opAssign op l r)) r = .ok r')
    (hop : Decode.assignOp op = some o) (cl : Input T R C l' sl) (cr : Input T R C r' sr) :
    (.opAssign op l r : RawExpr).orderNamed funs = .ok (.opAssign op l' r') ∧
      Nonempty (Input T R C (.opAssign op l' r') (.assign o sl sr)) := by
  refine ⟨?_, ⟨.opAssign hop cl cr⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.opAssign op l r) = .ok (.opAssign op l r) from rfl)]
  simp only [descend, hl, hr, bind, pure, Except.bind, Except.pure]


private theorem assignOp_not_assign {op o} (decoded : Decode.assignOp op = some o) :
    o ≠ .assign := by
  intro h
  subst o
  cases op <;> simp [Decode.assignOp] at decoded

/-- The actual decoded compound operator derives its non-assignment guard.
RHS conversion stays in the read/modify/write kernel, retaining its original subtree. -/
theorem orderNamed_compound_infer_eval (C : Contract) {funs op o l r l' r' sl sr τ σ n}
    {lhs : Source.LVal Γ sl τ} {rhs : Typed Γ sr σ}
    (left : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.opAssign op l r)) l = .ok l')
    (right : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.opAssign op l r)) r = .ok r')
    (decoded : Decode.assignOp op = some o)
    (location : Input T R C l' sl) (value : Input T R C r' sr)
    (locationInference : Source.LVal.inferN n Γ sl = some ⟨τ, lhs⟩)
    (valueInference : Typed.inferN n Γ sr = some ⟨σ, rhs⟩)
    (fits : o.fits Γ.isBase Γ.mapFree σ τ = true)
    (locationMode valueMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.assign o sl sr) τ := .compound lhs rhs fits
    let loc : AnnotatedExpr.LValue Γ.env Γ.tys τ := ⟨lhs.toR, locationMode⟩
    let source := AnnotatedExpr.Expr.mk rhs.toR valueMode
    let built := AnnotatedExpr.Expr.compound o ambient loc source fits
    (.opAssign op l r : RawExpr).orderNamed funs = .ok (.opAssign op l' r') ∧
      Nonempty (Input T R C (.opAssign op l' r') (.assign o sl sr)) ∧
      Typed.inferN (n + 1) Γ (.assign o sl sr) = some ⟨τ, dt⟩ ∧
      built.erase = dt.toR ∧ built.mode.child 0 = locationMode ∧
      built.at [1] = some ⟨σ, source⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let v ← source.eval G F fuel plan known
          let target ← loc.eval G {F with checked := ambient} fuel plan known
          let old ← Source.readLoc {F with checked := ambient} target
          let new ← match o.kind? with
            | some .shift => Source.EM.lift (Source.shiftVal ambient
                (if o = .shl then .shl else if o = .sar then .sar else .shr) (← Source.EM.lift v.amount) old)
            | _ => do
              let y ← Source.getV (← Source.convRV {F with checked := ambient} fuel τ v)
              Source.EM.lift (Source.binVal ambient o.binOp old y)
          Source.writeLoc {F with checked := ambient} fuel target new
          pure (.val new))) := by
  dsimp only
  have run := orderNamed_input_opAssign C left right decoded location value
  refine ⟨run.1, run.2, inferN_compound o (assignOp_not_assign decoded)
    locationInference valueInference fits, rfl, rfl, rfl, ?_⟩
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_compound G F fuel o ambient _ _ fits plan known

/-- Modular parents retain three independent carriers, including wrapping operands. -/
theorem orderNamed_input_modular (C : Contract) {funs op a b k a' b' k' sa sb sk}
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.modular op a b k)) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.modular op a b k)) b = .ok b')
    (hk : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.modular op a b k)) k = .ok k')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb) (ck : Input T R C k' sk) :
    (.modular op a b k : RawExpr).orderNamed funs = .ok (.modular op a' b' k') ∧
      Nonempty (Input T R C (.modular op a' b' k')
        (.call (.ident op.toStr) (.positional (.cons sa (.cons sb (.cons sk .nil)))))) := by
  refine ⟨?_, ⟨.modular op ca cb ck⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.modular op a b k) = .ok (.modular op a b k) from rfl)]
  simp only [descend, ha, hb, hk, bind, pure, Except.bind, Except.pure]


/-- Ordinary call arguments retain every complete carrier, including nested wrapping tags. -/
theorem orderNamed_input_call (C : Contract) {funs f args}
    (pairs : List (RawExpr × Syn .expr))
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f args))) = .ok (pairs.map Prod.fst))
    (unclaimed : R.claims f = false)
    (carriers : ∀ i : Fin pairs.length, Input T R C (pairs[i]).1 (pairs[i]).2) :
    (.call f args : RawExpr).orderNamed funs = .ok (.call f (pairs.map Prod.fst)) ∧
      Nonempty (Input T R C (.call f (pairs.map Prod.fst))
        (.call (.ident f) (.positional (pairs.foldr (fun p ts => .cons p.2 ts) .nil)))) := by
  refine ⟨?_, ⟨.call f unclaimed carriers⟩⟩
  rw [orderNamed_children step]
  simp only [descend, children, bind, pure, Except.bind, Except.pure]

/-- Tuple reconstruction retains the first two carriers and every actual normalized tail carrier. -/
theorem orderNamed_input_tuple (C : Contract) {funs args a b sa sb}
    (pairs : List (RawExpr × Syn .expr))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.tuple args))) = .ok (a :: b :: pairs.map Prod.fst))
    (ca : Input T R C a sa) (cb : Input T R C b sb)
    (tail : ∀ i : Fin pairs.length, Input T R C (pairs[i]).1 (pairs[i]).2) :
    (.tuple args : RawExpr).orderNamed funs = .ok (.tuple (a :: b :: pairs.map Prod.fst)) ∧
      Nonempty (Input T R C (.tuple (a :: b :: pairs.map Prod.fst))
        (.tuple (.some sa) (.cons (.some sb) (pairs.foldr (fun p ts => .cons (.some p.2) ts) .nil)))) := by
  refine ⟨?_, ⟨.tuple ca cb tail⟩⟩
  rw [orderNamed_children (show orderNamedStep funs (.tuple args) = .ok (.tuple args) from rfl)]
  simp only [descend, children, bind, pure, Except.bind, Except.pure]

/-- Slot inference consumes its own list step; it does not reuse the tuple parent's fuel. -/
theorem inferN_slots_cons {e es τ τs n} {d : Typed Γ e τ} {ds : Source.TypedSlots Γ es τs}
    (head : Typed.inferN n Γ e = some ⟨τ, d⟩)
    (tail : Source.TypedSlots.inferN n Γ es = some ⟨τs, ds⟩) :
    Source.TypedSlots.inferN (n + 1) Γ (.cons (.some e) es) = some ⟨τ :: τs, .cons d ds⟩ := by
  show (Typed.inferN n Γ e >>= _) = _
  simp only [head, tail, bind, pure, Option.bind]

/-- Canonical tuple normalization retains arbitrary tails, every mobile conversion,
actual slot inference and the full argument-spine annotation and computation. -/
theorem orderNamed_tuple_infer_eval (C : Contract) {funs args a b sa sb τ σ σs n}
    (pairs : List (RawExpr × Syn .expr))
    {da : Typed Γ sa τ}
    {ds : Source.TypedSlots Γ (.cons (.some sb) (pairs.foldr (fun p ts => .cons (.some p.2) ts) .nil)) (σ :: σs)}
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.tuple args))) =
      .ok (a :: b :: pairs.map Prod.fst))
    (ca : Input T R C a sa) (cb : Input T R C b sb)
    (tail : ∀ i : Fin pairs.length, Input T R C (pairs[i]).1 (pairs[i]).2)
    (first : Typed.inferN n Γ sa = some ⟨τ, da⟩)
    (slots : Source.TypedSlots.inferN n Γ (.cons (.some sb) (pairs.foldr (fun p ts => .cons (.some p.2) ts) .nil)) =
      some ⟨σ :: σs, ds⟩)
    (firstMode tailMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let source := Syn.tuple (.some sa) (.cons (.some sb) (pairs.foldr (fun p ts => .cons (.some p.2) ts) .nil))
    let dt : Typed Γ source (.tuple (τ.mobile :: (σ :: σs).map STy.mobile)) :=
      .tuple da ds (List.cons_ne_nil σ σs)
    let head := (⟨da.toR, firstMode⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τ).convert ambient Source.mobile_conv
    let rest : AnnotatedExpr.Args Γ.env Γ.tys ((σ :: σs).map STy.mobile) := ⟨ds.toR, tailMode⟩
    let values := AnnotatedExpr.Args.cons head rest
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.tuple (τ.mobile :: (σ :: σs).map STy.mobile)) :=
      ⟨.tuple values.term, AnnotatedExpr.Mode.node ambient (fun _ => values.mode)⟩
    (.tuple args : RawExpr).orderNamed funs = .ok (.tuple (a :: b :: pairs.map Prod.fst)) ∧
      Nonempty (Input T R C (.tuple (a :: b :: pairs.map Prod.fst)) source) ∧
      Typed.inferN (n + 1) Γ source = some ⟨.tuple (τ.mobile :: (σ :: σs).map STy.mobile), dt⟩ ∧
      built.erase = dt.toR ∧ built.at [0, 0, 0] = some ⟨τ, ⟨da.toR, firstMode⟩⟩ ∧
      (AnnotatedExpr.Term.expr built.erase).at [0, 1] = some (.args ds.toR) ∧
      (∀ path, built.mode (0 :: 0 :: 0 :: path) = firstMode path) ∧
      (∀ path, built.mode (0 :: 1 :: path) = tailMode path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.tuple (τ.mobile :: (σ :: σs).map STy.mobile)) (do
            return .tuple (← values.eval G {F with checked := ambient} fuel plan known false))) := by
  dsimp only
  obtain ⟨run, carrier⟩ := orderNamed_input_tuple C pairs children ca cb tail
  refine ⟨run, carrier, inferN_tuple first slots, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro G F fuel plan known
  rfl

/-- Three ordinary arguments use their actual decreasing inference horizons. -/
theorem inferN_args_three {a b k τa τb τk n}
    {da : Typed Γ a τa} {db : Typed Γ b τb} {dk : Typed Γ k τk}
    (ia : Typed.inferN (n + 3) Γ a = some ⟨τa, da⟩)
    (ib : Typed.inferN (n + 2) Γ b = some ⟨τb, db⟩)
    (ik : Typed.inferN (n + 1) Γ k = some ⟨τk, dk⟩) :
    Source.TypedArgs.inferN (n + 4) Γ (.cons a (.cons b (.cons k .nil))) =
      some ⟨[τa, τb, τk], .cons da (.cons db (.cons dk .nil))⟩ := by
  simp only [Source.TypedArgs.inferN, ia, ib, ik, bind, pure, Option.bind]

/-- Actual modular callback results (intrinsic or unshadowed call) use ORIGINAL
input fuel. Builtin selection, status, call type and each child procedure remain explicit. -/
theorem orderNamed_modular_builtin_infer_eval (C : Contract)
    {funs original op a b k a' b' k' sa sb sk τa τb τk τ bfn feature n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb} {dk : Typed Γ sk τk}
    (step : orderNamedStep funs original = .ok (.modular op a b k))
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel original) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel original) b = .ok b')
    (hk : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel original) k = .ok k')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb) (ck : Input T R C k' sk)
    (ia : Typed.inferN (n + 3) Γ sa = some ⟨τa, da⟩)
    (ib : Typed.inferN (n + 2) Γ sb = some ⟨τb, db⟩)
    (ik : Typed.inferN (n + 1) Γ sk = some ⟨τk, dk⟩)
    (selected : Γ.resolve op.toStr = some (.builtin bfn))
    (status : bfn.status = .admitted feature)
    (callType : bfn.callTy Γ.isBase Γ.mapFree [τa, τb, τk] = some τ)
    (ma mb mk : AnnotatedExpr.Mode) (ambient : Bool) :
    let source := Syn.call (.ident op.toStr) (.positional (.cons sa (.cons sb (.cons sk .nil))))
    let dargs : Source.TypedArgs Γ (.cons sa (.cons sb (.cons sk .nil))) [τa, τb, τk] :=
      .cons da (.cons db (.cons dk .nil))
    let dt : Typed Γ source τ := .builtinCall selected status dargs callType
    let values := AnnotatedExpr.Args.cons (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa)
      (AnnotatedExpr.Args.cons ⟨db.toR, mb⟩ (AnnotatedExpr.Args.cons ⟨dk.toR, mk⟩ AnnotatedExpr.Args.nil))
    let built := AnnotatedExpr.Expr.builtin ambient bfn values callType
    original.orderNamed funs = .ok (.modular op a' b' k') ∧
      Nonempty (Input T R C (.modular op a' b' k') source) ∧
      Typed.inferN (n + 5) Γ source = some ⟨τ, dt⟩ ∧ built.erase = dt.toR ∧
      built.at [0, 0] = some ⟨τa, ⟨da.toR, ma⟩⟩ ∧
      built.at [0, 1, 0] = some ⟨τb, ⟨db.toR, mb⟩⟩ ∧
      built.at [0, 1, 1, 0] = some ⟨τk, ⟨dk.toR, mk⟩⟩ ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (0 :: 1 :: 0 :: path) = mb path) ∧
      (∀ path, built.mode (0 :: 1 :: 1 :: 0 :: path) = mk path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ
          (AnnotatedExpr.evalBuiltin G {F with checked := ambient} fuel values.mode bfn values.term τ plan known)) := by
  dsimp only
  refine ⟨?_, ⟨.modular op ca cb ck⟩,
    inferN_builtin (inferN_args_three ia ib ik) selected status callType,
    rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ?_⟩
  · rw [orderNamed_children step]
    simp only [descend, ha, hb, hk, bind, pure, Except.bind, Except.pure]
  · intro G F fuel plan known
    exact AnnotatedExpr.Expr.eval_builtin G F fuel ambient bfn _ callType plan known

/-- An unshadowed modular call also preserves independently annotated operands. -/
theorem orderNamed_input_modular_call (C : Contract) {funs f op a b k a' b' k' sa sb sk}
    (shadow : funs.any (fun p : Name × FunDecl => p.1 == f) = false)
    (modular : ModOp.ofName? f = some op)
    (ha : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a,b,k])) a = .ok a')
    (hb : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a,b,k])) b = .ok b')
    (hk : RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f [a,b,k])) k = .ok k')
    (ca : Input T R C a' sa) (cb : Input T R C b' sb) (ck : Input T R C k' sk) :
    (.call f [a,b,k] : RawExpr).orderNamed funs = .ok (.modular op a' b' k') ∧
      Nonempty (Input T R C (.modular op a' b' k')
        (.call (.ident op.toStr) (.positional (.cons sa (.cons sb (.cons sk .nil)))))) := by
  refine ⟨?_, ⟨.modular op ca cb ck⟩⟩
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ]
  simp only [orderNamedStep, shadow, modular, Bool.false_eq_true, ↓reduceIte,
    bind, pure, Except.bind, Except.pure, ha, hb, hk]

/-- Folding constructs a genuine inferred constant and its entire annotated computation,
for arbitrary modes and runtime flags; the unchanged branch retains its original child. -/
theorem foldConst_annotated_literal {e out} (run : e.foldConst = .ok out) :
    out = e ∨ ∃ t q, ∃ d : Typed Γ t (.rational q), ExprX T R out t ∧
      (∀ n, Typed.inferN (n + 1) Γ t = some ⟨.rational q, d⟩) ∧
      (∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk d.toR mode).eval G F (n + 1) plan known = pure (.const q)) := by
  rcases ElabHoist.foldConst_same_or_lit e out run with same | literal
  · exact Or.inl same
  · right
    unfold RawExpr.isLit at literal
    split at literal <;> cases literal
    all_goals
      first
      | refine ⟨Decode.num _, _, .const rfl rfl rfl, .num _, fun _ => rfl, ?_⟩
      | refine ⟨.unaryPrefix .neg (Decode.num _), _, .const rfl rfl rfl,
          .neg (.num _), fun _ => rfl, ?_⟩
      intro mode G F n plan known
      change AnnotatedExpr.evalE G F (n + 1) mode (.const _) plan known = _
      cases known <;> rfl


/-- The actual named-struct callback retains scope, state and memo. Its output
spelling supplies the Source call; argument inference derives the parent procedure.
The callback may generate, reorder or omit raw arguments and return a claimed spelling. -/
theorem named_struct_callback_infer_eval (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr)
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (program : SProg C) (out : RawExpr)
    {target : String} {ts : Syn (.list .expr)} {σs : List STy} {n : Nat}
    {dn : Source.DeclName} {fs : List (String × STy)} {da : Source.TypedArgs Γ ts σs}
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = false)
    (callback : rc.hoist (.call f (((C.structFields f).map Prod.fst).map fun key =>
      (Semantics.lookupBy key (ns.zip args)).getD (.num 0))) sc st memo =
        .ok (((program, out), st'), memo'))
    (spelling : ExprX T R out (.call (.ident target) (.positional ts)))
    (inference : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (conversion : Γ.convTarget target = none) (selected : Γ.structOf target = some dn)
    (fields : Γ.env.structFields dn .memory = some fs)
    (fit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true)
    (argumentMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.ident target) (.positional ts)) (.struct .memory dn) :=
      .structNew selected fields da fit
    let converted := da.toR.convert (fs.map Prod.snd) fit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.struct .memory dn) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => argumentMode)⟩
    hoistWith C rc (.named f ns args) sc st memo = .ok (((program, out), st'), memo') ∧
      ExprX T R out (.call (.ident target) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident target) (.positional ts)) = some ⟨_, dt⟩ ∧
      (∀ path, built.mode (0 :: path) = argumentMode path) ∧
      (∀ path σ (e : Source.RExpr Γ.env Γ.tys σ),
        (AnnotatedExpr.Term.convArgs converted).at path = some (.expr e) ↔
          (AnnotatedExpr.Term.args da.toR).at path = some (.expr e)) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (.struct .memory dn) (do
            let vs ← AnnotatedExpr.evalConvArgs G {F with checked := ambient} fuel
              argumentMode converted plan known
            let values ← Source.fieldsOf vs (Γ.env.layout.fields dn)
            pure (.val (← Source.allocRef (Source.Data.struct values))))) := by
  dsimp only
  refine ⟨?_, spelling, inferN_structNew inference conversion selected fields fit,
    (fun _ => rfl), ?_, ?_⟩
  · exact (named_run C rc f ns args sc st st' memo memo' (program, out)).mpr
      ⟨nonempty, names, effects, callback⟩
  · intro path σ e
    exact AnnotatedExpr.Term.convert_occurrence da.toR _ path e
  · intro G F fuel plan known
    rfl

/-- Named struct preparation preserves the actual recursive child's entire annotated
computation. Child construction and original-to-selected mode transport stay explicit. -/
theorem named_annotated_eval (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (n : Nat)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr)
    {τ : STy} (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr)
    (fuel : Nat) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (value : Source.EM Γ.env Γ.tys (Source.RVal Γ.env.layout τ))
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (child : ∀ p st₁ m₁,
      rc.hoist (.call f (((C.structFields f).map (·.1)).map fun g =>
        (Semantics.lookupBy g (ns.zip args)).getD (.num 0))) sc st m = .ok ((p, st₁), m₁) →
      ∃ t, ∃ d : Typed Γ t τ, Nonempty (Input T R C p.2 t) ∧
        Typed.inferN n Γ t = some ⟨τ, d⟩ ∧
        (AnnotatedExpr.Expr.mk d.toR mode).eval G F fuel plan known = value) :
    ∃ t, ∃ d : Typed Γ t τ, Nonempty (Input T R C out.2 t) ∧
      Typed.inferN n Γ t = some ⟨τ, d⟩ ∧
      (AnnotatedExpr.Expr.mk d.toR mode).eval G F fuel plan known = value :=
  child out st' m' ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.2

/-- Real Source leaf/collapse branches, indexed by their actual inference fuel.
The constructors carry guards, never parent inference or evaluation certificates.
Parentheses retain their extra inference step and no resolved wrapper node. -/
inductive LeafSelection (Γ : Source.Ctx) : Nat → Syn .expr → STy → Type where
  | constant {n s q} (value : s.const = some q) (address : s.isAddressLit = false)
      (hex : s.hexLen? = none) : LeafSelection Γ (n + 1) s (.rational q)
  | bytes {n literal len} (hex : (Syn.lit (.num literal) : Syn .expr).hexLen? = some len) :
      LeafSelection Γ (n + 1) (.lit (.num literal)) (.hexConst literal.value len)
  | address {n digits} (length : digits.length = 40) :
      LeafSelection Γ (n + 1) (.lit (.num (.hex digits true))) (.address false)
  | bool (n : Nat) (value : Bool) : LeafSelection Γ (n + 1) (.lit (.bool value)) .bool
  | str (n : Nat) (value : List UInt8) : LeafSelection Γ (n + 1) (.lit (.str value)) (.stringLit value)
  | hexStr (n : Nat) (value : List UInt8) : LeafSelection Γ (n + 1) (.lit (.hexStr value)) (.stringLit value)
  | unicodeStr (n : Nat) (value : List UInt8) : LeafSelection Γ (n + 1) (.lit (.unicodeStr value)) (.stringLit value)
  | loc {n x i τ} (resolved : Γ.resolve x = some (.loc i)) (slot : Γ.tys[i]? = some τ) :
      LeafSelection Γ (n + 1) (.ident x) τ
  | state {n x declaration τ} (resolved : Γ.resolve x = some (.decls [declaration]))
      (type : declaration.varTy Γ.env = some τ) : LeafSelection Γ (n + 1) (.ident x) τ
  | this {n c} (resolved : Γ.resolve "this" = some (.builtin .this)) (scope : Γ.scope = some c) :
      LeafSelection Γ (n + 1) (.ident "this") (.contract ⟨none, c⟩)
  | magic {n g member builtin τ feature} (resolved : Γ.resolve g = some (.builtin builtin))
      (status : builtin.memberStatus member = some (.admitted feature)) (type : builtin.memberTy member = some τ)
      (value : (builtin == .msg && member == "value" && !Γ.msgValue) = false) :
      LeafSelection Γ (n + 1) (.member (.ident g) member) τ
  | compare {n s a b qa qb} (equality : Bool)
      (kind : s.binOp? = some (if equality then .eq else .order, a, b))
      (constant : s.const = none) (left : a.const = some qa) (right : b.const = some qb) :
      LeafSelection Γ (n + 1) s .bool
  | paren {n s τ} (constant : s.const = none) (child : LeafSelection Γ n s τ) :
      LeafSelection Γ (n + 1) (.tuple (.some s) .nil) τ

/-- The selected constructor builds the actual Source derivation. -/
def LeafSelection.typed {n s τ} : LeafSelection Γ n s τ → Typed Γ s τ
  | .constant value notAddress hex => .const value notAddress hex
  | .bytes hex => .litBytes hex
  | .address length => .litAddress length
  | .bool _ value => .bool value
  | .str _ value => .str value
  | .hexStr _ value => .hexStr value
  | .unicodeStr _ value => .unicodeStr value
  | .loc resolved slot => .loc resolved slot
  | .state resolved type => .state resolved type
  | .this resolved scope => .this resolved scope
  | .magic resolved status type value => .magic resolved status type value
  | .compare equality kind _ left right => comparisonConstTyped equality kind left right
  | .paren _ child => .paren child.typed

private theorem inferN_leaf_bytes {literal : Source.NumLit} {len : Nat} (n : Nat)
    (hex : (Syn.lit (.num literal) : Syn .expr).hexLen? = some len) :
    Typed.inferN (n + 1) Γ (.lit (.num literal)) = some ⟨.hexConst literal.value len, .litBytes hex⟩ := by
  have noConst : Source.tryConst Γ (.lit (.num literal)) = none := by
    unfold Source.tryConst
    split
    · rename_i _ _ _ other
      rw [hex] at other
      cases other
    · rfl
  rw [Typed.inferN, noConst, Option.orElse_none]
  dsimp only
  split
  · rename_i len' actual
    cases Option.some.inj (actual.symm.trans hex)
    rfl
  · rename_i actual
    cases actual.symm.trans hex

private theorem inferN_leaf_address {digits : List (Fin 16)} (n : Nat) (length : digits.length = 40) :
    Typed.inferN (n + 1) Γ (.lit (.num (.hex digits true))) = some ⟨.address false, .litAddress length⟩ := by
  have noConst : (Syn.lit (.num (.hex digits true)) : Syn .expr).const = none := by
    change (if 39 ≤ digits.length ∧ digits.length ≤ 41 then none else some _) = none
    rw [if_pos (by omega)]
  rw [Typed.inferN, ArithmeticInference.tryConst_none noConst, Option.orElse_none]
  have hex := Source.Syn.hexLen?_addressLike (cs := true) length
  dsimp only
  split
  · rename_i len actual
    cases actual.symm.trans hex
  · simp only [length, ↓reduceDIte]

/-- Actual inference is derived at the selected horizon, including literal
precedence, name resolution and all Source refusal guards. -/
theorem LeafSelection.infer {n s τ} (selection : LeafSelection Γ n s τ) :
    Typed.inferN n Γ s = some ⟨τ, selection.typed⟩ := by
  induction selection with
  | constant value address hex => exact ArithmeticInference.inferN_const value address hex
  | bytes hex => exact inferN_leaf_bytes _ hex
  | address length => exact inferN_leaf_address _ length
  | bool n value => rfl
  | str n value => rfl
  | hexStr n value => rfl
  | unicodeStr n value => rfl
  | loc resolved slot => exact ArgumentInference.inferN_loc resolved slot
  | state resolved type => exact inferN_state resolved type
  | this resolved scope => exact inferN_this resolved scope
  | magic resolved status type value => exact inferN_magic resolved status type value
  | compare equality kind constant left right =>
    rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant, Option.orElse_none]
    cases equality
    · exact ArithmeticInference.inferBin_order_const kind left right
    · exact ArithmeticInference.inferBin_eq_const kind left right
  | @paren n s τ constant child ih =>
    have noConst : (Syn.tuple (.some s) .nil : Syn .expr).const = none := constant
    rw [Typed.inferN, ArithmeticInference.tryConst_none noConst, Option.orElse_none]
    change (Typed.inferN n Γ s >>= _) = _
    rw [ih]
    rfl

/-- Leaf annotations retain every supplied mode, even when inference erased syntax. -/
def LeafSelection.annotate {n s τ} (selection : LeafSelection Γ n s τ)
    (mode : AnnotatedExpr.Mode) : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
  ⟨selection.typed.toR, mode⟩

/-- A collapsed Source leaf has no written resolved child, regardless of raw arity. -/
theorem LeafSelection.parts {n s τ} (selection : LeafSelection Γ n s τ) :
    (AnnotatedExpr.Term.expr selection.typed.toR).parts = [] := by
  induction selection with
  | compare equality kind constant left right => cases equality <;> rfl
  | paren constant child ih => exact ih
  | _ => rfl

/-- Arbitrary descendant modes cannot affect a resolved leaf. Its own mode
sets the actual Source frame, including delegated state-initializer behavior. -/
theorem LeafSelection.eval {n s τ} (selection : LeafSelection Γ n s τ)
    (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (selection.annotate mode).eval G F fuel plan known =
      Source.evalE G {F with checked := mode []} fuel selection.typed.toR plan known := by
  have children : AnnotatedExpr.ChildEquations G {F with checked := mode []}
      (.expr selection.typed.toR) fuel mode (fun _ => mode []) plan known := by
    constructor <;> intro _ _ _ _ impossible _ <;>
      simp only [selection.parts, List.getElem?_nil] at impossible <;> cases impossible
  have eq := AnnotatedExpr.evalE_congr_children G F fuel mode (fun _ => mode [])
    selection.typed.toR plan known rfl children
  exact eq.trans ((AnnotatedExpr.evalE_checked G F (mode []) fuel (fun _ => mode [])
    selection.typed.toR plan known).symm.trans
      (AnnotatedExpr.Expr.eval_inherit G {F with checked := mode []} fuel
        selection.typed.toR plan known))

/-- Registered leaf assembly uses the actual transformed arguments and selected
Source branch. Opaque raw data is retained without inventing child typing.
The inherited-mode bridge compares complete EM computations at identical fuel. -/
theorem orderNamed_claimed_leaf_infer_eval {funs f args es entry source τ n}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry) (spelled : entry.spell es = some source)
    (selection : LeafSelection Γ n source τ) :
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) source ∧
      Typed.inferN n Γ source = some ⟨τ, selection.typed⟩ ∧
      (AnnotatedExpr.Term.expr selection.typed.toR).parts = [] ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (selection.annotate (fun _ => F.checked)).eval G F fuel plan known =
          Source.evalE G F fuel selection.typed.toR plan known) := by
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, selection.infer, selection.parts, ?_⟩
  intro G F fuel plan known
  exact AnnotatedExpr.Expr.eval_inherit G F fuel selection.typed.toR plan known

/-- Registered elementary casts use any admitted elementary spelling, not just
v1 integer aliases, and keep the actual explicit-conversion operation and child. -/
theorem orderNamed_claimed_elem_infer_eval {funs f args es entry el sa σ n}
    {da : Typed Γ sa σ} (hel : el ≠ Source.Elem.addressPayable)
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.elemType el hel) (.positional (.cons sa .nil))))
    (inference : Typed.inferN n Γ sa = some ⟨σ, da⟩)
    (explicit : σ.explicit Γ.isBase Γ.mapFree (el.ty σ.convLoc) = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let target := el.ty σ.convLoc
    let dt : Typed Γ (.call (.elemType el hel) (.positional (.cons sa .nil))) target :=
      .convElem da rfl explicit
    let built : AnnotatedExpr.Expr Γ.env Γ.tys target :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.elemType el hel) (.positional (.cons sa .nil))) ∧
      Typed.inferN (n + 1) Γ (.call (.elemType el hel) (.positional (.cons sa .nil))) = some ⟨target, dt⟩ ∧
      built.at [0] = some ⟨σ, ⟨da.toR, mode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known target (do
          Source.convExplicitRV {F with checked := ambient} fuel target
            (← AnnotatedExpr.evalE G {F with checked := ambient} fuel mode da.toR plan known))) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, ?_, rfl, ?_⟩
  · show (Typed.inferN n Γ sa >>= _) = _
    rw [inference]
    simp only [Option.bind_eq_bind, Option.bind_some, explicit, ↓reduceDIte]
    rfl
  · intro G F fuel plan known
    rfl

/-- The distinct payable syntax derives its real guard from the selected child
inference and retains extraction failure and the child's complete annotation. -/
theorem orderNamed_claimed_payable_infer_eval {funs f args es entry sa σ n}
    {da : Typed Γ sa σ}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.payableConv (.positional (.cons sa .nil))))
    (inference : Typed.inferN n Γ sa = some ⟨σ, da⟩) (allowed : σ.isPayableArg = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.payableConv (.positional (.cons sa .nil))) (.address true) := .payable da allowed
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.address true) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.payableConv (.positional (.cons sa .nil))) ∧
      Typed.inferN (n + 1) Γ (.payableConv (.positional (.cons sa .nil))) = some ⟨.address true, dt⟩ ∧
      built.at [0] = some ⟨σ, ⟨da.toR, mode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (.address true) (do
          match ← Source.getV
            (← AnnotatedExpr.evalE G {F with checked := ambient} fuel mode da.toR plan known) with
          | .address x | .contract x => pure (.val (.address x))
          | _ => Source.EM.halt (.stuck "payable"))) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, ?_, rfl, ?_⟩
  · show (Typed.inferN n Γ sa >>= _) = _
    rw [inference]
    simp only [Option.bind_eq_bind, Option.bind_some, allowed, ↓reduceDIte]
    rfl
  · intro G F fuel plan known
    simp only [Typed.toR, AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
      AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node]
    congr 1
    congr 1
    funext av
    congr 1
    funext v
    cases v <;> try rfl
    all_goals rename_i impossible
    all_goals cases impossible

/-- A registered allocation uses the selected Source memory type and real size
inference, retaining the original allocation bound and complete heap operation. -/
theorem orderNamed_claimed_newArray_infer_eval {funs f args es entry t sa σ τ n}
    {da : Typed Γ sa σ}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.new t) (.positional (.cons sa .nil))))
    (memoryType : t.ty Γ.env Γ.scope .memory = some τ) (newable : τ.newable = true)
    (inference : Typed.inferN n Γ sa = some ⟨σ, da⟩) (index : σ.isIndex = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.new t) (.positional (.cons sa .nil))) τ :=
      .newArray memoryType newable da index
    let built : AnnotatedExpr.Expr Γ.env Γ.tys τ :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.new t) (.positional (.cons sa .nil))) ∧
      Typed.inferN (n + 1) Γ (.call (.new t) (.positional (.cons sa .nil))) = some ⟨τ, dt⟩ ∧
      built.at [0] = some ⟨σ, ⟨da.toR, mode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known τ (do
          let k ← Source.indexNat
            (← AnnotatedExpr.evalE G {F with checked := ambient} fuel mode da.toR plan known)
          if 2 ^ 64 ≤ k then Source.EM.lift (Source.panic .alloc)
          else pure (.val (← Source.allocRef (← Source.EM.lift (Source.newData τ k)))))) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, inferN_newArray memoryType newable inference index, rfl, ?_⟩
  intro G F fuel plan known
  rfl

private theorem inferN_abiDecode {g x ts σ τs n} {dx : Typed Γ x σ}
    (resolved : Γ.resolve g = some (.builtin .abi))
    (child : Typed.inferN n Γ x = some ⟨σ, dx⟩) (source : σ.decodeSrc = true)
    (types : Γ.decodeTys ts = some τs) (allowed : τs.all (STy.decodable Γ.env) = true) :
    Typed.inferN (n + 1) Γ (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil)))) =
      some ⟨STy.ret τs, .abiDecode resolved dx source types allowed⟩ := by
  have run : Source.inferDecode Γ g x ts (fun _ => Typed.inferN n Γ x) =
      some ⟨STy.ret τs, .abiDecode resolved dx source types allowed⟩ := by
    unfold Source.inferDecode
    split
    · simp only [child, source, ↓reduceDIte]
      split
      · rename_i result actual
        cases Option.some.inj (actual.symm.trans types)
        simpa only [allowed, ↓reduceDIte]
      · simp_all
    · simp_all
  show (Source.inferDecode Γ g x ts (fun _ => Typed.inferN n Γ x)).orElse _ = _
  rw [run]
  rfl

/-- ABI decode's first dispatch branch infers only its data child. The selected
type-list syntax is resolved as types, never fabricated as a runtime argument. -/
theorem orderNamed_claimed_abiDecode_infer_eval {funs f args es entry g x ts σ τs n}
    {dx : Typed Γ x σ}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil)))))
    (resolved : Γ.resolve g = some (.builtin .abi))
    (child : Typed.inferN n Γ x = some ⟨σ, dx⟩) (source : σ.decodeSrc = true)
    (types : Γ.decodeTys ts = some τs) (allowed : τs.all (STy.decodable Γ.env) = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil)))) (STy.ret τs) :=
      .abiDecode resolved dx source types allowed
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (STy.ret τs) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil)))) ∧
      Typed.inferN (n + 1) Γ (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil)))) =
        some ⟨STy.ret τs, dt⟩ ∧
      built.at [0] = some ⟨σ, ⟨dx.toR, mode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (STy.ret τs) (do
          let v ← AnnotatedExpr.evalE G {F with checked := ambient} fuel mode dx.toR plan known
          Source.abiDecodeData (← Source.bytesOfRV {F with checked := ambient} fuel v) τs)) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, inferN_abiDecode resolved child source types allowed, rfl, ?_⟩
  intro G F fuel plan known
  rfl

private def abiMember : Source.AbiKind → String
  | .encode => "encode" | .encodePacked => "encodePacked"
  | .encodeWithSelector => "encodeWithSelector" | .encodeWithSignature => "encodeWithSignature"
private theorem abiMember_ofMember {name kind} (member : Source.AbiKind.ofMember name = some kind) :
    name = abiMember kind := by
  unfold Source.AbiKind.ofMember at member
  split at member <;> first | (cases Option.some.inj member; rfl) | cases member
private def abiDispatch (Γ : Source.Ctx) (g name : String) (ts : Syn (.list .expr))
    (σs : List STy) (da : Source.TypedArgs Γ ts σs) :
    Option (Source.Inferred Γ (.call (.member (.ident g) name) (.positional ts))) :=
  match hr : Γ.resolve g, hk : Source.AbiKind.ofMember name with
  | some (.builtin .abi), some kind =>
    if allowed : kind.argsOK Γ.isBase Γ.mapFree σs = true then some ⟨_, .abiEncode hr hk da allowed⟩ else none
  | _, _ => none
private theorem abiDispatch_success {g name ts σs kind} (da : Source.TypedArgs Γ ts σs)
    (resolved : Γ.resolve g = some (.builtin .abi)) (member : Source.AbiKind.ofMember name = some kind)
    (allowed : kind.argsOK Γ.isBase Γ.mapFree σs = true) :
    abiDispatch Γ g name ts σs da = some ⟨.bytes .memory, .abiEncode resolved member da allowed⟩ := by
  unfold abiDispatch
  split
  · rename_i result actualResolve actualMember
    cases Option.some.inj (actualMember.symm.trans member)
    simpa only [allowed, ↓reduceDIte]
  · simp_all
private theorem inferN_abiEncode {g name ts σs kind n} {da : Source.TypedArgs Γ ts σs}
    (resolved : Γ.resolve g = some (.builtin .abi)) (member : Source.AbiKind.ofMember name = some kind)
    (child : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (allowed : kind.argsOK Γ.isBase Γ.mapFree σs = true) :
    Typed.inferN (n + 1) Γ (.call (.member (.ident g) name) (.positional ts)) =
      some ⟨.bytes .memory, .abiEncode resolved member da allowed⟩ := by
  have spelling := abiMember_ofMember member
  subst name
  cases kind <;>
    (show (Source.TypedArgs.inferN n Γ ts >>= _) = _
     rw [child]
     change (abiDispatch Γ g _ ts σs da).orElse _ = _
     rw [abiDispatch_success da resolved member allowed]
     rfl)

/-- Encoding uses all four actual ABI members and their original argument guards.
The real argument-container slot retains the complete independent mode function. -/
theorem orderNamed_claimed_abiEncode_infer_eval {funs f args es entry g name ts σs kind n}
    {da : Source.TypedArgs Γ ts σs}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.member (.ident g) name) (.positional ts)))
    (resolved : Γ.resolve g = some (.builtin .abi)) (member : Source.AbiKind.ofMember name = some kind)
    (child : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (allowed : kind.argsOK Γ.isBase Γ.mapFree σs = true)
    (mode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt : Typed Γ (.call (.member (.ident g) name) (.positional ts)) (.bytes .memory) :=
      .abiEncode resolved member da allowed
    let built : AnnotatedExpr.Expr Γ.env Γ.tys (.bytes .memory) :=
      ⟨dt.toR, AnnotatedExpr.Mode.node ambient (fun _ => mode)⟩
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.member (.ident g) name) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.member (.ident g) name) (.positional ts)) = some ⟨.bytes .memory, dt⟩ ∧
      (AnnotatedExpr.Term.expr built.erase).at [0] = some (.args da.toR) ∧
      built.mode.child 0 = mode ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known = Source.withLibraryCalldata known (.bytes .memory) (do
          let vs ← AnnotatedExpr.evalArgs G {F with checked := ambient} fuel mode da.toR plan known
          let data ← match kind, vs with
            | .encode, vs => Source.encodeVals {F with checked := ambient} fuel false vs
            | .encodePacked, vs => Source.encodeVals {F with checked := ambient} fuel true vs
            | .encodeWithSelector, .cons s vs => do
              let sel := (← Source.getV (← Source.convRV {F with checked := ambient} fuel (.fixedBytes 4 (by decide)) s)).bytesOf
              pure (sel ++ (← Source.encodeVals {F with checked := ambient} fuel false vs))
            | .encodeWithSignature, .cons s vs => do
              let sig ← Source.bytesOfRV {F with checked := ambient} fuel s
              pure ((Source.wordBytes (G.fixed.hash sig)).take 4 ++ (← Source.encodeVals {F with checked := ambient} fuel false vs))
            | _, _ => Source.EM.halt (.stuck "abi arguments")
          pure (.val (← Source.allocRef (Source.Data.bytes data))))) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, inferN_abiEncode resolved member child allowed, rfl, rfl, ?_⟩
  intro G F fuel plan known
  simp only [Typed.toR, AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE,
    AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node]
  congr 1
  congr 1
  funext vs
  cases kind <;> cases vs <;> rfl

/-- Actual first member-call alternative, with the original data callback fuel. -/
private def memberDecodePrefix (Γ : Source.Ctx) (a : Syn .expr) (name : String)
    (ts : Syn (.list .expr)) (n : Nat) : Option (Source.Inferred Γ (.call (.member a name) (.positional ts))) :=
  match a, name, ts with
  | .ident g, "decode", .cons x (.cons types .nil) => Source.inferDecode Γ g x types (fun _ => Typed.inferN n Γ x)
  | _, _, _ => none
private def memberAbiPrefix (Γ : Source.Ctx) (a : Syn .expr) (name : String)
    (ts : Syn (.list .expr)) (σs : List STy) (da : Source.TypedArgs Γ ts σs) :
    Option (Source.Inferred Γ (.call (.member a name) (.positional ts))) :=
  match a with | .ident g => abiDispatch Γ g name ts σs da | _ => none
private theorem abiDispatch_none {g name ts σs} (da : Source.TypedArgs Γ ts σs)
    (member : Source.AbiKind.ofMember name = none) : abiDispatch Γ g name ts σs da = none := by
  unfold abiDispatch
  split <;> simp_all
/-- Canonical Source payment syntax; the two names are never ABI selectors. -/
def paymentSpelling (send : Bool) (a v : Syn .expr) : Syn .expr :=
  .call (.member a (if send then "send" else "transfer")) (.positional (.cons v .nil))
def paymentTyped (send : Bool) {a v σ} (dc : Typed Γ a (.address true)) (dv : Typed Γ v σ)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true) :
    Typed Γ (paymentSpelling send a v) (if send then .bool else .tuple []) := by
  cases send
  · exact .transfer dc dv fit
  · exact .send dc dv fit
private theorem payment_decode_none (send : Bool) (a v : Syn .expr) (n : Nat) :
    memberDecodePrefix Γ a (if send then "send" else "transfer") (.cons v .nil) n = none := by
  cases send <;> cases a <;> rfl
private theorem payment_abi_none (send : Bool) (a v : Syn .expr) {σ}
    (dv : Typed Γ v σ) :
    memberAbiPrefix Γ a (if send then "send" else "transfer") (.cons v .nil) [σ] (.cons dv .nil) = none := by
  cases a <;> first | exact abiDispatch_none _ (by cases send <;> rfl) | rfl
/-- Member payments preserve the real argument-list fuel layer: receiver n+2,
amount n+1, parent n+3. ABI-prefix refusal is derived from the actual names. -/
theorem inferN_payment (send : Bool) {a v σ n} {dc : Typed Γ a (.address true)} {dv : Typed Γ v σ}
    (receiver : Typed.inferN (n + 2) Γ a = some ⟨.address true, dc⟩)
    (amount : Typed.inferN (n + 1) Γ v = some ⟨σ, dv⟩)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true) :
    Typed.inferN (n + 3) Γ (paymentSpelling send a v) =
      some ⟨if send then .bool else .tuple [], paymentTyped send dc dv fit⟩ := by
  have args : Source.TypedArgs.inferN (n + 2) Γ (.cons v .nil) = some ⟨[σ], .cons dv .nil⟩ := by
    show (Typed.inferN (n + 1) Γ v >>= _) = _
    rw [amount]
    rfl
  show (memberDecodePrefix Γ a (if send then "send" else "transfer") (.cons v .nil) (n + 2)).orElse _ = _
  rw [payment_decode_none]
  change (Source.TypedArgs.inferN (n + 2) Γ (.cons v .nil) >>= _) = _
  rw [args]
  change (memberAbiPrefix Γ a (if send then "send" else "transfer") (.cons v .nil) [σ] (.cons dv .nil)).orElse _ = _
  rw [payment_abi_none]
  change (Typed.inferN (n + 2) Γ a >>= _) = _
  rw [receiver]
  cases send <;>
    (change (if h : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true then _ else none) = _
     rw [dif_pos fit]
     rfl)

/-- Retain both independent operand annotations through the real amount conversion. -/
def paymentAnnotated (send : Bool) {a v σ} (dc : Typed Γ a (.address true)) (dv : Typed Γ v σ)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true)
    (addressMode valueMode : AnnotatedExpr.Mode) (ambient : Bool) :
    AnnotatedExpr.Expr Γ.env Γ.tys (if send then .bool else .tuple []) :=
  ⟨(paymentTyped send dc dv fit).toR, AnnotatedExpr.Mode.node ambient (fun i =>
    if i == 0 then addressMode else AnnotatedExpr.Mode.node ambient (fun _ => valueMode))⟩
/-- Outcome classification preserves transfer's revert data and send's Boolean result.
Failures outside the returned Outcome continue to propagate through the enclosing bind. -/
def paymentResult {E : Source.Env} {Δ : Source.RCtx} (send : Bool) (outcome : Solidity.Roadmap.Outcome) :
    Source.EM E Δ (Source.RVal E.layout (if send then .bool else .tuple [])) :=
  match send, outcome with
  | false, .success _ => pure Source.RVal.unit
  | false, .revert data => Source.EM.halt (.revert data)
  | true, .success _ => pure (.val (.bool true))
  | true, .revert _ => pure (.val (.bool false))
/-- Registered payments keep the actual Source inference horizons, real inserted
conversion, independent child modes and complete payment/outcome computation. -/
theorem orderNamed_claimed_payment_infer_eval (send : Bool) {funs f args es entry a v σ n}
    {dc : Typed Γ a (.address true)} {dv : Typed Γ v σ}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry) (spelled : entry.spell es = some (paymentSpelling send a v))
    (receiver : Typed.inferN (n + 2) Γ a = some ⟨.address true, dc⟩)
    (amount : Typed.inferN (n + 1) Γ v = some ⟨σ, dv⟩)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true)
    (addressMode valueMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let dt := paymentTyped send dc dv fit
    let built := paymentAnnotated send dc dv fit addressMode valueMode ambient
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (paymentSpelling send a v) ∧
      Typed.inferN (n + 3) Γ (paymentSpelling send a v) = some ⟨if send then .bool else .tuple [], dt⟩ ∧
      built.at [0] = some ⟨.address true, ⟨dc.toR, addressMode⟩⟩ ∧
      built.at [1, 0] = some ⟨σ, ⟨dv.toR, valueMode⟩⟩ ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          Source.withLibraryCalldata known (if send then .bool else .tuple []) (do
            let outcome ← AnnotatedExpr.pay G {F with checked := ambient} fuel built.mode
              dc.toR (.conv dv.toR (.inl fit)) plan known
            paymentResult send outcome)) := by
  dsimp only
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  refine ⟨run.1, run.2, inferN_payment send receiver amount fit, ?_, ?_, ?_⟩
  · cases send <;> rfl
  · cases send <;> rfl
  · intro G F fuel plan known
    cases send <;>
      simp only [paymentAnnotated, paymentTyped, Typed.toR, AnnotatedExpr.Expr.eval,
        AnnotatedExpr.Expr.erase, AnnotatedExpr.evalE, AnnotatedExpr.Mode.node_root,
        paymentResult, Bool.false_eq_true, ↓reduceIte]
    all_goals
      congr 1
      congr 1
      funext outcome
      cases outcome <;> rfl

private theorem inferDecode_none_of_typed {g τ x types n} (dc : Typed Γ (.ident g) τ) :
    Source.inferDecode Γ g x types (fun _ => Typed.inferN n Γ x) = none := by
  unfold Source.inferDecode
  split
  · rename_i resolved
    have impossible := Typed.ident_builtin resolved dc
    cases impossible
  · rfl
private theorem memberDecode_none_of_typed {a name ts n τ} (dc : Typed Γ a τ) :
    memberDecodePrefix Γ a name ts n = none := by
  cases a <;> try rfl
  by_cases selected : name = "decode"
  · subst name
    cases ts with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons types tail =>
        cases tail with
        | cons _ _ => rfl
        | nil => exact inferDecode_none_of_typed dc
  · unfold memberDecodePrefix memberDecodePrefix.match_1
    dsimp only
    rw [dif_neg selected]
private theorem memberAbi_none_of_typed {a name ts σs τ} (dc : Typed Γ a τ)
    (da : Source.TypedArgs Γ ts σs) : memberAbiPrefix Γ a name ts σs da = none := by
  cases a <;> try rfl
  unfold memberAbiPrefix abiDispatch
  dsimp only
  split
  · rename_i kind resolved member
    have impossible := Typed.ident_builtin resolved dc
    cases impossible
  · rfl
private def extDispatch {c name ts σs dn} (dc : Typed Γ c (.contract dn))
    (da : Source.TypedArgs Γ ts σs) : Option (Source.Inferred Γ (.call (.member c name) (.positional ts))) :=
  match selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs with
  | [d] => match signature : d.fnSig Γ.env with
    | some (ps, rs) => some ⟨_, .extCall dc da selected signature⟩
    | none => none
  | _ => none
private theorem extDispatch_success {c name ts σs dn fd ps rs} (dc : Typed Γ c (.contract dn))
    (da : Source.TypedArgs Γ ts σs)
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) :
    extDispatch (name := name) dc da = some ⟨STy.ret rs, .extCall dc da selected signature⟩ := by
  unfold extDispatch
  split
  · rename_i actual actualSelected
    cases List.singleton_inj.mp (actualSelected.symm.trans selected)
    split
    · rename_i actualPair actualSignature
      cases Option.some.inj (actualSignature.symm.trans signature)
      rfl
    · simp_all
  · simp_all
/-- Actual ordinary external inference derives both ABI-prefix refusals from
its typed receiver, including methods named decode/encode and identifier targets. -/
theorem inferN_external {c name ts σs dn fd ps rs n} {dc : Typed Γ c (.contract dn)}
    {da : Source.TypedArgs Γ ts σs}
    (receiver : Typed.inferN n Γ c = some ⟨.contract dn, dc⟩)
    (arguments : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) :
    Typed.inferN (n + 1) Γ (.call (.member c name) (.positional ts)) =
      some ⟨STy.ret rs, .extCall dc da selected signature⟩ := by
  show (memberDecodePrefix Γ c name ts n).orElse _ = _
  rw [memberDecode_none_of_typed dc]
  change (Source.TypedArgs.inferN n Γ ts >>= _) = _
  rw [arguments]
  change (memberAbiPrefix Γ c name ts σs da).orElse _ = _
  rw [memberAbi_none_of_typed dc da]
  change (Typed.inferN n Γ c >>= _) = _
  rw [receiver]
  change extDispatch dc da = _
  exact extDispatch_success dc da selected signature

def externalValueSpelling (c : Syn .expr) (name : String) (v : Syn .expr) (ts : Syn (.list .expr)) : Syn .expr :=
  .call (.callOptions (.member c name) (.namedArg "value" v) .nil) (.positional ts)
private def extValueDispatch {c name v ts σs dn σ} (dc : Typed Γ c (.contract dn))
    (dv : Typed Γ v σ) (da : Source.TypedArgs Γ ts σs) :
    Option (Source.Inferred Γ (externalValueSpelling c name v ts)) :=
  if fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true then
    match selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs with
    | [d] => match signature : d.fnSig Γ.env, payable : d.fnMut with
      | some (ps, rs), some .payable => some ⟨_, .extCallValue dc dv fit da selected signature payable⟩
      | _, _ => none
    | _ => none
  else none
private theorem extValueDispatch_success {c name v ts σs dn σ fd ps rs}
    (dc : Typed Γ c (.contract dn)) (dv : Typed Γ v σ) (da : Source.TypedArgs Γ ts σs)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true)
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) (payable : fd.fnMut = some .payable) :
    extValueDispatch (name := name) dc dv da =
      some ⟨STy.ret rs, .extCallValue dc dv fit da selected signature payable⟩ := by
  unfold extValueDispatch
  rw [dif_pos fit]
  split
  · rename_i result actualSelected
    cases List.singleton_inj.mp (actualSelected.symm.trans selected)
    split
    · rename_i actual actualSignature actualPayable
      cases Option.some.inj (actualSignature.symm.trans signature)
      rfl
    · simp_all
  · simp_all
/-- Value options use their actual direct branch: receiver, value and arguments
are inferred at the same predecessor horizon, with the original payable guard. -/
theorem inferN_externalValue {c name v ts σs dn σ fd ps rs n}
    {dc : Typed Γ c (.contract dn)} {dv : Typed Γ v σ} {da : Source.TypedArgs Γ ts σs}
    (receiver : Typed.inferN n Γ c = some ⟨.contract dn, dc⟩)
    (value : Typed.inferN n Γ v = some ⟨σ, dv⟩)
    (arguments : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true)
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) (payable : fd.fnMut = some .payable) :
    Typed.inferN (n + 1) Γ (externalValueSpelling c name v ts) =
      some ⟨STy.ret rs, .extCallValue dc dv fit da selected signature payable⟩ := by
  show (Typed.inferN n Γ c >>= _) = _
  rw [receiver]
  change (Typed.inferN n Γ v >>= _) = _
  rw [value]
  change (Source.TypedArgs.inferN n Γ ts >>= _) = _
  rw [arguments]
  change extValueDispatch dc dv da = _
  exact extValueDispatch_success dc dv da fit selected signature payable

def externalAnnotated {E : Source.Env} {Δ : Source.RCtx} {dn ps rs}
    (target : AnnotatedExpr.Expr E Δ (.contract dn)) (value : AnnotatedExpr.Expr E Δ (.int Source.IntTy.u256))
    (args : Source.RConvArgs E Δ ps) (argsMode : AnnotatedExpr.Mode) (fd : Source.Decl)
    (signature : fd.fnSig E = some (ps, rs)) (ambient : Bool) : AnnotatedExpr.Expr E Δ (STy.ret rs) :=
  ⟨.extCall target.erase fd signature value.erase args, AnnotatedExpr.Mode.node ambient (fun i =>
    match i with | 0 => target.mode | 1 => value.mode | _ => argsMode)⟩
/-- Complete resolved external-call action: target then value then converted
arguments, selector/encoding, original code guard, delegated call and return. -/
def externalAction {E : Source.Env} {Δ : Source.RCtx} {dn ps rs}
    (target : AnnotatedExpr.Expr E Δ (.contract dn)) (value : AnnotatedExpr.Expr E Δ (.int Source.IntTy.u256))
    (args : Source.RConvArgs E Δ ps) (argsMode : AnnotatedExpr.Mode) (fd : Source.Decl) (ambient : Bool)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.EM E Δ (Source.RVal E.layout (STy.ret rs)) :=
  Source.withLibraryCalldata known (STy.ret rs) (do
    let parent := {F with checked := ambient}
    let address ← match ← Source.getV (← target.eval G parent fuel plan known) with | .contract x => pure x
    let amount ← match ← Source.getV (← value.eval G parent fuel plan known) with | .int x _ => pure x
    let vs ← AnnotatedExpr.evalConvArgs G parent fuel argsMode args plan known
    let input := G.selector (Source.sigOf E.layout fd.name ps) ++ (← Source.encodeVals parent fuel false vs.toR)
    if (← Source.instanceAt G address).isNone && !G.hasCode (← Source.EM.st).events address then
      Source.EM.halt (.revert [])
    let (out, _) ← Source.EM.sub (Source.L0 E) (Source.callAddr G parent fuel address
      ⟨amount.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ input
      (fd.fnMut == some .view || fd.fnMut == some .pure) plan)
    Source.extReturn rs out)
/-- The shared builder exposes actual target/value expressions and the real
converted-argument helper; all complete mode suffixes are retained. -/
theorem externalAnnotated_slots {E : Source.Env} {Δ : Source.RCtx} {dn ps rs}
    (target : AnnotatedExpr.Expr E Δ (.contract dn)) (value : AnnotatedExpr.Expr E Δ (.int Source.IntTy.u256))
    (args : Source.RConvArgs E Δ ps) (argsMode : AnnotatedExpr.Mode) (fd : Source.Decl)
    (signature : fd.fnSig E = some (ps, rs)) (ambient : Bool) :
    let built := externalAnnotated target value args argsMode fd signature ambient
    built.at [0] = some ⟨.contract dn, target⟩ ∧ built.at [1] = some ⟨.int Source.IntTy.u256, value⟩ ∧
      (AnnotatedExpr.Term.expr built.erase).at [2] = some (.convArgs args) ∧ built.mode.child 2 = argsMode := by
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- Signature success rewrites only the actual selector parameters, preserving
complete EM state/failures at identical predecessor fuel and Source frame. -/
theorem externalAnnotated_eval {E : Source.Env} {Δ : Source.RCtx} {dn ps rs}
    (target : AnnotatedExpr.Expr E Δ (.contract dn)) (value : AnnotatedExpr.Expr E Δ (.int Source.IntTy.u256))
    (args : Source.RConvArgs E Δ ps) (argsMode : AnnotatedExpr.Mode) (fd : Source.Decl)
    (signature : fd.fnSig E = some (ps, rs)) (ambient : Bool)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (externalAnnotated target value args argsMode fd signature ambient).eval G F (fuel + 1) plan known =
      externalAction target value args argsMode fd ambient G F fuel plan known := by
  simp only [externalAnnotated, externalAction, AnnotatedExpr.Expr.eval, AnnotatedExpr.Expr.erase,
    AnnotatedExpr.evalE, AnnotatedExpr.Mode.node_root, AnnotatedExpr.Mode.child_node, signature]
  rfl

private theorem externalFit {dn name σs fd ps rs}
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
  have hp := Source.mem_of_filter_eq selected
  simp only [signature] at hp
  exact hp
/-- Registered ordinary external calls retain the generated zero value and
actual argument conversions; no receiver namespace or argument value is invented. -/
theorem orderNamed_claimed_external_infer_eval {funs f args es entry c name ts σs dn fd ps rs n}
    {dc : Typed Γ c (.contract dn)} {da : Source.TypedArgs Γ ts σs}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (.call (.member c name) (.positional ts)))
    (receiver : Typed.inferN n Γ c = some ⟨.contract dn, dc⟩)
    (arguments : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) (targetMode argsMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let target : AnnotatedExpr.Expr Γ.env Γ.tys (.contract dn) := ⟨dc.toR, targetMode⟩
    let value : AnnotatedExpr.Expr Γ.env Γ.tys (.int Source.IntTy.u256) :=
      (⟨.const (Source.Q.ofInt 0), fun _ => ambient⟩ : AnnotatedExpr.Expr Γ.env Γ.tys _).convert ambient
        (.inl (Source.zero_u256 _ _))
    let converted := Source.RArgs.convert ps da.toR (externalFit selected signature)
    let built := externalAnnotated target value converted argsMode fd signature ambient
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (.call (.member c name) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.member c name) (.positional ts)) =
        some ⟨STy.ret rs, .extCall dc da selected signature⟩ ∧
      built.erase = (Typed.extCall dc da selected signature).toR ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          externalAction target value converted argsMode fd ambient G F fuel plan known) := by
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  exact ⟨run.1, run.2, inferN_external receiver arguments selected signature, rfl,
    externalAnnotated_eval _ _ _ _ _ signature ambient⟩
/-- Value-option construction keeps the independently annotated value beneath
its real implicit conversion and retains the actual payable-only inference guard. -/
theorem orderNamed_claimed_externalValue_infer_eval {funs f args es entry c name v ts σs dn σ fd ps rs n}
    {dc : Typed Γ c (.contract dn)} {dv : Typed Γ v σ} {da : Source.TypedArgs Γ ts σs}
    (step : orderNamedStep funs (.call f args) = .ok (.call f args))
    (children : args.mapM (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.call f args))) = .ok es)
    (registered : R.lookup f = some entry)
    (spelled : entry.spell es = some (externalValueSpelling c name v ts))
    (receiver : Typed.inferN n Γ c = some ⟨.contract dn, dc⟩)
    (value : Typed.inferN n Γ v = some ⟨σ, dv⟩)
    (arguments : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (fit : σ.implicit Γ.isBase Γ.mapFree (.int Source.IntTy.u256) = true)
    (selected : Source.extOverloads Γ.env Γ.isBase Γ.mapFree dn name σs = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) (payable : fd.fnMut = some .payable)
    (targetMode valueMode argsMode : AnnotatedExpr.Mode) (ambient : Bool) :
    let target : AnnotatedExpr.Expr Γ.env Γ.tys (.contract dn) := ⟨dc.toR, targetMode⟩
    let amount := (⟨dv.toR, valueMode⟩ : AnnotatedExpr.Expr Γ.env Γ.tys σ).convert ambient (.inl fit)
    let converted := Source.RArgs.convert ps da.toR (externalFit selected signature)
    let built := externalAnnotated target amount converted argsMode fd signature ambient
    (.call f args : RawExpr).orderNamed funs = .ok (.call f es) ∧
      ExprX T R (.call f es) (externalValueSpelling c name v ts) ∧
      Typed.inferN (n + 1) Γ (externalValueSpelling c name v ts) =
        some ⟨STy.ret rs, .extCallValue dc dv fit da selected signature payable⟩ ∧
      built.erase = (Typed.extCallValue dc dv fit da selected signature payable).toR ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 1) plan known =
          externalAction target amount converted argsMode fd ambient G F fuel plan known) := by
  have run := orderNamed_claimed_call (T := T) step children registered spelled
  exact ⟨run.1, run.2, inferN_externalValue receiver value arguments fit selected signature payable, rfl,
    externalAnnotated_eval _ _ _ _ _ signature ambient⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
