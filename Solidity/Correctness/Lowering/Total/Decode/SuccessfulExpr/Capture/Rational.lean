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

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
