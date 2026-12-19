import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.RationalValue

/-! Evaluation of captured rational initializers: an exact quotient, and the
nested-negation boundary where the captured value reverts. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.RationalValue

open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Solidity.Correctness.Lowering.Total.ArithmeticInference
open Source

private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }

/-- `(7 - 10) / 3`: the raw fraction is `-3 / 3`. -/
private def quotient : RawExpr := .binop .div (.binop .sub (.num 7) (.num 10)) (.num 3)

private theorem quotient_run : captureExpr C quotient { funs := [] } ([], 1) {} =
    .ok ((([.of (ECtx.toNCtx []) (.declLocal .int (.fresh "se" 1)
      (some (.simple (.lit (-1) rfl))))], .name "se1"),
      ([("se1", .val .int 256 [])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get, pure,
    liftM, monadLift, MonadLift.monadLift]
  simp only [quotient, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
    pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]
  rfl

/-- `int256 se1 = (7 - 10) / 3`: the actual capture declares `se1` with an
initializer that is `-1` in every state, and the Source rational of the same
spelling has numerator `-1` times its denominator, when Source infers it. -/
theorem quotient_initializer (T : Tables) :
    DenotesInt C (Γ := (ECtx.toNCtx []).ctx) (p := .int) (.simple (.lit (-1) rfl)) (-1) ∧
    ∃ s, T.expr quotient = some s ∧
      ((∃ q, fold quotient = some q ∧ q.num = -1 * (q.den : Int) ∧
          ∃ d : Typed S s (.rational q), Typed.infer S s = some ⟨_, d⟩) ∨
        Typed.infer S s = none) := by
  rcases capture_rational_initializer C S T quotient (an := -3) (ad := 3) rfl quotient_run with
    ⟨out, _⟩ | ⟨p, v, out, _, _, _, leaf, rest⟩
  · cases congrArg Prod.snd out
  · simp only [List.cons.injEq, Prod.mk.injEq] at out
    obtain ⟨⟨declared, _⟩, _⟩ := out
    cases declared
    exact ⟨leaf trivial, rest⟩

/-- `2²⁵⁵`, written as a numeral. -/
private def N : Nat := 57896044618658097711785492504343953926634992332820282019728792003956564819968

/-- `-(-(-N))`: three nested negations of `2²⁵⁵`. -/
private def tripleNeg : RawExpr := .unop .neg (.unop .neg (.unop .neg (.num N)))

private def innerLit : Val C (ECtx.toNCtx []).ctx .int := .simple (.lit (-(N : Int)) (by decide))

private theorem triple_neg_synth : synth C (ECtx.toNCtx []) tripleNeg =
    .ok (.val .int (.unop .neg rfl rfl (.unop .neg rfl rfl innerLit))) := by
  simp only [tripleNeg, synth]
  rfl

/-- The raw rational is `-2²⁵⁵`, inside the `int256` range, but synthesis
negates `-2²⁵⁵` at runtime first, so the value reverts in every state.
`rational_synth_denotes` therefore keeps the revert alternative for a negated
compound; only numerals, negated numerals and folded binary operations are exact.
This is a synthesis-level boundary: it does not show that a Source program
reaches this capture. -/
theorem triple_neg_reverts :
    tripleNeg.constRat? = some (-(N : Int), 1) ∧ PrimTy.int.inRange (-(N : Int)) = true ∧
    ∃ t v, synth C (ECtx.toNCtx []) tripleNeg = .ok t ∧ t.toVal? = some ⟨.int, v⟩ ∧
      ∀ σ, Val.evalT σ v = .error .revert :=
  ⟨by decide, by decide, _, _, triple_neg_synth, rfl, fun _ => rfl⟩

/-- A fractional quotient has no integer value: synthesis refuses it, so no
captured initializer exists. -/
example : (synth C (ECtx.toNCtx []) (.binop .div (.num 1) (.num 2))).toOption = none := by
  simp only [synth]
  rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.RationalValue
