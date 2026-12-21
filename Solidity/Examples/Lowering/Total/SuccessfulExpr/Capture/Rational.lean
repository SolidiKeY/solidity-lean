import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Fragment

/-! Rational capture boundaries and actual Source initializer conversion checks. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture

open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source

private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
/-- Observe the actual capture's residual expression, local types and counter. -/
private def result (e : RawExpr) (locals : ECtx) :
    Except String (RawExpr × ECtx × Nat) :=
  ((captureExpr C e).runFrom { funs := [] } (locals, 1)).map fun (out, locals, n) =>
    (out.2, locals, n)

/-- `uint8 se1 = 255` reaches the actual rational initializer conversion. -/
theorem rational_uint8_boundary : ∃ d, StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.lit (.num (.dec 255 0 0))))) = some ⟨[("se1", .int IntTy.u8)], d⟩ := by
  exact infer_rational_decl S [] "se1" IntTy.u8 (Q.ofInt 255) rfl (by decide)

/-- `uint8 se1 = 256` exceeds the accepted range. -/
example : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.lit (.num (.dec 256 0 0))))) = none :=
  infer_rational_decl_refused S [] "se1" IntTy.u8 (Q.ofInt 256) rfl (by decide)

/-- `uint8 se1 = 0.5` fails integrality despite lying between the bounds. -/
example : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.lit (.num (.dec 5 1 0))))) = none :=
  infer_rational_decl_refused S [] "se1" IntTy.u8 (NumLit.dec 5 1 0).value rfl (by decide)

/-- `uint8 se1 = -1` fails the unsigned lower bound. -/
example : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.unaryPrefix .neg (.lit (.num (.dec 1 0 0)))))) = none :=
  infer_rational_decl_refused S [] "se1" IntTy.u8 (Q.ofInt (-1)) rfl (by decide)

/-- An oversized literal still passes through capture and receives its exact
rational Source type, but cannot initialize the uint256 capture type. -/
theorem oversized_literal_passthrough (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    captureExpr C (.num (2 ^ 256)) { funs := [] } ([], 1) {} =
      .ok ((([], .num (2 ^ 256)), ([], 1)), {}) ∧
    (∃ d : Typed S (num (2 ^ 256)) (.rational (Q.ofInt (2 ^ 256 : Nat))),
      Typed.infer S (num (2 ^ 256)) = some ⟨_, d⟩) ∧
    StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some (num (2 ^ 256)))) = none := by
  have h := capture_num_source C (2 ^ 256) { funs := [] } [] 1 {} S [] T R
  refine ⟨h.1, h.2.2, ?_⟩
  exact infer_rational_decl_refused S [] "se1" IntTy.u256
    (Q.ofInt (2 ^ 256 : Nat)) rfl (by decide)

/-- A negative literal passes through capture with its rational type, while
an unsigned declaration refuses it. No signed-range assumption limits passthrough. -/
theorem negative_literal_passthrough (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    captureExpr C (.unop .neg (.num 1)) { funs := [] } ([], 1) {} =
      .ok ((([], .unop .neg (.num 1)), ([], 1)), {}) ∧
    (∃ d : Typed S (.unaryPrefix .neg (num 1)) (.rational (Q.ofInt (-1))),
      Typed.infer S (.unaryPrefix .neg (num 1)) = some ⟨_, d⟩) ∧
    StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some (.unaryPrefix .neg (num 1)))) = none := by
  have h := capture_neg_num_source C 1 { funs := [] } [] 1 {} S [] T R
  exact ⟨h.1, h.2.2, infer_rational_decl_refused S [] "se1" IntTy.u256
    (Q.ofInt (-1)) rfl (by decide)⟩

private def rationalSum : RawExpr := .binop .add (.num 1) (.num 2)
private def rationalSumSyntax : Syn .expr := .addSub .add (num 1) (num 2)

private theorem rational_sum_synth : synth C (ECtx.toNCtx []) rationalSum =
    .ok (.val .uint (.simple (.lit 3 rfl))) := by
  simp only [rationalSum, synth]
  rfl

/-- `1 + 2` is captured rather than passed through: allocation preserves the
exact uint256 width, empty metadata, fresh name, counter and memo. -/
theorem rational_sum_run : captureExpr C rationalSum { funs := [] } ([], 1) {} =
    .ok ((([.of (ECtx.toNCtx []) (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.lit 3 rfl))))], .name "se1"),
      ([("se1", .val .uint 256 [])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift, rational_sum_synth]
  simp only [rationalSum, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
    pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]
  rfl

/-- `uint256 se1 = 1 + 2` connects the successful producer to actual rational
child inference, conversion, declaration inference and the captured identifier. -/
theorem rational_sum_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context [("se1", .val .uint 256 [])] [("se1", .int IntTy.u256)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some rationalSumSyntax)) = some ⟨[("se1", .int IntTy.u256)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", .int IntTy.u256)]) (.ident "se1") =
      some ⟨.int IntTy.u256, d⟩ := by
  have ho := (captureExpr_success C rationalSum { funs := [] } [] 1 {} _ _ 2 {}
    rational_sum_run).2.1
  have hb := scalar_conversion_context_outcome C (.integer IntTy.u256) S []
    (T := T) (R := R) (σ := .rational (Q.ofInt 3))
    (d := .const rfl rfl rfl)
    ⟨.binop (op := .add) rfl (.num 1) (.num 2) rfl, rfl⟩ rfl
    (t := .val .uint (.simple (.lit 3 rfl))) rational_sum_synth rfl rfl rfl .nil ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, decl, ident⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at ctx decl ident
    exact ⟨ctx, decl, ident⟩

private def halfSyntax : Syn .expr := .mulDivMod .div (num 1) (num 2)
private def halfQ : Q := ⟨1, 2, by decide⟩

/-- Fractional arithmetic is refused before allocation; Source retains its
rational value, but also refuses conversion to the integer capture type. -/
theorem fractional_capture_refused :
    captureExpr C (.binop .div (.num 1) (.num 2)) { funs := [] } ([], 1) {} =
      .error "a non-integral rational constant" ∧
    (∃ d : Typed S halfSyntax (.rational halfQ),
      Typed.infer S halfSyntax = some ⟨_, d⟩) ∧
    StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "se1")
        (.some halfSyntax)) = none := by
  refine ⟨?_, ⟨.const rfl rfl rfl, rfl⟩, ?_⟩
  · simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
      StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
      MonadLift.monadLift, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, synth]
    rfl
  · exact infer_rational_decl_refused S [] "se1" IntTy.u256 halfQ rfl (by decide)

private def signed256 : IntTy := ⟨true, 256, by decide⟩

private def rationalDifference : RawExpr := .binop .sub (.num 1) (.num 2)
private def rationalDifferenceSyntax : Syn .expr := .addSub .sub (num 1) (num 2)

private theorem rational_difference_synth : synth C (ECtx.toNCtx []) rationalDifference =
    .ok (.val .int (.simple (.lit (-1) rfl))) := by
  simp only [rationalDifference, synth]
  rfl

/-- `1 - 2` is captured rather than passed through: allocation preserves the
exact int256 width, empty metadata, fresh name, counter and memo. -/
theorem rational_difference_run : captureExpr C rationalDifference { funs := [] } ([], 1) {} =
    .ok ((([.of (ECtx.toNCtx []) (.declLocal .int (.fresh "se" 1)
      (some (.simple (.lit (-1) rfl))))], .name "se1"),
      ([("se1", .val .int 256 [])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift, rational_difference_synth]
  simp only [rationalDifference, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
    pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]
  rfl

/-- `int256 se1 = 1 - 2` connects the successful producer to actual rational
child inference, conversion, declaration inference and the captured identifier. -/
theorem rational_difference_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    Context [("se1", .val .int 256 [])] [("se1", .int signed256)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) []
      (.declVar (.varDecl (.elem (.int true 256 (by decide))) none "se1")
        (.some rationalDifferenceSyntax)) = some ⟨[("se1", .int signed256)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", .int signed256)]) (.ident "se1") =
      some ⟨.int signed256, d⟩ := by
  have ho := (captureExpr_success C rationalDifference { funs := [] } [] 1 {} _ _ 2 {}
    rational_difference_run).2.1
  have hb := scalar_conversion_context_outcome C (.integer signed256) S []
    (T := T) (R := R) (σ := .rational (Q.ofInt (-1)))
    (d := .const rfl rfl rfl)
    ⟨.binop (op := .sub) rfl (.num 1) (.num 2) rfl, rfl⟩ rfl
    (t := .val .int (.simple (.lit (-1) rfl))) rational_difference_synth rfl rfl rfl .nil ho
  rcases hb with ⟨empty, _⟩ | ⟨x, hx, _, _, ctx, decl, ident⟩
  · cases empty
  · have name : toString x = "se1" := RawExpr.name.inj hx.symm
    rw [name] at ctx decl ident
    exact ⟨ctx, decl, ident⟩

example (T : Tables) : (Typed.infer S rationalDifferenceSyntax).isSome = true := by
  obtain ⟨s, spelling, result⟩ :=
    (capture_rational_source C S T rationalDifference (an := -1) (ad := 1)
      rfl rational_difference_run).2.2.2
  have canonical : T.expr rationalDifference = some rationalDifferenceSyntax := rfl
  cases Option.some.inj (spelling.symm.trans canonical)
  rcases result with ⟨q, _, d, inferred⟩ | refused
  · rw [inferred]; rfl
  · have accepted : (Typed.infer S rationalDifferenceSyntax).isSome = true := rfl
    rw [refused] at accepted
    cases accepted

/-- The generic theorem discharges actual producer and child obligations for `1 + 2`. -/
example (T : Tables) : RationalDeclResult S [] "se1" IntTy.u256 rationalSumSyntax ∧
    RetainedContext [("se1", .val .uint 256 [])] [("se1", .int IntTy.u256)] := by
  obtain ⟨a, spelling, _, branch⟩ :=
    (capture_rational_correspondence C S [] T rationalSum (an := 3) (ad := 1)
      rfl rational_sum_run).2.2.2
  have canonical : T.expr rationalSum = some rationalSumSyntax := rfl
  cases Option.some.inj (spelling.symm.trans canonical)
  rcases branch with ⟨impossible, _, _⟩ | ⟨signed, _, bindings, _, _, ctx, _, decl⟩
  · cases impossible
  · cases signed
    · exact ⟨decl, ctx .nil⟩
    · cases bindings

/-- Signed fresh capture consumes the same general correspondence, without a child premise. -/
example (T : Tables) : RationalDeclResult S [] "se1" signed256 rationalDifferenceSyntax ∧
    RetainedContext [("se1", .val .int 256 [])] [("se1", .int signed256)] := by
  obtain ⟨a, spelling, _, branch⟩ :=
    (capture_rational_correspondence C S [] T rationalDifference (an := -1) (ad := 1)
      rfl rational_difference_run).2.2.2
  have canonical : T.expr rationalDifference = some rationalDifferenceSyntax := rfl
  cases Option.some.inj (spelling.symm.trans canonical)
  rcases branch with ⟨impossible, _, _⟩ | ⟨signed, _, bindings, _, _, ctx, _, decl⟩
  · cases impossible
  · cases signed
    · cases bindings
    · exact ⟨decl, ctx .nil⟩

-- Positive value does not imply unsigned synthesis: nested negation retains int256.
#guard match result (.unop .neg (.unop .neg (.num 1))) [] with
  | .ok (.name "se1", [("se1", .val .int 256 [])], 2) => true
  | _ => false
-- The producer can capture this int256 expression while Source refuses its initializer.
#guard match result (.unop .neg (.unop .neg (.num (2^255)))) [] with
  | .ok (.name "se1", [("se1", .val .int 256 [])], 2) => true
  | _ => false
#guard (StmtD.inferSimple S (k := .body) []
  (.declVar (.varDecl (.elem (.int true 256 (by decide))) none "se1")
    (.some (.unaryPrefix .neg (.unaryPrefix .neg (num (2^255))))))).isNone
-- Bounded Source intermediates may refuse an expression whose final raw value is zero.
#guard match result (.binop .sub (.binop .add (.num (2^4097)) (.num 0)) (.num (2^4097))) [] with
  | .ok (.name "se1", [("se1", .val .uint 256 [])], 2) => true
  | _ => false
#guard (Typed.infer S (.addSub .sub (.addSub .add (num (2^4097)) (num 0)) (num (2^4097)))).isNone


/-! Evaluation of captured rational initializers: an exact quotient, and the
nested-negation boundary where the captured value reverts. -/
section RationalValue
open Solidity.Correctness.Lowering.Total.ArithmeticInference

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

/-- `int256 x = -5`: the literal is kept as written, and wherever the consumer synthesizes it
the value is `-5` in every state (`capture_rational_kept`). -/
theorem neg_five_kept (Γ : NCtx) (t : TExpr C Γ.ctx) (p : PrimTy) (v : Val C Γ.ctx p)
    (hs : synth C Γ (.unop .neg (.num 5)) = .ok t) (hv : t.toVal? = some ⟨p, v⟩) :
    DenotesInt C v (-5) := by
  have run : captureExpr C (.unop .neg (.num 5)) { funs := [] } ([], 1) {} =
      .ok ((([], .unop .neg (.num 5)), ([], 1)), {}) := by
    simp only [captureExpr, RawExpr.isLit, Bool.true_or, ↓reduceIte]; rfl
  exact ((capture_rational_kept C (.unop .neg (.num 5)) (an := -5) (ad := 1) rfl rfl
    run).2.2.2.2 Γ t p v hs hv).2.2

/-- `enum E { A, B }`: `E.B` is captured into a fresh `uint` slot (`capture_enum_member`: the
slot's value is `1` in every state); a member that `E` lacks is refused. -/
private def CE : Contract := { vars := [], enums := [("E", ["A", "B"])] }
private def enumRun (m : String) : Except String (RawExpr × List String × Nat) :=
  ((captureExpr CE (.field (.name "E") m)).runFrom { funs := [] } ([], 1)).map
    fun (out, locals, n) => (out.2, locals.map Prod.fst, n)
#guard match enumRun "B" with | .ok (.name "se1", ["se1"], 2) => true | _ => false
#guard (enumLit? CE (ECtx.toNCtx []) (.name "E") "B") == some 1
#guard match enumRun "C" with | .error _ => true | _ => false
-- `type(E).min` and `type(E).max` (the macro's `type(min)`, `type(max)`) are positions 0 and 1.
#guard (enumLit? CE (ECtx.toNCtx []) (.name "E") "type(min)") == some 0
#guard (enumLit? CE (ECtx.toNCtx []) (.name "E") "type(max)") == some 1
#guard match enumRun "type(max)" with | .ok (.name "se1", ["se1"], 2) => true | _ => false
-- A local `E` shadows the enum: no position.
#guard (enumLit? CE (ECtx.toNCtx [("E", .val .uint 256 [])]) (.name "E") "B") == none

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

end RationalValue

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
