import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Rational
import Solidity.Semantics.Run
import Solidity.Source.Value

/-! A boundary control for rational capture initializer execution. -/
namespace Solidity.Examples.Lowering.Total.CaptureRationalExecution
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source

private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def signed256 : IntTy := ⟨true, 256, by decide⟩

/-- `-(-(-(2**255)))`: rational folding yields the signed minimum. -/
def tripleNeg : RawExpr := .unop .neg (.unop .neg (.unop .neg (.num (2^255))))
private def sourceTriple : Syn .expr :=
  .unaryPrefix .neg (.unaryPrefix .neg (.unaryPrefix .neg (.lit (.num (.dec (2^255) 0 0)))))

/-- The Source expression is the spelling of this exact producer input. -/
theorem tripleNeg_spelling (T : Solidity.Correctness.Lowering.Total.Decode.Tables) :
    T.expr tripleNeg = some sourceTriple := by
  rfl

/-- The selected initializer retains two checked negations of the signed minimum. -/
def initializer : Solidity.Val C (ECtx.toNCtx []).ctx .int :=
  .unop .neg rfl rfl (.unop .neg rfl rfl
    (.simple (.lit (-(2^255 : Int)) (by decide))))

private theorem synthesized : synth C (ECtx.toNCtx []) tripleNeg =
    .ok (.val .int initializer) := by
  simp only [tripleNeg, synth]
  rfl

/-- Actual capture of `-(-(-(2**255)))` allocates this exact int256 initializer. -/
theorem tripleNeg_capture : captureExpr C tripleNeg { funs := [] } ([], 1) {} =
    .ok ((([.of (ECtx.toNCtx []) (.declLocal .int (.fresh "se" 1)
      (some initializer))], .name "se1"),
      ([("se1", .val .int 256 [])], 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift, synthesized]
  simp only [tripleNeg, RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false,
    pure, bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]
  rfl

/-- Source accepts `int256 se1 = -(-(-(2**255)))`, including conversion. -/
theorem tripleNeg_source_decl : ∃ d, StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.elem (.int true 256 (by decide))) none "se1")
      (.some sourceTriple)) = some ⟨[("se1", .int signed256)], d⟩ := by
  exact infer_rational_decl S [] "se1" signed256 (Q.ofInt (-(2^255 : Int)))
    rfl (by decide)

/-- The actual initializer of `-(-(-(2**255)))` reverts at its inner checked negation. -/
theorem tripleNeg_initializer_reverts (σ : Solidity.State C (ECtx.toNCtx []).ctx) :
    initializer.evalT σ = .error .revert := by
  rfl

/-- The raw producer recognizes the same integral rational result. -/
theorem tripleNeg_raw : tripleNeg.constRat? = some (-(2^255 : Int), 1) := by
  rfl

/-- Source's actual rational-to-integer value conversion succeeds at the signed minimum. -/
theorem tripleNeg_source_conversion (D : Source.Layout) :
    Source.constVal (D := D) (Q.ofInt (-(2^255 : Int))) (.int signed256) =
      .ok (.int (-(2^255 : Int)) (by decide)) := by
  rfl

#print axioms tripleNeg_capture
#print axioms tripleNeg_source_decl
#print axioms tripleNeg_initializer_reverts
#print axioms tripleNeg_source_conversion
#print axioms tripleNeg_raw
#print axioms tripleNeg_spelling
end Solidity.Examples.Lowering.Total.CaptureRationalExecution
