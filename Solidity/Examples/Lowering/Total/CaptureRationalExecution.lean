import Solidity.Syntax.Elab.Values
import Solidity.Source.Infer
import Solidity.Semantics.Run
import Solidity.Source.Value

/-! A boundary control for rational capture initializer execution. -/
namespace Solidity.Examples.Lowering.Total.CaptureRationalExecution
open Source

private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def signed256 : IntTy := ⟨true, 256, by decide⟩

private abbrev boundary : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819968

private theorem boundary_eq : boundary = 2 ^ 255 := by decide +kernel

/-- `-(-(-(2**255)))`: rational folding yields the signed minimum. -/
def tripleNeg : RawExpr := .unop .neg (.unop .neg (.unop .neg (.num boundary)))
private def sourceTriple : Syn .expr :=
  .unaryPrefix .neg (.unaryPrefix .neg (.unaryPrefix .neg (.lit (.num (.dec boundary 0 0)))))

/-- The selected initializer retains two checked negations of the signed minimum. -/
def initializer : Solidity.Val C (ECtx.toNCtx []).ctx .int :=
  .unop .neg rfl rfl (.unop .neg rfl rfl
    (.simple (.lit (-(boundary : Int)) (by decide))))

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
  exact ⟨_, rfl⟩

/-- The actual initializer of `-(-(-(2**255)))` reverts at its inner checked negation. -/
theorem tripleNeg_initializer_reverts (σ : Solidity.State C (ECtx.toNCtx []).ctx) :
    initializer.evalT σ = .error .revert := by
  rfl

/-- The refusal occurs in the concrete initial state, so the state quantifier is inhabited. -/
theorem tripleNeg_initial_state :
    initializer.evalT (Solidity.State.init C) = .error .revert :=
  tripleNeg_initializer_reverts _

/-- The raw producer recognizes the same integral rational result. -/
theorem tripleNeg_raw : tripleNeg.constRat? = some (-(boundary : Int), 1) := by
  rfl

/-- The actual Source expression folds to the rational consumed by value conversion. -/
theorem tripleNeg_source_constant :
    sourceTriple.const = some (Q.ofInt (-(boundary : Int))) := by
  rfl

/-- Source's actual rational-to-integer value conversion succeeds at the signed minimum. -/
theorem tripleNeg_source_conversion (D : Source.Layout) :
    Source.constVal (D := D) (Q.ofInt (-(boundary : Int))) (.int signed256) =
      .ok (.int (-(boundary : Int)) (by decide)) := by
  rfl

#print axioms tripleNeg_capture
#print axioms tripleNeg_source_decl
#print axioms tripleNeg_initializer_reverts
#print axioms tripleNeg_initial_state
#print axioms tripleNeg_source_constant
#print axioms tripleNeg_source_conversion
#print axioms tripleNeg_raw
end Solidity.Examples.Lowering.Total.CaptureRationalExecution
