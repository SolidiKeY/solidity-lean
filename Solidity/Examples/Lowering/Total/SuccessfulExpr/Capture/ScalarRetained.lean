import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Deep bool and uint8 captures retain nonempty, noncanonical rows without scalar marker admission. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRetained
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("unused", 7), ("unused", 9)]
private def ec (p : PrimTy) (bits : Nat) : ECtx :=
  [("pad", .val .bool 256 []), ("a", .val p bits rows)]
private def source (τ : STy) : List (String × STy) := [("pad", .bool), ("a", τ)]
private def after (p : PrimTy) (bits : Nat) : ECtx := ("se1", .val p bits rows) :: ec p bits
private def u8 : STy := .int ⟨false, 8, by decide⟩

/-- `bool pad; T a; T se1 = a;` captures the actual deeper scalar and preserves both unused rows. -/
theorem actual_capture (p : PrimTy) (bits : Nat) :
    captureExpr C (.name "a") { funs := [] } (ec p bits, 1) {} =
      .ok ((([.of (ec p bits).toNCtx (.declLocal p (.fresh "se" 1)
        (some (.simple (.local (.there .here)))))], .name "se1"), (after p bits, 2)), {}) := by
  have selected : synth C (ec p bits).toNCtx (.name "a") =
      .ok (.val p (.simple (.local (.there .here)))) := by cases p <;> rw [synth] <;> rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [show Var.ofName "a" = .user "a" from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false, pure_bind]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, selected, TExpr.toVal?]
  rfl

/-- Actual `se1 = a` capture transports the supplied retained scalar interpretation. -/
private theorem transport (p : PrimTy) (bits : Nat) (τ : STy)
    (binding : RetainedBinding (.val p bits rows) τ) :
    RetainedContext (after p bits) (("se1", τ) :: source τ) ∧
      ∃ d, Typed.infer (S.at (("se1", τ) :: source τ)) (.ident "se1") = some ⟨τ, d⟩ := by
  have context : RetainedContext (ec p bits) (source τ) :=
    .cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) (.cons _ binding .nil)
  obtain ⟨σ, raw, _, _, outcome⟩ := capture_scalar_name_retained C S (ec p bits)
    (source τ) context "a" p bits rows rfl rfl (actual_capture p bits)
  have same : τ = σ := Option.some.inj raw
  cases same
  rcases outcome with ⟨bad, _⟩ | ⟨v, _, _, _, _, _, retained, inferred⟩
  · cases bad
  · exact ⟨retained, inferred⟩

/-- `bool a` admits both unrelated retained rows through actual erasure observations. -/
private theorem boolean_binding : RetainedBinding (.val .bool 256 rows) .bool := by
  have witness : ErasedWitness C S .memory (.named "bool") .bool [] (.elem .bool) .bool :=
    .existing (.atom .boolean .boolean (scalar_atom_elab C .boolean .boolean rfl))
  exact .scalar C S witness (by decide)

/-- `uint8 a` admits unrelated retained rows while its explicit width supplies the eight-bit observation. -/
private theorem uint8_binding : RetainedBinding (.val .uint 8 rows) u8 := by
  have witness : ErasedWitness C S .memory (.named "uint8") .uint [("", 8)]
      (.elem (.int false 8 (by decide))) u8 :=
    .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
      (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
  exact .scalar C S witness (by decide)

/-- `bool se1 = a` preserves nonempty retained metadata and derives the new Source identifier. -/
theorem boolean_context : RetainedContext (after .bool 256) (("se1", .bool) :: source .bool) ∧
    ∃ d, Typed.infer (S.at (("se1", .bool) :: source .bool)) (.ident "se1") = some ⟨.bool, d⟩ :=
  transport .bool 256 .bool boolean_binding

/-- `uint8 se1 = a` preserves nonempty retained metadata and derives the new Source identifier. -/
theorem uint8_context : RetainedContext (after .uint 8) (("se1", u8) :: source u8) ∧
    ∃ d, Typed.infer (S.at (("se1", u8) :: source u8)) (.ident "se1") = some ⟨u8, d⟩ :=
  transport .uint 8 u8 uint8_binding
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRetained
