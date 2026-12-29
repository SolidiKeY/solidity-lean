import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSelection
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Reference

/-! Kernel controls for actual capture branch selection and interval endpoints. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NameSelection
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

private def C : Contract := { vars := [] }
private def ec : ECtx := [("se01", .val .uint 8 [])]

/-- Boolean passthrough preserves arbitrary locals and a nonzero counter. -/
example : captureExpr C (.bool true) { funs := [] } (ec, 7) {} =
    .ok ((([], .bool true), (ec, 7)), {}) := capture_bool_eq C true _ _ _ _

/-- Numeric syntax bypasses synthesis even outside a machine word's range. -/
example : captureExpr C (.num (2^300)) { funs := [] } (ec, 7) {} =
    .ok ((([], .num (2^300)), (ec, 7)), {}) :=
  capture_literal_eq C _ rfl _ _ _ _

private def canonicalEc : ECtx := [("se1", .val .uint 8 [])]

private def keepsCanonical (sc : ElabScope) : Prop :=
  captureExpr C (.name "se1") sc (canonicalEc, 7) {} =
    .ok ((([], .name "se1"), (canonicalEc, 7)), {})

/-- The upper endpoint, a name below the lower endpoint, and an empty interval all pass
through. Mutable membership compares spellings, so marking `se01` leaves `se1` alone. -/
example : keepsCanonical { funs := [], inlined := [(0, 1)] } ∧
    keepsCanonical { funs := [], inlined := [(2, 4)] } ∧
    keepsCanonical { funs := [], inlined := [(1, 1)] } ∧
    keepsCanonical { funs := [], mutableFreshNames := ["se01"] } := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact capture_fresh_name_kept C "se1" "se" 1 _ _ _ _ rfl rfl

private def capturedSe7 {K : Contract} (locals : ECtx)
    (value : Val K locals.toNCtx.ctx .uint) :
    Except String (((SProg K × RawExpr) × (ECtx × Nat)) × CallMemo) :=
  let decl := SStmt.of locals.toNCtx (.declLocal .uint (.fresh "se" 7) (some value))
  .ok ((([decl], .name "se7"), (("se7", .val .uint 8 []) :: locals, 8)), {})

private theorem capturedCanonical (K : Contract) (sc : ElabScope)
    (guarded : ((K.rootType "se1").isSome || sc.mutableFreshNames.contains "se1" ||
      sc.inlined.any (fun r => decide (r.1 ≤ 1) && decide (1 < r.2))) = true)
    (child : synth K canonicalEc.toNCtx (.name "se1") =
      .ok (.val .uint (.simple (.local .here))))
    (fresh : checkFresh K canonicalEc "se7" = .ok ()) :
    captureExpr K (.name "se1") sc (canonicalEc, 7) {} =
        capturedSe7 canonicalEc (.simple (.local .here)) :=
  (capture_guarded_scalar_eq K "se1" "se" 1 sc canonicalEc 7 {} .uint
    (.simple (.local .here)) rfl guarded child).trans (by rw [show
      checkFresh K canonicalEc (toString (Var.fresh "se" 7)) = .ok () from fresh]; rfl)

/-- The inclusive lower endpoint forces scalar allocation with complete state threading. -/
example := capturedCanonical C { funs := [], inlined := [(1, 2)] }
  rfl (by rw [synth]; rfl) rfl

/-- Exact raw mutable membership also forces the canonical scalar to be captured. -/
example := capturedCanonical C { funs := [], mutableFreshNames := ["se1"] }
  rfl (by rw [synth]; rfl) rfl

/-- A root of the same spelling triggers capture of the canonical local that shadows it. -/
example := capturedCanonical { vars := [("se1", .prim .uint)] } { funs := [] }
  rfl (by rw [synth]; rfl) rfl

-- Reduce the ordinary-name branch up to the actual synthesis call.
local macro "expose_padded_synthesis" : tactic => `(tactic|
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, RawExpr.isLit, Bool.false_or,
    Bool.false_eq_true, show Var.ofName "se01" = .user "se01" from rfl, ↓reduceIte,
    ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
    ElabM.lift, StateT.lift, Except.bind, Except.pure])

private theorem padded_capture (sc : ElabScope) :
    captureExpr C (.name "se01") sc (ec, 7) {} =
      capturedSe7 ec (.simple (.local .here)) := by
  expose_padded_synthesis
  rw [synth]
  rfl

/-- The padded name is ordinary and gets captured with no generated-name guard. -/
example : Var.ofName "se01" = .user "se01" ∧
    captureExpr C (.name "se01") { funs := [] } (ec, 7) {} =
      capturedSe7 ec (.simple (.local .here)) :=
  ⟨rfl, padded_capture _⟩

/-- The ordinary scalar local shadows a primitive root of the same spelling. -/
example : let D : Contract := { vars := [("se01", .prim .uint)] }
    captureExpr D (.name "se01") { funs := [] } (ec, 7) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 7)
      (some (.simple (.local .here))))], .name "se7"),
      (("se7", .val .uint 8 []) :: ec, 8)), {}) := by
  dsimp only
  expose_padded_synthesis
  rw [synth]
  rfl

/-- A generated-name collision is a real refusal, not successful counter advancement. -/
example : let locals : ECtx := ("se7", .val .bool 256 []) :: ec
    captureExpr C (.name "se01")
      { funs := [], mutableFreshNames := ["se01"] } (locals, 7) {} =
      .error "se7 is already declared, or names a state variable" := by
  dsimp only
  expose_padded_synthesis
  rw [synth]
  rfl

/-- The ordinary storage-reference name remains a reference after synthesis. -/
example : let locals : ECtx := [("sp01", .alias (.array .uint) [])]
    captureExpr C (.name "sp01")
      { funs := [], mutableFreshNames := ["sp01"] } (locals, 7) {} =
      .ok ((([], .name "sp01"), (locals, 7)), {}) :=
  capture_alias_head C "sp01" (.array .uint) [] [] _ 7 {}

private def rootC : Contract := { vars := [("se01", .prim .uint)] }

/-- An unshadowed primitive root is loaded and recaptured, not restricted to a local value. -/
example : captureExpr rootC (.name "se01") { funs := [] } ([], 7) {} =
    .ok ((([.of [] (.declLocal .uint (.fresh "se" 7)
      (some (.read (.root "se01" rfl))))], .name "se7"),
      ([("se7", .val .uint 256 [])], 8)), {}) := by
  expose_padded_synthesis
  rw [synth]
  rfl

/-- The state corollary classifies the computed capture and its generated spelling. -/
example : Var.ofName "se7" = .fresh "se" 7 ∧
    Outcome C (.name "se01") ec 7
      ([.of ec.toNCtx (.declLocal .uint (.fresh "se" 7)
        (some (.simple (.local .here))))], .name "se7")
      (("se7", .val .uint 8 []) :: ec) 8 := by
  have result := captureExpr_success C (.name "se01")
    { funs := [], mutableFreshNames := ["se01"] } ec 7 {} _ _ _ {} (padded_capture _)
  exact ⟨rfl, result.2.1⟩

/-- Allocation preserves arbitrary memo while advancing the concrete counter once. -/
example (memo : CallMemo) : freshCapture "se" { funs := [] } (ec, 7) memo =
    .ok ((Var.fresh "se" 7, (ec, 8)), memo) :=
  freshCapture_state_eq "se" _ ec 7 memo

/-- The missing ordinary name is refused in a mutable-name scope. -/
example : captureExpr C (.name "se01")
    { funs := [], mutableFreshNames := ["se01"] } ([], 7) {} =
    .error "unknown name se01" := by
  expose_padded_synthesis
  rw [synth]
  rfl

/-- Guarding the missing canonical spelling makes its synthesis failure observable. -/
example : captureExpr C (.name "se1")
    { funs := [], mutableFreshNames := ["se1"] } ([], 7) {} =
    .error "unknown name se1" :=
  capture_guarded_error_eq C "se1" "se" 1 _ [] 7 {} _ rfl rfl
    (by rw [synth]; rfl)

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NameSelection
