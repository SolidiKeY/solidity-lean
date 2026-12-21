import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Actual `uint16` name captures keep the Source verdict of `T z = x` on both branches:
widening, same width, sign change and narrowing. Source verdicts are read in the capture context. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarConversion
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def int (signed : Bool) (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256 := by decide) : ScalarKind :=
  .integer ⟨signed, bits, valid⟩
private def u16 : STy := (int false 16).ty
/-- `bool pad; uint16 n;` with the initializer spelled `n`. -/
private def ec (n : String) : ECtx := [("pad", .val .bool 256 []), (n, .val .uint 16 [])]
private def source (n : String) : List (String × STy) := [("pad", .bool), (n, u16)]
private def after : ECtx := ("se1", .val .uint 16 []) :: ec "x"
private def decl (k : ScalarKind) (a : String) : Syn .simple :=
  .declVar (.varDecl (.elem k.elem) none "z") (.some (.ident a))
private theorem context (n : String) : RetainedContext (ec n) (source n) :=
  .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
    (.cons _ (.existing (.scalar (.ofKind (int false 16) [] rfl))) .nil)

/-- Fresh branch: `uint16 se1 = x` captures the user local at its exact unsigned 16-bit width. -/
theorem fresh_capture : captureExpr C (.name "x") { funs := [] } (ec "x", 1) {} =
    .ok ((([.of (ec "x").toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local (.there .here)))))], .name "se1"), (after, 2)), {}) := by
  have selected : synth C (ec "x").toNCtx (.name "x") =
      .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [show Var.ofName "x" = .user "x" from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, selected, TExpr.toVal?]
  rfl

/-- Passthrough branch: the unguarded capture name `se7` is kept with both state layers. -/
theorem kept_capture : captureExpr C (.name "se7") { funs := [] } (ec "se7", 9) {} =
    .ok ((([], .name "se7"), (ec "se7", 9)), {}) :=
  capture_fresh_name_kept C "se7" "se" 7 _ _ _ _ rfl rfl

/-- Fresh branch at every declared kind: the capture slot is the initializer's own `uint16`. -/
theorem fresh (k : ScalarKind) :
    ScalarInitializerConversion C k S (source "x") "x" "z" u16 .uint 16 []
      (ec "x") 1 ([.of (ec "x").toNCtx (.declLocal .uint (.fresh "se" 1)
        (some (.simple (.local (.there .here)))))], .name "se1") after 2 := by
  obtain ⟨σ, lookup, _, _, _, result⟩ := capture_scalar_initializer_conversion C k S
    (ec "x") (source "x") (context "x") "x" "z" .uint 16 [] rfl rfl fresh_capture
  cases Option.some.inj lookup
  exact result

/-- Passthrough branch at every declared kind: nothing is allocated. -/
theorem kept (k : ScalarKind) :
    ScalarInitializerConversion C k S (source "se7") "se7" "z" u16 .uint 16 []
      (ec "se7") 9 ([], .name "se7") (ec "se7") 9 := by
  obtain ⟨σ, lookup, _, _, _, result⟩ := capture_scalar_initializer_conversion C k S
    (ec "se7") (source "se7") (context "se7") "se7" "z" .uint 16 [] rfl rfl kept_capture
  cases Option.some.inj lookup
  exact result

/-- The fresh disjunct of an actual fresh run: exact slot, context extension and verdict. -/
private theorem fresh_after (k : ScalarKind) :
    RetainedContext after (("se1", u16) :: source "x") ∧
    (∃ d, Typed.infer (S.at (("se1", u16) :: source "x")) (.ident "se1") = some ⟨u16, d⟩) ∧
    (∃ sd, StmtD.inferSimple S (k := .body) (source "x")
      (.declVar (.varDecl (.elem (int false 16).elem) none "se1") (.some (.ident "x"))) =
        some ⟨("se1", u16) :: source "x", sd⟩) ∧
    ScalarDeclResult k S (("se1", u16) :: source "x") "z" (.ident "se1")
      (u16.implicit S.isBase S.mapFree k.ty) := by
  rcases (fresh k).2 with ⟨bad, _⟩ |
    ⟨_, _, _, _, _, _, _, retained, ident, exact, verdict⟩
  · cases bad
  · exact ⟨retained, ident, exact (int false 16) rfl, verdict⟩

/-- Widening `uint32 z = x`: accepted unchanged, kept and over the actual capture `se1`. -/
theorem widening :
    (∃ sd, StmtD.inferSimple S (k := .body) (source "x") (decl (int false 32) "x") =
      some ⟨("z", (int false 32).ty) :: source "x", sd⟩) ∧
    (∃ sd, StmtD.inferSimple S (k := .body) (source "se7") (decl (int false 32) "se7") =
      some ⟨("z", (int false 32).ty) :: source "se7", sd⟩) ∧
    ∃ sd, StmtD.inferSimple S (k := .body) (("se1", u16) :: source "x")
      (decl (int false 32) "se1") =
        some ⟨("z", (int false 32).ty) :: ("se1", u16) :: source "x", sd⟩ :=
  ⟨(fresh _).1.accepted, (kept _).1.accepted,
    (fresh_after _).2.2.2.accepted⟩

/-- Same width `uint16 z = x`: accepted on both branches. -/
theorem same_width :
    (∃ sd, StmtD.inferSimple S (k := .body) (source "se7") (decl (int false 16) "se7") =
      some ⟨("z", u16) :: source "se7", sd⟩) ∧
    ∃ sd, StmtD.inferSimple S (k := .body) (("se1", u16) :: source "x")
      (decl (int false 16) "se1") = some ⟨("z", u16) :: ("se1", u16) :: source "x", sd⟩ :=
  ⟨(kept _).1.accepted, (fresh_after _).2.2.2.accepted⟩

/-- Unsigned to wider signed `int32 z = x`: accepted on both branches. -/
theorem unsigned_to_wider_signed :
    (∃ sd, StmtD.inferSimple S (k := .body) (source "se7") (decl (int true 32) "se7") =
      some ⟨("z", (int true 32).ty) :: source "se7", sd⟩) ∧
    ∃ sd, StmtD.inferSimple S (k := .body) (("se1", u16) :: source "x")
      (decl (int true 32) "se1") =
        some ⟨("z", (int true 32).ty) :: ("se1", u16) :: source "x", sd⟩ :=
  ⟨(kept _).1.accepted, (fresh_after _).2.2.2.accepted⟩

/-- Unsigned to same-width signed `int16 z = x`: refused on both branches. -/
theorem unsigned_to_signed_refused :
    StmtD.inferSimple S (k := .body) (source "se7") (decl (int true 16) "se7") = none ∧
    StmtD.inferSimple S (k := .body) (("se1", u16) :: source "x")
      (decl (int true 16) "se1") = none :=
  ⟨(kept _).1.refused, (fresh_after _).2.2.2.refused⟩

/-- Narrowing `uint8 z = x`: refused unchanged and on both branches. -/
theorem narrowing_refused :
    StmtD.inferSimple S (k := .body) (source "x") (decl (int false 8) "x") = none ∧
    StmtD.inferSimple S (k := .body) (source "se7") (decl (int false 8) "se7") = none ∧
    StmtD.inferSimple S (k := .body) (("se1", u16) :: source "x")
      (decl (int false 8) "se1") = none :=
  ⟨(fresh _).1.refused, (kept _).1.refused,
    (fresh_after _).2.2.2.refused⟩

/-- The refusal boundary from the actual Source refusal alone: `uint8 z = se1` is refused. -/
theorem narrowing_boundary :
    StmtD.inferSimple S (k := .body) (("se1", u16) :: source "x")
      (decl (int false 8) "se1") = none := by
  rcases ((fresh (int false 8)).refused C narrowing_refused.1).2 with bad | ⟨_, none⟩
  · cases bad
  · exact none

/-- The acceptance boundary from the actual Source acceptance alone. -/
theorem widening_boundary : ∃ sd, StmtD.inferSimple S (k := .body)
    (("se1", u16) :: source "x") (decl (int false 32) "se1") =
      some ⟨("z", (int false 32).ty) :: ("se1", u16) :: source "x", sd⟩ := by
  obtain ⟨sd, unchanged⟩ := widening.1
  rcases ((fresh (int false 32)).accepted C unchanged).2.2 with bad | ⟨_, inferred⟩
  · cases bad
  · exact inferred

/-- Exact width and signedness: any slot read at `uint16` is an unsigned 16-bit primitive. -/
theorem exact_slot {p : PrimTy} {bits : Nat} {rows : List (String × Nat)}
    (binding : RetainedBinding (.val p bits rows) u16) : p = .uint ∧ bits = 16 :=
  binding.int_exact

/-- Exactness beyond integers: a `bytes4` slot is 32 unsigned bits, a `bool` slot a 256-bit bool. -/
theorem exact_bytes_bool {p : PrimTy} {bits : Nat} {rows : List (String × Nat)} :
    (RetainedBinding (.val p bits rows) (ScalarKind.bytes 4 (by decide)).ty →
      p = .uint ∧ bits = 32) ∧
    (RetainedBinding (.val p bits rows) ScalarKind.boolean.ty → p = .bool ∧ bits = 256) :=
  ⟨RetainedBinding.kind_exact _, RetainedBinding.kind_exact _⟩

/-- The widened `uint32` and the signed `int16` are not readings of the captured `se1` slot:
Source accepts `uint32 z = se1`, but the capture itself corresponds only at `uint16`. -/
theorem slot_not_converted :
    ¬ RetainedBinding (.val .uint 16 []) (int false 32).ty ∧
    ¬ RetainedBinding (.val .uint 16 []) (int true 16).ty := by
  constructor <;> intro reading <;> have slot := reading.int_exact
  · cases slot.2
  · cases slot.1
/-- `uint16 a` whose slot keeps unrelated nonempty rows (`#kept`, a nested width row) is still
retained at `uint16` (`ScalarKind.retainedBinding_plain`). -/
example : RetainedBinding (.val .uint 16 [("#kept", 3), ("[]", 8)]) u16 :=
  (int false 16).retainedBinding_plain C (.inr ⟨_, rfl⟩) (S := S)
    (.existing (.atom (.integer false 16 (by decide)) (.integer false 16 (by decide)) (by
      change elabTyW C (.named "uint16") = .ok (.uint, [("", 16)])
      have narrow : narrowTy? "uint16" = some (.uint, 16) := by
        rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk "uint16".data]
        rfl
      simp only [elabTyW, valueRows?, narrow]
      rfl)))
    _ (by decide) (by decide)
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarConversion
