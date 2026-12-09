import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-! Source child inference for scalar initializers whose root is a conditional
`c ? a : b`, for `Solidity.Goals.lowerLoopsCorrect`. The test and both branches
enter only as the named local child equations `test`, `yes` and `no` at the
production predecessor fuel `(Syn.cond sc sa sb).nodes.length`; the parent step
discharges them by induction. Nothing assumes the root's own equation, inference
completeness, faithfulness, decoding success or a correspondence. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Conditional

open Source (Syn STy Typed)
open CallSpellExt

variable {T : Tables} {R : Registry} (C : Contract)

/-- The production predecessor fuel of a conditional initializer: `Typed.infer`
runs the root at `nodes.length + 1`. -/
abbrev fuel (sc sa sb : Syn .expr) : Nat := (Syn.cond sc sa sb : Syn .expr).nodes.length

/-- Every carrier spelling of a raw ternary is the canonical `.cond` of carrier
spellings of its three children, in structural order. -/
theorem spelling {c a b : RawExpr} {s : Syn .expr} (input : Input T R C (.ternary c a b) s) :
    ∃ sc sa sb, s = .cond sc sa sb ∧ Nonempty (Input T R C c sc) ∧
      Nonempty (Input T R C a sa) ∧ Nonempty (Input T R C b sb) := by
  cases input with
  | existing x =>
    cases x with
    | ternary hc ha hb => exact ⟨_, _, _, rfl, ⟨.existing hc⟩, ⟨.existing ha⟩, ⟨.existing hb⟩⟩
  | ternary hc ha hb => exact ⟨_, _, _, rfl, ⟨hc⟩, ⟨ha⟩, ⟨hb⟩⟩

section Infer
variable {Γ : Source.Ctx} {n : Nat} {sc sa sb : Syn .expr} {τa τb τ σ : STy}

/-- The one-step root equation: a boolean test and the common type of both
mobile branch types. Literal and rational branches enter through `STy.mobile`. -/
theorem inferN_cond {dc : Typed Γ sc .bool} {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (test : Typed.inferN n Γ sc = some ⟨.bool, dc⟩)
    (yes : Typed.inferN n Γ sa = some ⟨τa, da⟩)
    (no : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = some τ) :
    Typed.inferN (n + 1) Γ (.cond sc sa sb) = some ⟨τ, .cond dc da db common⟩ := by
  show (Typed.inferN n Γ sc >>= _) = _
  rw [test]
  show (Typed.inferN n Γ sa >>= _) = _
  rw [yes]
  show (Typed.inferN n Γ sb >>= _) = _
  simp only [no, Option.bind_eq_bind, Option.bind_some]
  split <;> rename_i h <;> have he := h.symm.trans common <;> cases he <;> rfl

/-- A test whose inference fails refuses the root; neither branch is consulted. -/
theorem inferN_cond_test_refused (test : Typed.inferN n Γ sc = none) :
    Typed.inferN (n + 1) Γ (.cond sc sa sb) = none := by
  show (Typed.inferN n Γ sc >>= _) = _
  rw [test]; rfl

/-- A non-boolean test is refused, whatever both branches infer. -/
theorem inferN_cond_nonbool {dc : Typed Γ sc σ}
    (test : Typed.inferN n Γ sc = some ⟨σ, dc⟩) (nonbool : σ ≠ .bool) :
    Typed.inferN (n + 1) Γ (.cond sc sa sb) = none := by
  show (Typed.inferN n Γ sc >>= _) = _
  rw [test]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i h; cases h; exact absurd rfl nonbool
  · rfl

/-- A refused first branch refuses the root. -/
theorem inferN_cond_yes_refused {dc : Typed Γ sc .bool}
    (test : Typed.inferN n Γ sc = some ⟨.bool, dc⟩) (yes : Typed.inferN n Γ sa = none) :
    Typed.inferN (n + 1) Γ (.cond sc sa sb) = none := by
  show (Typed.inferN n Γ sc >>= _) = _
  rw [test]
  show (Typed.inferN n Γ sa >>= _) = _
  rw [yes]; rfl

/-- A refused second branch refuses the root. -/
theorem inferN_cond_no_refused {dc : Typed Γ sc .bool} {da : Typed Γ sa τa}
    (test : Typed.inferN n Γ sc = some ⟨.bool, dc⟩)
    (yes : Typed.inferN n Γ sa = some ⟨τa, da⟩) (no : Typed.inferN n Γ sb = none) :
    Typed.inferN (n + 1) Γ (.cond sc sa sb) = none := by
  show (Typed.inferN n Γ sc >>= _) = _
  rw [test]
  show (Typed.inferN n Γ sa >>= _) = _
  rw [yes]
  show (Typed.inferN n Γ sb >>= _) = _
  rw [no]; rfl

/-- Branches whose mobile types have no common type are refused. -/
theorem inferN_cond_no_common {dc : Typed Γ sc .bool} {da : Typed Γ sa τa}
    {db : Typed Γ sb τb}
    (test : Typed.inferN n Γ sc = some ⟨.bool, dc⟩)
    (yes : Typed.inferN n Γ sa = some ⟨τa, da⟩)
    (no : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = none) :
    Typed.inferN (n + 1) Γ (.cond sc sa sb) = none := by
  show (Typed.inferN n Γ sc >>= _) = _
  rw [test]
  show (Typed.inferN n Γ sa >>= _) = _
  rw [yes]
  show (Typed.inferN n Γ sb >>= _) = _
  simp only [no, Option.bind_eq_bind, Option.bind_some]
  split <;> rename_i h <;> simp_all

/-- The production equation: `Typed.infer` of the conditional at the child fuel. -/
theorem infer_cond {dc : Typed Γ sc .bool} {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (test : Typed.inferN (fuel sc sa sb) Γ sc = some ⟨.bool, dc⟩)
    (yes : Typed.inferN (fuel sc sa sb) Γ sa = some ⟨τa, da⟩)
    (no : Typed.inferN (fuel sc sa sb) Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = some τ) :
    Typed.infer Γ (.cond sc sa sb) = some ⟨τ, .cond dc da db common⟩ :=
  inferN_cond test yes no common

end Infer

/-- Annotated conditional evaluation keeps the boolean test, both converted
branches and every child mode; only the selected branch runs, at the predecessor
fuel. The conversions take the ambient mode; each child's own subtree is retained. -/
theorem annotated_cond {Γ : Source.Ctx} {sc sa sb : Syn .expr} {τa τb τ : STy}
    (dc : Typed Γ sc .bool) (da : Typed Γ sa τa) (db : Typed Γ sb τb)
    (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = some τ)
    (mc ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let test : AnnotatedExpr.Expr Γ.env Γ.tys .bool := ⟨dc.toR, mc⟩
    let left := ((⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      Source.mobile_conv).convert ambient (Source.common?_left common)
    let right := ((⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      Source.mobile_conv).convert ambient (Source.common?_right common)
    let built := AnnotatedExpr.Expr.conditional ambient test left right
    built.erase = (Typed.cond dc da db common).toR ∧
      built.at [0] = some ⟨.bool, test⟩ ∧ built.at [1] = some ⟨τ, left⟩ ∧
      built.at [2] = some ⟨τ, right⟩ ∧ built.mode [] = ambient ∧
      (∀ path, built.mode (0 :: path) = mc path) ∧
      (∀ path, built.mode (1 :: 0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (2 :: 0 :: 0 :: path) = mb path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (k : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (k + 1) plan known = Source.withLibraryCalldata known τ (do
          match ← Source.getV (← test.eval G F k plan known) with
          | .bool true => left.eval G F k plan known
          | _ => right.eval G F k plan known)) :=
  by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro G F k plan known
  rw [AnnotatedExpr.Expr.eval_conditional]
  congr 1; congr 1; funext x; congr 1; funext v
  cases v <;> try rfl
  rename_i v; cases v <;> rfl

/-- A successful capture of a raw conditional initializer: the actual producer
outcome and its canonical `.cond` spelling. At the production fuel, Source derives
the root from the named child equations; a refused test, branch or common type
refuses the root. -/
theorem capture_cond [FreshNames] (S : Source.Ctx) (L : List (String × STy))
    {c a b : RawExpr} {s : Syn .expr} (input : Input T R C (.ternary c a b) s)
    {scope : ElabScope} {locals : ECtx} {next : Nat} {memo : CallMemo}
    {out : SProg C × RawExpr} {locals' : ECtx} {next' : Nat} {memo' : CallMemo}
    (run : captureExpr C (.ternary c a b) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ Capture.Outcome C (.ternary c a b) locals next out locals' next' ∧
      Capture.ContextOutcome C (.ternary c a b) locals next out locals' next' ∧
      ∃ sc sa sb, s = .cond sc sa sb ∧ Nonempty (Input T R C c sc) ∧
        Nonempty (Input T R C a sa) ∧ Nonempty (Input T R C b sb) ∧
        ∀ {τa τb τ} {dc : Typed (S.at L) sc .bool} {da : Typed (S.at L) sa τa}
          {db : Typed (S.at L) sb τb},
          Typed.inferN (fuel sc sa sb) (S.at L) sc = some ⟨.bool, dc⟩ →
          Typed.inferN (fuel sc sa sb) (S.at L) sa = some ⟨τa, da⟩ →
          Typed.inferN (fuel sc sa sb) (S.at L) sb = some ⟨τb, db⟩ →
          (common : STy.common? S.isBase S.mapFree τa.mobile τb.mobile = some τ) →
          Typed.infer (S.at L) (.cond sc sa sb) = some ⟨τ, .cond dc da db common⟩ := by
  obtain ⟨hm, outcome, context⟩ :=
    Capture.captureExpr_success C (.ternary c a b) scope locals next memo out locals' next' memo' run
  obtain ⟨sc, sa, sb, eq, hc, ha, hb⟩ := spelling C input
  exact ⟨hm, outcome, context, sc, sa, sb, eq, hc, ha, hb,
    fun test yes no common => infer_cond test yes no common⟩

/-- The initialized Source declaration retains the declared-type conversion check:
it succeeds exactly through `implicit`, and is refused otherwise. -/
theorem decl_cond (S : Source.Ctx) (L : List (String × STy)) (x : String)
    {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc}
    {sc sa sb : Syn .expr} {τa τb τ ρ : STy} {dc : Typed (S.at L) sc .bool}
    {da : Typed (S.at L) sa τa} {db : Typed (S.at L) sb τb}
    (ht : t.ty S.env S.scope (l.getD .memory) = some ρ)
    (hl : Source.locOK ρ l true = true)
    (test : Typed.inferN (fuel sc sa sb) (S.at L) sc = some ⟨.bool, dc⟩)
    (yes : Typed.inferN (fuel sc sa sb) (S.at L) sa = some ⟨τa, da⟩)
    (no : Typed.inferN (fuel sc sa sb) (S.at L) sb = some ⟨τb, db⟩)
    (common : STy.common? S.isBase S.mapFree τa.mobile τb.mobile = some τ) :
    (∀ hi : τ.implicit S.isBase S.mapFree ρ = true,
      Source.StmtD.inferSimple S (k := k) L (.declVar (.varDecl t l x) (.some (.cond sc sa sb))) =
        some ⟨(x, ρ) :: L, .declInit ht hl (.cond dc da db common) hi⟩) ∧
    (τ.implicit S.isBase S.mapFree ρ = false →
      Source.StmtD.inferSimple S (k := k) L
        (.declVar (.varDecl t l x) (.some (.cond sc sa sb))) = none) :=
  ⟨fun hi => Capture.infer_declInit S L x ht hl (infer_cond test yes no common) hi,
    fun hi => Capture.infer_declInit_conversion_refused S L x ht hl
      (infer_cond test yes no common) hi⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Conditional
