import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Assign
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-! Source child inference for scalar initializers whose root is an assignment expression:
plain and copy assignment, compound assignment, the wrapping compounds of unchecked scope
(expanded by the producer to `a = a op b`) and prefix/suffix `++`/`--`, for
`Solidity.Goals.lowerLoopsCorrect`. The target enters only as the named lvalue equation
`target`, the right-hand side as `value` (wrapping operands: `left`, `right`), at the production
predecessor fuel `fuel root`; the parent step discharges them by induction. Nothing assumes the
root's own equation, inference completeness, faithfulness, decoding success or a correspondence.
Inference reads the target before the value; evaluation runs the value first (`eval_assign_order`). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Assignment

open Source (Syn STy Typed LVal)
open CallSpellExt

variable {T : Tables} {R : Registry} (C : Contract)

/-- The production predecessor fuel of a root: `Typed.infer` runs it at `nodes.length + 1`. -/
abbrev fuel (s : Syn .expr) : Nat := s.nodes.length

/-- The producer's expansion of a wrapping compound; target and left operand may be spelled
apart (`spelling_wrapping`), and `op.assignSyntax a b` is the case `a₂ = a`. -/
abbrev wrapped (op : WrapOp) (a a₂ b : Syn .expr) : Syn .expr := .assign .assign a (op.syntax a₂ b)

/-- The wrapped value is read at `fuel`; its two operands one unit lower. -/
abbrev operandFuel (op : WrapOp) (a a₂ b : Syn .expr) : Nat := fuel (wrapped op a a₂ b) - 1

/-- Canonical Source spelling of the four raw increment/decrement kinds. -/
def stepSyntax : IncDec → Syn .expr → Syn .expr
  | .preInc => .unaryPrefix .inc | .preDec => .unaryPrefix .dec
  | .postInc => .unarySuffix .inc | .postDec => .unarySuffix .dec

/-! ## Canonical spelling of the carrier -/

/-- A raw assignment is spelled `.assign .assign` over carrier spellings of target and value. -/
theorem spelling_assign {a b : RawExpr} {s : Syn .expr} (input : Input T R C (.assign a b) s) :
    ∃ sa sb, s = .assign .assign sa sb ∧ Nonempty (Input T R C a sa) ∧
      Nonempty (Input T R C b sb) := by
  cases input with
  | existing x => cases x with | assign ha hb => exact ⟨_, _, rfl, ⟨.existing ha⟩, ⟨.existing hb⟩⟩
  | assign ha hb => exact ⟨_, _, rfl, ⟨ha⟩, ⟨hb⟩⟩

/-- A raw compound assignment is spelled with the operator the frozen decoder selects. -/
theorem spelling_compound {op : BinOp} {a b : RawExpr} {s : Syn .expr}
    (input : Input T R C (.opAssign op a b) s) :
    ∃ f sa sb, Decode.assignOp op = some f ∧ s = .assign f sa sb ∧
      Nonempty (Input T R C a sa) ∧ Nonempty (Input T R C b sb) := by
  cases input with
  | existing x =>
    cases x with | opAssign h ha hb => exact ⟨_, _, _, h, rfl, ⟨.existing ha⟩, ⟨.existing hb⟩⟩
  | opAssign h ha hb => exact ⟨_, _, _, h, rfl, ⟨ha⟩, ⟨hb⟩⟩

/-- The original refusal: no carrier spells a wrapping operator as a compound assignment. -/
theorem spelling_compound_wrapping_refused (op : WrapOp) {a b : RawExpr} {s : Syn .expr}
    (input : Input T R C (.opAssign op.raw a b) s) : False := by
  obtain ⟨f, _, _, decoded, _⟩ := spelling_compound C input
  rw [wrapping_assign_decoder_refused] at decoded; cases decoded

/-- A binary value the ordinary decoder refuses is a wrapping operation at its tagged spelling. -/
theorem spelling_wrapped {o : BinOp} {a b : RawExpr} {s : Syn .expr}
    (undecoded : Decode.binop o = none) (input : Input T R C (.binop o a b) s) :
    ∃ (op : WrapOp) (sa sb : Syn .expr), o = op.raw ∧ s = op.syntax sa sb ∧ Nonempty (Input T R C a sa) ∧
      Nonempty (Input T R C b sb) := by
  cases input with
  | existing x => cases x with | binop h _ _ _ => rw [undecoded] at h; cases h
  | binary h _ _ => rw [undecoded] at h; cases h
  | wrapping op ha hb => exact ⟨op, _, _, rfl, rfl, ⟨ha⟩, ⟨hb⟩⟩

/-- The producer's expansion `a = a op b` of a wrapping compound keeps the tag in the value. -/
theorem spelling_wrapping (op : WrapOp) {a a₂ b : RawExpr} {s : Syn .expr}
    (input : Input T R C (.assign a (.binop op.raw a₂ b)) s) :
    ∃ sa sa₂ sb, s = wrapped op sa sa₂ sb ∧ Nonempty (Input T R C a sa) ∧
      Nonempty (Input T R C a₂ sa₂) ∧ Nonempty (Input T R C b sb) := by
  obtain ⟨sa, sv, rfl, ha, ⟨hv⟩⟩ := spelling_assign C input
  obtain ⟨op', sa₂, sb, raw, rfl, ha₂, hb⟩ := spelling_wrapped C (by cases op <;> rfl) hv
  have same : op' = op := by cases op <;> cases op' <;> first | rfl | cases raw
  exact ⟨sa, sa₂, sb, same ▸ rfl, ha, ha₂, hb⟩

/-- `++`/`--` in either position is spelled by `stepSyntax` over the target's spelling. -/
theorem spelling_step {k : IncDec} {a : RawExpr} {s : Syn .expr}
    (input : Input T R C (.incDec k a) s) :
    ∃ sa, s = stepSyntax k sa ∧ Nonempty (Input T R C a sa) := by
  cases input with
  | existing x => cases x <;> exact ⟨_, rfl, ⟨.existing ‹_›⟩⟩
  | preInc h | preDec h | postInc h | postDec h => exact ⟨_, rfl, ⟨h⟩⟩

/-! ## Root equations at the production fuel -/
section Infer
variable {Γ : Source.Ctx} {n : Nat} {a a₂ b : Syn .expr} {τ τa σ υ : STy}

/-- `a = b`: the value converts implicitly to the target type; the result has the target type. -/
theorem infer_assign {l : LVal Γ a τ} {d : Typed Γ b σ}
    (target : LVal.inferN (fuel (.assign .assign a b)) Γ a = some ⟨τ, l⟩)
    (value : Typed.inferN (fuel (.assign .assign a b)) Γ b = some ⟨σ, d⟩)
    (converts : σ.implicit Γ.isBase Γ.mapFree τ = true)
    (allowed : Γ.assignRefused τ a = false) :
    Typed.infer Γ (.assign .assign a b) = some ⟨τ, .assign l d converts allowed⟩ :=
  inferN_assign target value converts allowed

/-- `a = b` as a storage copy, reached only after implicit conversion fails. -/
theorem infer_assignCopy {l : LVal Γ a τ} {d : Typed Γ b σ}
    (target : LVal.inferN (fuel (.assign .assign a b)) Γ a = some ⟨τ, l⟩)
    (value : Typed.inferN (fuel (.assign .assign a b)) Γ b = some ⟨σ, d⟩)
    (converts : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (copies : σ.copiesTo τ = true) (stored : Γ.namesLocal a = false) :
    Typed.infer Γ (.assign .assign a b) = some ⟨τ, .assignCopy l d copies stored⟩ :=
  inferN_assignCopy target value converts copies stored

/-- `a op= b`: the operator's own fit check; the value keeps its unconverted type. -/
theorem infer_compound (op : Source.AssignOp) (compound : op ≠ .assign)
    {l : LVal Γ a τ} {d : Typed Γ b σ}
    (target : LVal.inferN (fuel (.assign op a b)) Γ a = some ⟨τ, l⟩)
    (value : Typed.inferN (fuel (.assign op a b)) Γ b = some ⟨σ, d⟩)
    (fits : op.fits Γ.isBase Γ.mapFree σ τ = true) :
    Typed.infer Γ (.assign op a b) = some ⟨τ, .compound l d fits⟩ :=
  inferN_compound op compound target value fits

/-- Unchecked `a += b`, `a -= b`, `a *= b`: the expanded value is inferred from the two operand
reads one fuel unit below the root's children, then converted to the target type. The value
derivation is the one `inferN_wrappingArithmetic` selects. -/
theorem infer_wrapping (op : WrapOp) (arithmetic : op ≠ .pow)
    {l : LVal Γ a τ} {da : Typed Γ a₂ τa} {db : Typed Γ b σ}
    (target : LVal.inferN (fuel (wrapped op a a₂ b)) Γ a = some ⟨τ, l⟩)
    (left : Typed.inferN (operandFuel op a a₂ b) Γ a₂ = some ⟨τa, da⟩)
    (right : Typed.inferN (operandFuel op a a₂ b) Γ b = some ⟨σ, db⟩)
    (constant : (op.syntax a₂ b).const = none)
    (common : STy.common? Γ.isBase Γ.mapFree τa σ = some υ) (numeric : υ.isNumeric = true)
    (converts : υ.implicit Γ.isBase Γ.mapFree τ = true)
    (allowed : Γ.assignRefused τ a = false) :
    ∃ d, Typed.infer Γ (wrapped op a a₂ b) = some ⟨τ, .assign l d converts allowed⟩ :=
  let ⟨d, value⟩ := inferN_wrappingArithmetic op arithmetic left right constant common numeric
  ⟨d, inferN_assign target value converts allowed⟩

/-- A wrapping value that folds to a constant keeps Source's constant-first branch. -/
theorem infer_wrapping_const (op : WrapOp) {q : Source.Q} {l : LVal Γ a τ}
    (target : LVal.inferN (fuel (wrapped op a a₂ b)) Γ a = some ⟨τ, l⟩)
    (constant : (op.syntax a₂ b).const = some q)
    (converts : (STy.rational q).implicit Γ.isBase Γ.mapFree τ = true)
    (allowed : Γ.assignRefused τ a = false) :
    ∃ d, Typed.infer Γ (wrapped op a a₂ b) = some ⟨τ, .assign l d converts allowed⟩ :=
  let ⟨d, value⟩ := inferN_wrappingConst (n := operandFuel op a a₂ b) op constant
  ⟨d, inferN_assign target value converts allowed⟩

/-- Unchecked power compound: integer base, amount exponent, not both constant. -/
theorem infer_wrapping_pow {l : LVal Γ a τ} {da : Typed Γ a₂ τa} {db : Typed Γ b σ}
    (target : LVal.inferN (fuel (wrapped .pow a a₂ b)) Γ a = some ⟨τ, l⟩)
    (left : Typed.inferN (operandFuel .pow a a₂ b) Γ a₂ = some ⟨τa, da⟩)
    (right : Typed.inferN (operandFuel .pow a a₂ b) Γ b = some ⟨σ, db⟩)
    (integer : τa.shiftTy.isInt = true) (amount : σ.isAmount = true)
    (both : (a₂.const.isSome && b.const.isSome) = false)
    (converts : τa.shiftTy.implicit Γ.isBase Γ.mapFree τ = true)
    (allowed : Γ.assignRefused τ a = false) :
    Typed.infer Γ (wrapped .pow a a₂ b) =
      some ⟨τ, .assign l (.exp rfl da db integer amount both) converts allowed⟩ :=
  inferN_assign target (inferN_powW left right integer amount both) converts allowed

/-- The derivation Source selects for each increment/decrement kind. -/
def stepTyped (k : IncDec) (l : LVal Γ a τ) (numeric : τ.isNumeric = true) :
    Typed Γ (stepSyntax k a) τ :=
  match k with
  | .preInc => .incDec (Or.inl rfl) l numeric
  | .preDec => .incDec (Or.inr rfl) l numeric
  | .postInc => .incDecSuffix l numeric
  | .postDec => .incDecSuffix l numeric

/-- `++a`, `--a`, `a++`, `a--`: a numeric lvalue at its own type. -/
theorem infer_step (k : IncDec) {l : LVal Γ a τ}
    (target : LVal.inferN (fuel (stepSyntax k a)) Γ a = some ⟨τ, l⟩)
    (numeric : τ.isNumeric = true) :
    Typed.infer Γ (stepSyntax k a) = some ⟨τ, stepTyped k l numeric⟩ := by
  cases k
  · exact inferN_preInc target numeric
  · exact inferN_preDec target numeric
  · exact inferN_suffix .inc target numeric
  · exact inferN_suffix .dec target numeric

/-! ### Refusals, at every fuel (so also at `fuel root`) -/

/-- A refused target refuses every assignment; the value is not consulted. -/
theorem inferN_target_refused (op : Source.AssignOp) (target : LVal.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.assign op a b) = none := by
  cases op <;> (show (LVal.inferN n Γ a >>= _) = _; rw [target]; rfl)

/-- A refused value refuses every assignment, whatever the target infers. -/
theorem inferN_value_refused (op : Source.AssignOp) {l : LVal Γ a τ}
    (target : LVal.inferN n Γ a = some ⟨τ, l⟩) (value : Typed.inferN n Γ b = none) :
    Typed.inferN (n + 1) Γ (.assign op a b) = none := by
  cases op <;> (show (LVal.inferN n Γ a >>= _) = _; simp [target, value])

/-- A convertible value is still refused when the target is a mapping not named by a local. -/
theorem inferN_assign_mapping_refused {l : LVal Γ a τ} {d : Typed Γ b σ}
    (target : LVal.inferN n Γ a = some ⟨τ, l⟩) (value : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (converts : σ.implicit Γ.isBase Γ.mapFree τ = true) (refused : Γ.assignRefused τ a = true) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [target, value, converts, refused]

/-- A value that neither converts nor copies into a non-local target is refused. -/
theorem inferN_assign_unconvertible {l : LVal Γ a τ} {d : Typed Γ b σ}
    (target : LVal.inferN n Γ a = some ⟨τ, l⟩) (value : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (converts : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (copy : (σ.copiesTo τ && !Γ.namesLocal a) = false) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none := by
  have refused : σ.copiesTo τ = false ∨ Γ.namesLocal a = true := by
    cases hc : σ.copiesTo τ <;> cases hn : Γ.namesLocal a <;> simp_all
  show (LVal.inferN n Γ a >>= _) = _
  rcases refused with h | h <;> simp [target, value, converts, h]

/-- A refused target refuses each increment/decrement. -/
theorem inferN_step_target_refused (k : IncDec) (target : LVal.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (stepSyntax k a) = none := by
  cases k <;> (show (LVal.inferN n Γ a >>= _) = _; rw [target]; rfl)

/-- A nonnumeric target refuses each increment/decrement. -/
theorem inferN_step_refused (k : IncDec) {l : LVal Γ a τ}
    (target : LVal.inferN n Γ a = some ⟨τ, l⟩) (numeric : τ.isNumeric = false) :
    Typed.inferN (n + 1) Γ (stepSyntax k a) = none := by
  cases k <;> first | exact inferN_suffix_refused _ target numeric |
    (show (LVal.inferN n Γ a >>= _) = _; simp [target, numeric])

end Infer

/-! ## Annotated evaluation: slots, modes, order and result -/
section Annotated
open AnnotatedExpr
variable {Γ : Source.Ctx} {a b : Syn .expr} {τ σ : STy}

/-- Plain assignment: the lvalue slot, the value under its inserted conversion, every child
mode, and value-before-location evaluation returning the written value at the target type. -/
theorem annotated_assign (l : LVal Γ a τ) (d : Typed Γ b σ)
    (converts : σ.implicit Γ.isBase Γ.mapFree τ = true) (allowed : Γ.assignRefused τ a = false)
    (ml mr : Mode) (ambient : Bool) :
    let lhs : LValue Γ.env Γ.tys τ := ⟨l.toR, ml⟩
    let rhs := (⟨d.toR, mr⟩ : Expr Γ.env Γ.tys σ).convert ambient (.inl converts)
    let built := Expr.assign ambient lhs rhs
    built.erase = (Typed.assign l d converts allowed).toR ∧ built.at [1] = some ⟨τ, rhs⟩ ∧
      built.mode [] = ambient ∧ built.mode [1] = ambient ∧
      (∀ path, built.mode (0 :: path) = ml path) ∧ (∀ path, built.mode (1 :: 0 :: path) = mr path) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (k : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (k + 1) plan known = Source.withLibraryCalldata known τ (do
          let v ← rhs.eval G F k plan known
          let loc ← lhs.eval G {F with checked := ambient} k plan known
          let x ← Source.getV v
          Source.writeLoc {F with checked := ambient} k loc x
          pure (.val x)) :=
  ⟨rfl, Expr.assign_rhs .., rfl, rfl, fun _ => rfl, fun _ => rfl, fun G F k plan known =>
    Expr.eval_assign G F k ambient _ _ plan known⟩

/-- Copy and compound assignment keep the unconverted value slot at its own type and every
child mode. No evaluation equation is restated here: `Expr.eval_assignCopy` and
`Expr.eval_compound` apply to exactly these nodes. -/
theorem annotated_value_slot (l : LVal Γ a τ) (d : Typed Γ b σ) (ml mr : Mode) (ambient : Bool) :
    let lhs : LValue Γ.env Γ.tys τ := ⟨l.toR, ml⟩
    let rhs : Expr Γ.env Γ.tys σ := ⟨d.toR, mr⟩
    (∀ (copies : σ.copiesTo τ = true) (stored : Γ.namesLocal a = false),
      let built := Expr.assignCopy ambient lhs rhs copies
      built.erase = (Typed.assignCopy l d copies stored).toR ∧ built.at [1] = some ⟨σ, rhs⟩ ∧
        built.mode [] = ambient ∧ (∀ path, built.mode (0 :: path) = ml path) ∧
        ∀ path, built.mode (1 :: path) = mr path) ∧
    ∀ (op : Source.AssignOp) (fits : op.fits Γ.isBase Γ.mapFree σ τ = true),
      let built := Expr.compound op ambient lhs rhs fits
      built.erase = (Typed.compound l d fits).toR ∧ built.at [1] = some ⟨σ, rhs⟩ ∧
        built.mode [] = ambient ∧ (∀ path, built.mode (0 :: path) = ml path) ∧
        ∀ path, built.mode (1 :: path) = mr path :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- Increment/decrement: one lvalue slot; both positions write the new value, the prefix
forms return it and the suffix forms return the old one. -/
theorem annotated_step (k : IncDec) (l : LVal Γ a τ) (numeric : τ.isNumeric = true)
    (ml : Mode) (ambient : Bool) :
    let lhs : LValue Γ.env Γ.tys τ := ⟨l.toR, ml⟩
    let inc := k == .preInc || k == .postInc
    let built := Expr.incDec inc k.isPre ambient lhs
    built.erase = (stepTyped k l numeric).toR ∧ built.mode [] = ambient ∧
      (∀ path, built.mode (0 :: path) = ml path) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (n + 1) plan known = Source.withLibraryCalldata known τ (do
          let loc ← lhs.eval G {F with checked := ambient} n plan known
          let old ← Source.readLoc {F with checked := ambient} loc
          let new ← Source.EM.lift (Source.incDecVal ambient inc old)
          Source.writeLoc {F with checked := ambient} n loc new
          pure (.val (if k.isPre then new else old))) := by
  cases k <;> exact ⟨rfl, rfl, fun _ => rfl, fun G F n plan known =>
    Expr.eval_incDec G F n _ _ ambient _ plan known⟩

end Annotated

/-! ## Actual producer runs -/

/-- What a successful capture run fixes on its own: memo, exact outcome and context. -/
def Captured [FreshNames] (e : RawExpr) (locals : ECtx) (next : Nat) (memo : CallMemo)
    (out : SProg C × RawExpr) (locals' : ECtx) (next' : Nat) (memo' : CallMemo) : Prop :=
  memo' = memo ∧ Capture.Outcome C e locals next out locals' next' ∧
    Capture.ContextOutcome C e locals next out locals' next'

/-- A captured raw assignment: the run fixes the producer outcome; independently of the run,
the carrier fixes the spelling and the child equations the root equation. -/
theorem capture_assign [FreshNames] (S : Source.Ctx) (L : List (String × STy))
    {a b : RawExpr} {s : Syn .expr} (input : Input T R C (.assign a b) s)
    {scope locals next memo out locals' next' memo'}
    (run : captureExpr C (.assign a b) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Captured C (.assign a b) locals next memo out locals' next' memo' ∧
      ∃ sa sb, s = .assign .assign sa sb ∧ Nonempty (Input T R C a sa) ∧
        Nonempty (Input T R C b sb) ∧
        ∀ {τ σ} {l : LVal (S.at L) sa τ} {d : Typed (S.at L) sb σ},
          LVal.inferN (fuel (.assign .assign sa sb)) (S.at L) sa = some ⟨τ, l⟩ →
          Typed.inferN (fuel (.assign .assign sa sb)) (S.at L) sb = some ⟨σ, d⟩ →
          (converts : σ.implicit S.isBase S.mapFree τ = true) →
          (allowed : (S.at L).assignRefused τ sa = false) →
          Typed.infer (S.at L) (.assign .assign sa sb) = some ⟨τ, .assign l d converts allowed⟩ :=
  let ⟨sa, sb, eq, ha, hb⟩ := spelling_assign C input
  ⟨Capture.captureExpr_success C _ scope locals next memo out locals' next' memo' run,
    sa, sb, eq, ha, hb, fun target value converts allowed =>
      infer_assign target value converts allowed⟩

/-- A captured increment/decrement, likewise; the equation does not depend on the run. -/
theorem capture_step [FreshNames] (S : Source.Ctx) (L : List (String × STy))
    {k : IncDec} {a : RawExpr} {s : Syn .expr} (input : Input T R C (.incDec k a) s)
    {scope locals next memo out locals' next' memo'}
    (run : captureExpr C (.incDec k a) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Captured C (.incDec k a) locals next memo out locals' next' memo' ∧
      ∃ sa, s = stepSyntax k sa ∧ Nonempty (Input T R C a sa) ∧
        ∀ {τ} {l : LVal (S.at L) sa τ},
          LVal.inferN (fuel (stepSyntax k sa)) (S.at L) sa = some ⟨τ, l⟩ →
          (numeric : τ.isNumeric = true) →
          Typed.infer (S.at L) (stepSyntax k sa) = some ⟨τ, stepTyped k l numeric⟩ :=
  let ⟨sa, eq, ha⟩ := spelling_step C input
  ⟨Capture.captureExpr_success C _ scope locals next memo out locals' next' memo' run,
    sa, eq, ha, fun target numeric => infer_step k target numeric⟩

/-- Actual hoisting of a compound initializer: the residual is the effect-free target after
exactly the statement callback, and the original root is inferred from its child equations
with the operator's fit check; a failed fit is the original refusal. Wrapping operators have
no such carrier (`spelling_compound_wrapping_refused`): master's `wrapping_producer_infers`
covers their production. -/
theorem hoist_compound [FreshNames] (S : Source.Ctx) (L : List (String × STy))
    (rc : ElabRec C) {e l r : RawExpr} {op : BinOp} {s : Syn .expr}
    (folded : e.foldConst = .ok (.opAssign op l r)) (input : Input T R C (.opAssign op l r) s)
    {scope st st' memo memo'} {out : SProg C × RawExpr}
    (run : hoistWith C rc e scope st memo = .ok ((out, st'), memo')) :
    l.hasIncDec = false ∧ out.2 = l ∧
      rc.elabStmtsP [.opAssign op l r] scope st memo = .ok ((out.1, st'), memo') ∧
      ∃ f sa sb, Decode.assignOp op = some f ∧ f ≠ .assign ∧ s = .assign f sa sb ∧
        Nonempty (Input T R C l sa) ∧ Nonempty (Input T R C r sb) ∧
        ∀ {τ σ} {lv : LVal (S.at L) sa τ} {d : Typed (S.at L) sb σ},
          LVal.inferN (fuel (.assign f sa sb)) (S.at L) sa = some ⟨τ, lv⟩ →
          Typed.inferN (fuel (.assign f sa sb)) (S.at L) sb = some ⟨σ, d⟩ →
          (∀ fits : f.fits S.isBase S.mapFree σ τ = true,
            Typed.infer (S.at L) (.assign f sa sb) = some ⟨τ, .compound lv d fits⟩) ∧
          (f.fits S.isBase S.mapFree σ τ = false →
            Typed.infer (S.at L) (.assign f sa sb) = none) := by
  obtain ⟨pure, residual, stmt⟩ := (compound_run C rc e l r op folded scope st st' memo memo' out).mp run
  obtain ⟨f, sa, sb, decoded, eq, hl, hr⟩ := spelling_compound C input
  have compound : f ≠ .assign := by rintro rfl; cases op <;> cases decoded
  exact ⟨pure, residual, stmt, f, sa, sb, decoded, compound, eq, hl, hr, fun target value =>
    ⟨fun fits => infer_compound f compound target value fits,
      fun fits => inferN_compound_refused f compound target value fits⟩⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Assignment
