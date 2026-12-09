import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Source child inference for scalar initializers rooted in a value prefix operator:
arithmetic negation, logical not or bitwise not, for `Solidity.Goals.lowerLoopsCorrect`.
The operand enters only as the named local equation `child`, the operand's own production
equation `Typed.infer Γ a`, which runs at the root's predecessor fuel; the parent step
discharges it by induction. Nothing assumes the root's own equation, inference completeness,
faithfulness, decoding success or a correspondence. Constant-folded roots (`constant` fails)
stay with the parent's constant-folding case; increment, decrement and `delete` are not
value prefix operators here. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Unary

open Source (Syn STy Typed)
open CallSpellExt

/-- The producer's value prefix operators and their canonical Source spelling. -/
def prefixOp : Solidity.UnOp → Option Source.PrefixOp
  | .neg => some .neg | .not => some .not | .bnot => some .bitNot | _ => none

/-- The Source prefix operators covered here. -/
def Value : Source.PrefixOp → Prop
  | .neg | .not | .bitNot => True
  | _ => False

theorem prefixOp_value {u : Solidity.UnOp} {op : Source.PrefixOp} (h : prefixOp u = some op) :
    Value op := by
  cases u <;> cases h <;> trivial

section Infer
variable {Γ : Source.Ctx} {n : Nat} {a : Syn .expr} {op : Source.PrefixOp} {σ τ : STy}

/-- The root derivation Source builds from the operand's derivation. Negation keeps a signed
integer or fixed type, `!` a `bool`, `~` any bits type; every case keeps the operand's type,
hence its signedness and width. -/
inductive Step : (op : Source.PrefixOp) → {σ : STy} → Typed Γ a σ → (τ : STy) →
    Typed Γ (.unaryPrefix op a) τ → Prop
  | neg {t : Source.IntTy} (d : Typed Γ a (.int t)) (signed : t.signed = true) :
      Step .neg d (.int t) (.neg d signed)
  | negFixed {f : Source.FixTy} (d : Typed Γ a (.fixed f)) : Step .neg d (.fixed f) (.negFixed d)
  | not (d : Typed Γ a .bool) : Step .not d .bool (.not d)
  | bitNot {τ : STy} (d : Typed Γ a τ) (bits : τ.isBits = true) : Step .bitNot d τ (.bitNot d bits)

theorem Step.ty {d : Typed Γ a σ} {dt : Typed Γ (.unaryPrefix op a) τ} (step : Step op d τ dt) :
    σ = τ := by cases step <;> rfl

/-- The Source refusals on the operand's inferred type: negation of an unsigned integer or of
a non-numeric operand, `!` of a non-`bool` operand, `~` of a non-bits operand. -/
def Refuses : Source.PrefixOp → STy → Prop
  | .neg, .int t => t.signed = false
  | .neg, .fixed _ => False
  | .neg, _ => True
  | .not, σ => σ ≠ .bool
  | .bitNot, σ => σ.isBits = false
  | _, _ => False

/-- Every operand derivation of a value prefix operator either builds a root `Step` or is
refused, so the root equation below decides the root at every operand type. -/
theorem Step.or_refuses (value : Value op) (d : Typed Γ a σ) :
    (∃ τ dt, Step op d τ dt) ∨ Refuses op σ := by
  cases op <;> simp only [Value] at value
  case neg =>
    cases σ <;> simp only [Refuses, or_true, or_false] <;> try exact ⟨_, _, .negFixed d⟩
    rename_i t; cases hs : t.signed
    · exact Or.inr rfl
    · exact Or.inl ⟨_, _, .neg d hs⟩
  case not => cases σ <;> first | exact Or.inl ⟨_, _, .not d⟩ | exact Or.inr (fun h => nomatch h)
  case bitNot =>
    cases hb : σ.isBits
    · exact Or.inr hb
    · exact Or.inl ⟨_, _, .bitNot d hb⟩

/-- The production predecessor fuel is the operand's own production fuel. -/
theorem nodes_unary : (Syn.unaryPrefix op a : Syn .expr).nodes.length = a.nodes.length + 1 := by
  simp [Syn.nodes]

/-- One step of the actual procedure: a nonconstant root reads its operand one fuel lower. -/
theorem inferN_step {d : Typed Γ a σ} {dt : Typed Γ (.unaryPrefix op a) τ}
    (constant : (Syn.unaryPrefix op a : Syn .expr).const = none)
    (child : Typed.inferN n Γ a = some ⟨σ, d⟩) (step : Step op d τ dt) :
    Typed.inferN (n + 1) Γ (.unaryPrefix op a) = some ⟨τ, dt⟩ := by
  cases step <;>
    (rw [Typed.inferN, ArithmeticInference.tryConst_none constant]; dsimp only [Option.orElse]
     rw [child]; simp [*])

/-- A typed operand whose type the operator rejects refuses the root. -/
theorem inferN_refused {d : Typed Γ a σ} (constant : (Syn.unaryPrefix op a : Syn .expr).const = none)
    (child : Typed.inferN n Γ a = some ⟨σ, d⟩) (refused : Refuses op σ) :
    Typed.inferN (n + 1) Γ (.unaryPrefix op a) = none := by
  cases op <;> simp only [Refuses] at refused <;>
    (rw [Typed.inferN, ArithmeticInference.tryConst_none constant]; dsimp only [Option.orElse]
     rw [child]) <;> cases σ <;> simp_all

/-- A refused operand refuses the root. -/
theorem inferN_child_refused (value : Value op)
    (constant : (Syn.unaryPrefix op a : Syn .expr).const = none)
    (child : Typed.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.unaryPrefix op a) = none := by
  cases op <;> simp only [Value] at value <;>
    (rw [Typed.inferN, ArithmeticInference.tryConst_none constant]; dsimp only [Option.orElse]
     rw [child]; rfl)

/-- The production equation, from the operand's own production equation. -/
theorem infer_step {d : Typed Γ a σ} {dt : Typed Γ (.unaryPrefix op a) τ}
    (constant : (Syn.unaryPrefix op a : Syn .expr).const = none)
    (child : Typed.infer Γ a = some ⟨σ, d⟩) (step : Step op d τ dt) :
    Typed.infer Γ (.unaryPrefix op a) = some ⟨τ, dt⟩ := by
  unfold Typed.infer; rw [nodes_unary]; exact inferN_step constant child step

theorem infer_refused {d : Typed Γ a σ} (constant : (Syn.unaryPrefix op a : Syn .expr).const = none)
    (child : Typed.infer Γ a = some ⟨σ, d⟩) (refused : Refuses op σ) :
    Typed.infer Γ (.unaryPrefix op a) = none := by
  unfold Typed.infer; rw [nodes_unary]; exact inferN_refused constant child refused

theorem infer_child_refused (value : Value op)
    (constant : (Syn.unaryPrefix op a : Syn .expr).const = none) (child : Typed.infer Γ a = none) :
    Typed.infer Γ (.unaryPrefix op a) = none := by
  unfold Typed.infer; rw [nodes_unary]; exact inferN_child_refused value constant child

end Infer

/-- Annotated unary evaluation, for any root mode `ambient` and operand annotation `m`: the
tree erases to the inferred root derivation, the root's own operation uses `ambient`, and the
operand keeps `m`, hence its own checked or unchecked mode, and is evaluated at the predecessor
fuel first. Which mode the producer's scope selects is the composition's, not claimed here. -/
theorem annotated_unary {Γ : Source.Ctx} {a : Syn .expr} {op : Source.PrefixOp} {τ : STy}
    {d : Typed Γ a τ} {dt : Typed Γ (.unaryPrefix op a) τ} (step : Step op d τ dt)
    (m : AnnotatedExpr.Mode) (ambient : Bool) :
    let child : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨d.toR, m⟩
    let built := AnnotatedExpr.Expr.unary op ambient child
    built.erase = dt.toR ∧ built.at [0] = some ⟨τ, child⟩ ∧ built.mode [] = ambient ∧
      (∀ path, built.mode (0 :: path) = m path) ∧
      (∀ (G : Source.Glob Γ.env) (F : Source.Fr) (k : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (k + 1) plan known = Source.withLibraryCalldata known τ (do
          let v ← Source.getV (← child.eval G F k plan known)
          pure (.val (← Source.EM.lift (Source.unaryVal ambient op v))))) := by
  refine ⟨?_, rfl, rfl, fun _ => rfl, fun G F k plan known =>
    AnnotatedExpr.Expr.eval_unary G F k op ambient _ plan known⟩
  cases step <;> rfl

section Capture
variable {T : Tables} {R : Registry} (C : Contract)

/-- Every carrier spelling of a raw value prefix operation is the canonical Source prefix
operation over a carrier spelling of its operand. -/
theorem spelling {u : Solidity.UnOp} {op : Source.PrefixOp} (h : prefixOp u = some op)
    {e : RawExpr} {s : Syn .expr} (input : Input T R C (.unop u e) s) :
    ∃ s', s = .unaryPrefix op s' ∧ Nonempty (Input T R C e s') := by
  generalize hx : RawExpr.unop u e = x at input
  cases input with
  | existing x =>
    cases x <;> cases hx <;> cases h <;> exact ⟨_, rfl, ⟨.existing ‹_›⟩⟩
  | neg i | not i | bnot i => cases hx; cases h; exact ⟨_, rfl, ⟨i⟩⟩
  | cast signed i => cases hx; cases signed <;> cases h
  | _ => cases hx

/-- A successful capture of a raw value prefix initializer: the actual producer outcome (whose
scalar or kept branch `Capture.Outcome` states), the canonical spelling of the input carrier,
and, at the production fuel, the root equation from the named operand equation `child`, with
each Source refusal kept; `Step.or_refuses` says one of the two applies at every operand type. -/
theorem capture_unary [FreshNames] (S : Source.Ctx) (L : List (String × STy))
    {u : Solidity.UnOp} {op : Source.PrefixOp} (h : prefixOp u = some op) {e : RawExpr}
    {s : Syn .expr} (input : Input T R C (.unop u e) s)
    {scope : ElabScope} {locals : ECtx} {next : Nat} {memo : CallMemo}
    {out : SProg C × RawExpr} {locals' : ECtx} {next' : Nat} {memo' : CallMemo}
    (run : captureExpr C (.unop u e) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ Capture.Outcome C (.unop u e) locals next out locals' next' ∧
      Capture.ContextOutcome C (.unop u e) locals next out locals' next' ∧
      ∃ s', s = .unaryPrefix op s' ∧ Nonempty (Input T R C e s') ∧
        ((Syn.unaryPrefix op s' : Syn .expr).const = none →
          (∀ {σ τ} {d : Typed (S.at L) s' σ} {dt : Typed (S.at L) (.unaryPrefix op s') τ},
            Typed.infer (S.at L) s' = some ⟨σ, d⟩ → Step op d τ dt →
            Typed.infer (S.at L) (.unaryPrefix op s') = some ⟨τ, dt⟩) ∧
          (∀ {σ} {d : Typed (S.at L) s' σ}, Typed.infer (S.at L) s' = some ⟨σ, d⟩ →
            Refuses op σ → Typed.infer (S.at L) (.unaryPrefix op s') = none) ∧
          (Typed.infer (S.at L) s' = none → Typed.infer (S.at L) (.unaryPrefix op s') = none)) := by
  obtain ⟨hm, outcome, context⟩ :=
    Capture.captureExpr_success C (.unop u e) scope locals next memo out locals' next' memo' run
  obtain ⟨s', eq, hs⟩ := spelling C h input
  exact ⟨hm, outcome, context, s', eq, hs, fun constant =>
    ⟨fun child step => infer_step constant child step,
      fun child refused => infer_refused constant child refused,
      infer_child_refused (prefixOp_value h) constant⟩⟩

end Capture

/-- The initialized Source declaration keeps the declared-type conversion check: it succeeds
exactly through `implicit`, and is refused otherwise. -/
theorem decl_unary (S : Source.Ctx) (L : List (String × STy)) (x : String)
    {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc} {a : Syn .expr}
    {op : Source.PrefixOp} {σ τ ρ : STy} {d : Typed (S.at L) a σ}
    {dt : Typed (S.at L) (.unaryPrefix op a) τ}
    (ht : t.ty S.env S.scope (l.getD .memory) = some ρ) (hl : Source.locOK ρ l true = true)
    (constant : (Syn.unaryPrefix op a : Syn .expr).const = none)
    (child : Typed.infer (S.at L) a = some ⟨σ, d⟩) (step : Step op d τ dt) :
    (∀ hi : τ.implicit S.isBase S.mapFree ρ = true,
      Source.StmtD.inferSimple S (k := k) L (.declVar (.varDecl t l x) (.some (.unaryPrefix op a))) =
        some ⟨(x, ρ) :: L, .declInit ht hl dt hi⟩) ∧
    (τ.implicit S.isBase S.mapFree ρ = false →
      Source.StmtD.inferSimple S (k := k) L
        (.declVar (.varDecl t l x) (.some (.unaryPrefix op a))) = none) :=
  ⟨fun hi => Capture.infer_declInit S L x ht hl (infer_step constant child step) hi,
    fun hi => Capture.infer_declInit_conversion_refused S L x ht hl
      (infer_step constant child step) hi⟩

/-- A root refused by Source refuses every initialized declaration of it. -/
theorem decl_refused (S : Source.Ctx) (L : List (String × STy)) (x : String)
    {k : Source.SCtx} (t : Syn .typeName) (l : Option Source.DataLoc) {a : Syn .expr}
    {op : Source.PrefixOp} (root : Typed.infer (S.at L) (.unaryPrefix op a) = none) :
    Source.StmtD.inferSimple S (k := k) L
      (.declVar (.varDecl t l x) (.some (.unaryPrefix op a))) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · simp only [root, Option.bind_none]
    · rfl
  · rfl

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Unary
