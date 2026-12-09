import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion

/-! Source child inference for scalar initializers rooted in a binary arithmetic, comparison,
bitwise, logical, shift-like or conversion operator.
The root equation of the actual `Source.Typed.inferN` is derived from operand equations at the
predecessor fuel; operands are local hypotheses (`Operand` is their induction-ready form) and no
root equation, completeness, decoding or correspondence is assumed. The declaration `T z = s`
reads its initializer through `Typed.infer`, that is at fuel `s.nodes.length + 1`.
Whole-constant, evaluation-mode-wrapper, registered-call and tuple roots are not treated here.
The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference
open Source (Syn STy Typed)
open ArithmeticInference (Family Reason binTy)
open Capture Normalize

variable {Γ : Source.Ctx} {n : Nat} {s a b : Syn .expr} {τa τb τ : STy}
  {da : Typed Γ a τa} {db : Typed Γ b τb}

/-! ## Root equations at the predecessor fuel -/

/-- A nonconstant binary root reads both operands, left then right, one fuel unit lower. -/
theorem inferN_root {k : Source.BinKind} (kind : s.binOp? = some (k, a, b))
    (constant : s.const = none) :
    Typed.inferN (n + 1) Γ s =
      Source.inferBin Γ s a b k kind (Typed.inferN n Γ a) (Typed.inferN n Γ b) := by
  rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
    Option.orElse_none]

/-- `+ - * / %`: the common operand type is the result; a constant zero divisor is refused. -/
theorem inferN_arith (kind : s.binOp? = some (.arith, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (numeric : τ.isNumeric = true)
    (division : (s.isDivMod && τb.isZeroConst) = false) :
    Typed.inferN (n + 1) Γ s = some ⟨τ, .arith kind da db common numeric division⟩ := by
  rw [inferN_root kind constant, left, right]
  exact ArithmeticInference.inferBin_arith kind common numeric division

/-- `& | ^`: integers and fixed bytes at their common type. -/
theorem inferN_bit (kind : s.binOp? = some (.bit, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (bits : τ.isBits = true) :
    Typed.inferN (n + 1) Γ s = some ⟨τ, .bit kind da db common bits⟩ := by
  rw [inferN_root kind constant, left, right]
  exact ArithmeticInference.inferBin_bit kind common bits

/-- `<< >>`: the result is the base's own type; the amount keeps its unrelated type. -/
theorem inferN_shift (kind : s.binOp? = some (.shift, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (bits : τa.shiftTy.isBits = true) (amount : τb.isAmount = true)
    (both : (a.const.isSome && b.const.isSome) = false) :
    Typed.inferN (n + 1) Γ s = some ⟨τa.shiftTy, .shift kind da db bits amount both⟩ := by
  rw [inferN_root kind constant, left, right]
  exact ArithmeticInference.inferBin_shift kind bits amount both

/-- `**`: an integer base at its own type and an unsigned exponent at its own. -/
theorem inferN_exp (kind : s.binOp? = some (.exp, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (integer : τa.shiftTy.isInt = true) (amount : τb.isAmount = true)
    (both : (a.const.isSome && b.const.isSome) = false) :
    Typed.inferN (n + 1) Γ s = some ⟨τa.shiftTy, .exp kind da db integer amount both⟩ := by
  rw [inferN_root kind constant, left, right]
  exact ArithmeticInference.inferBin_exp kind integer amount both

/-- `< > <= >=` and `== !=` on operands that are not both constants. -/
theorem inferN_compare (equality : Bool)
    (kind : s.binOp? = some (if equality then .eq else .order, a, b)) (constant : s.const = none)
    (both : (a.const.isSome && b.const.isSome) = false)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ)
    (allowed : (if equality then τ.hasEq else τ.isOrdered) = true) :
    Typed.inferN (n + 1) Γ s =
      some ⟨.bool, comparisonTyped equality (da := da) (db := db) kind common allowed⟩ := by
  rw [inferN_root kind constant, left, right]
  cases equality
  · exact ArithmeticInference.inferBin_order kind both common allowed
  · exact ArithmeticInference.inferBin_eq kind both common allowed

/-- A comparison of two rational constants is decided before any operand is inferred. -/
theorem inferN_compare_const (equality : Bool) {qa qb : Source.Q}
    (kind : s.binOp? = some (if equality then .eq else .order, a, b)) (constant : s.const = none)
    (left : a.const = some qa) (right : b.const = some qb) :
    Typed.inferN (n + 1) Γ s = some ⟨.bool, comparisonConstTyped equality kind left right⟩ := by
  rw [inferN_root kind constant]
  cases equality
  · exact ArithmeticInference.inferBin_order_const kind left right
  · exact ArithmeticInference.inferBin_eq_const kind left right

private theorem logic_const (kind : s.binOp? = some (.logic, a, b)) : s.const = none := by
  cases s <;> cases kind <;> rfl

/-- `&& ||`: both operands are inferred, although evaluation may skip the right one. -/
theorem inferN_logical {da : Typed Γ a .bool} {db : Typed Γ b .bool}
    (kind : s.binOp? = some (.logic, a, b))
    (left : Typed.inferN n Γ a = some ⟨.bool, da⟩) (right : Typed.inferN n Γ b = some ⟨.bool, db⟩) :
    Typed.inferN (n + 1) Γ s = some ⟨.bool, .logic kind da db⟩ := by
  rw [inferN_root kind (logic_const kind), left, right]; rfl

/-- Elementary conversion `T(a)`: the operand's own type must convert explicitly. -/
theorem inferN_convert {el : Source.Elem} {h : el ≠ .addressPayable} {σ : STy} {d : Typed Γ a σ}
    (child : Typed.inferN n Γ a = some ⟨σ, d⟩)
    (explicit : σ.explicit Γ.isBase Γ.mapFree (el.ty σ.convLoc) = true) :
    Typed.inferN (n + 1) Γ (.call (.elemType el h) (.positional (.cons a .nil))) =
      some ⟨el.ty σ.convLoc, .convElem d rfl explicit⟩ := by
  show (Typed.inferN n Γ a >>= _) = _
  rw [child]; simp [Source.STy.convLoc]; exact ⟨explicit, rfl⟩

/-! ## Source refusals -/

/-- A refused operand refuses the root; no family repairs it. -/
theorem inferN_binary_child_refused {k : Family} (kind : s.binOp? = some (k.kind, a, b))
    (constant : s.const = none) (both : (k.cmp && (a.const.isSome && b.const.isSome)) = false)
    (child : Typed.inferN n Γ a = none ∨ Typed.inferN n Γ b = none) :
    Typed.inferN (n + 1) Γ s = none := by
  rw [inferN_root kind constant]; exact ArithmeticInference.inferBin_none kind both child

/-- The family's own check on the inferred operand types: an operator not defined for the type,
operands without a common type, a constant zero divisor or two unfolded constants. -/
theorem inferN_binary_refused {k : Family} {r : Reason} (kind : s.binOp? = some (k.kind, a, b))
    (constant : s.const = none) (both : (k.cmp && (a.const.isSome && b.const.isSome)) = false)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (check : binTy Γ k s.isDivMod (a.const.isSome && b.const.isSome) τa τb = .error r) :
    Typed.inferN (n + 1) Γ s = none := by
  rw [inferN_root kind constant, left, right]
  exact ArithmeticInference.inferBin_error kind both check

/-- The same check decides acceptance, at exactly the checked result type. -/
theorem inferN_binary_accepted {k : Family} (kind : s.binOp? = some (k.kind, a, b))
    (constant : s.const = none) (both : (k.cmp && (a.const.isSome && b.const.isSome)) = false)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (check : binTy Γ k s.isDivMod (a.const.isSome && b.const.isSome) τa τb = .ok τ) :
    ∃ d, Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩ := by
  rw [inferN_root kind constant, left, right]
  exact ArithmeticInference.inferBin_ok kind both da db check

/-- `&& ||` refuse a refused operand. -/
theorem inferN_logical_child_refused (kind : s.binOp? = some (.logic, a, b))
    (child : Typed.inferN n Γ a = none ∨ Typed.inferN n Γ b = none) :
    Typed.inferN (n + 1) Γ s = none := by
  rw [inferN_root kind (logic_const kind)]
  rcases child with none | none <;> rw [none]
  · rfl
  · cases Typed.inferN n Γ a <;> rfl

/-- `&& ||` refuse any operand that is not exactly `bool`; nothing is converted. -/
theorem inferN_logical_refused (kind : s.binOp? = some (.logic, a, b))
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (operands : ¬(τa = .bool ∧ τb = .bool)) : Typed.inferN (n + 1) Γ s = none := by
  rw [inferN_root kind (logic_const kind), left, right]
  cases τa <;> first | rfl | (cases τb <;> first | rfl | exact absurd ⟨rfl, rfl⟩ operands)

/-- A disallowed explicit conversion is refused after its operand was inferred. -/
theorem inferN_convert_refused {el : Source.Elem} {h : el ≠ .addressPayable} {σ : STy}
    {d : Typed Γ a σ} (child : Typed.inferN n Γ a = some ⟨σ, d⟩)
    (explicit : σ.explicit Γ.isBase Γ.mapFree (el.ty σ.convLoc) = false) :
    Typed.inferN (n + 1) Γ (.call (.elemType el h) (.positional (.cons a .nil))) = none := by
  show (Typed.inferN n Γ a >>= _) = _
  rw [child]; simpa [Source.STy.convLoc] using explicit

/-- A conversion of a refused operand is refused. -/
theorem inferN_convert_child_refused {el : Source.Elem} {h : el ≠ .addressPayable}
    (child : Typed.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.call (.elemType el h) (.positional (.cons a .nil))) = none := by
  show (Typed.inferN n Γ a >>= _) = _
  rw [child]; rfl

/-! ## Operands by induction -/

/-- Induction-ready operand equation: one exact result at every fuel above the operand's size. -/
def Operand (Γ : Source.Ctx) (a : Syn .expr) (τ : STy) (d : Typed Γ a τ) : Prop :=
  ∀ m, a.nodes.length < m → Typed.inferN m Γ a = some ⟨τ, d⟩

/-- The fixed production wrapper reads an operand's result. -/
theorem Operand.infer {d : Typed Γ a τ} (operand : Operand Γ a τ d) :
    Typed.infer Γ a = some ⟨τ, d⟩ := operand _ (Nat.lt_succ_self _)

theorem binOp_nodes {k : Source.BinKind} (kind : s.binOp? = some (k, a, b)) :
    s.nodes.length = a.nodes.length + b.nodes.length + 1 := by
  cases s <;> cases kind <;> simp [Syn.nodes] <;> omega

/-- The two operand equations a binary initializer needs at its production predecessor fuel. -/
theorem Operand.predecessor {k : Source.BinKind} (kind : s.binOp? = some (k, a, b))
    (left : Operand Γ a τa da) (right : Operand Γ b τb db) :
    Typed.inferN s.nodes.length Γ a = some ⟨τa, da⟩ ∧
      Typed.inferN s.nodes.length Γ b = some ⟨τb, db⟩ := by
  have size := binOp_nodes kind
  exact ⟨left _ (by omega), right _ (by omega)⟩

/-- A one-step root equation turns two operands into an operand, so nesting is by induction. -/
theorem Operand.binary {k : Source.BinKind} {dt : Typed Γ s τ} (kind : s.binOp? = some (k, a, b))
    (left : Operand Γ a τa da) (right : Operand Γ b τb db)
    (step : ∀ n, Typed.inferN n Γ a = some ⟨τa, da⟩ → Typed.inferN n Γ b = some ⟨τb, db⟩ →
      Typed.inferN (n + 1) Γ s = some ⟨τ, dt⟩) : Operand Γ s τ dt := by
  intro m size
  have nodes := binOp_nodes kind
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n (left n (by omega)) (right n (by omega))

/-- The conversion root is an operand whenever its one-step equation holds. -/
theorem Operand.convert {el : Source.Elem} {h : el ≠ .addressPayable} {σ : STy} {d : Typed Γ a σ}
    {dt : Typed Γ (.call (.elemType el h) (.positional (.cons a .nil))) τ}
    (child : Operand Γ a σ d)
    (step : ∀ n, Typed.inferN n Γ a = some ⟨σ, d⟩ →
      Typed.inferN (n + 1) Γ (.call (.elemType el h) (.positional (.cons a .nil))) = some ⟨τ, dt⟩) :
    Operand Γ (.call (.elemType el h) (.positional (.cons a .nil))) τ dt := by
  intro m size
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n (child n (by simp [Syn.nodes] at size; omega))

/-! ## Annotated operands -/

open AnnotatedExpr in
/-- Every decoded binary spelling has one Source family, and its operands keep their order. -/
theorem decoded_kind {op : Solidity.BinOp} {f : Syn .expr → Syn .expr → Syn .expr}
    (decoded : Decode.binop op = some f) :
    ∃ k, ∀ a b, (f a b).binOp? = some (k, a, b) := by
  cases op <;> cases decoded <;> exact ⟨_, fun _ _ => rfl⟩

/-- Side condition of `AnnotatedExpr.Expr.eval_binary` and `eval_logical`, from the family. -/
theorem logical_iff {k : Source.BinKind} (kind : s.binOp? = some (k, a, b)) :
    (s.binOpName = .and || s.binOpName = .or) = decide (k = .logic) := by
  cases s <;> cases kind <;> first | rfl | (rename_i op; cases op <;> rfl)

open AnnotatedExpr in
/-- Annotated roots over the listed exports. Each operand keeps its own complete mode; the root
and the inserted conversions carry the root's `ambient` mode; operand order is unchanged. -/
theorem annotated_roots (ma mb : Mode) (ambient : Bool) :
    let ea : Expr Γ.env Γ.tys τa := ⟨da.toR, ma⟩
    let eb : Expr Γ.env Γ.tys τb := ⟨db.toR, mb⟩
    (∀ (kind : s.binOp? = some (.arith, a, b))
        (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) numeric division,
      (Expr.binary s.binOpName ambient (ea.convert ambient (Source.common?_left common))
        (eb.convert ambient (Source.common?_right common))).erase =
        (Typed.arith kind da db common numeric division).toR) ∧
    (∀ (kind : s.binOp? = some (.bit, a, b))
        (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) bits,
      (Expr.binary s.binOpName ambient (ea.convert ambient (Source.common?_left common))
        (eb.convert ambient (Source.common?_right common))).erase =
        (Typed.bit kind da db common bits).toR) ∧
    (∀ (kind : s.binOp? = some (.shift, a, b)) bits amount both,
      (Expr.shiftLike s.binOpName ambient (ea.convert ambient Source.shiftTy_conv) eb amount).erase =
        (Typed.shift kind da db bits amount both).toR) ∧
    (∀ (kind : s.binOp? = some (.exp, a, b)) integer amount both,
      (Expr.shiftLike .exp ambient (ea.convert ambient Source.shiftTy_conv) eb amount).erase =
        (Typed.exp kind da db integer amount both).toR) ∧
    (∀ (conversion : τa.explicit Γ.isBase Γ.mapFree τ = true),
      (Expr.convertExplicit ambient ea conversion).at [0] = some ⟨τa, ea⟩) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

open AnnotatedExpr in
/-- Logical roots take both `bool` operands unconverted. -/
theorem annotated_logical {da : Typed Γ a .bool} {db : Typed Γ b .bool}
    (kind : s.binOp? = some (.logic, a, b)) (ma mb : Mode) (ambient : Bool) :
    (Expr.binary s.binOpName ambient (⟨da.toR, ma⟩ : Expr Γ.env Γ.tys .bool) ⟨db.toR, mb⟩).erase =
      (Typed.logic kind da db).toR := rfl

/-! ## The scalar initializer -/

/-- Source verdicts of a scalar initializer `s` inferred at `σ`, in the production context: the
unchanged `T z = s`, the capture `y` read at `σ`, the capture's own declaration at every
elementary spelling of `σ`, and `T z = y` with the same conversion verdict. -/
def InitializerResult (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z y : String) (s : Syn .expr) (σ : STy) : Prop :=
  ScalarDeclResult k S L z s (σ.implicit S.isBase S.mapFree k.ty) ∧
  (∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩) ∧
  (∀ j : ScalarKind, j.ty = σ → ∃ sd, Source.StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem j.elem) none y) (.some s)) = some ⟨(y, σ) :: L, sd⟩) ∧
  ScalarDeclResult k S ((y, σ) :: L) z (.ident y) (σ.implicit S.isBase S.mapFree k.ty)

/-- The root equation at production fuel decides every declaration reading the initializer. -/
theorem initializer_result (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z y : String) {s : Syn .expr} {σ : STy} {d : Typed (S.at L) s σ}
    (root : Typed.inferN (s.nodes.length + 1) (S.at L) s = some ⟨σ, d⟩) :
    InitializerResult k S L z y s σ := by
  obtain ⟨dy, captured⟩ := infer_capture S L y σ (Syn.ident y).nodes.length
  refine ⟨k.decl_result S L z root, ⟨dy, captured⟩, ?_, k.decl_result S _ z captured⟩
  rintro j rfl
  exact j.infer_decl S L y root

/-- A root refused at production fuel refuses every initialized declaration of it. -/
theorem initializer_refused (S : Source.Ctx) (L : List (String × STy)) (z : String)
    {kind : Source.SCtx} (t : Syn .typeName) (l : Option Source.DataLoc) {s : Syn .expr}
    (root : Typed.inferN (s.nodes.length + 1) (S.at L) s = none) :
    Source.StmtD.inferSimple S (k := kind) L (.declVar (.varDecl t l z) (.some s)) = none := by
  have refused : Typed.infer (S.at L) s = none := root
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · simp only [refused, Option.bind_none]
    · rfl
  · rfl

/-- Actual capture of an unchanged scalar initializer: the run fixes memo, outcome and the
canonical `se` name; the root equation fixes the Source verdicts over that name. The slot's
retained-row correspondence at `σ` is the composition's obligation and is not claimed. -/
theorem capture_initializer (C : Contract) [FreshNames] (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (z : String) (e : RawExpr) {s : Syn .expr} {σ : STy}
    {d : Typed (S.at L) s σ}
    (root : Typed.inferN (s.nodes.length + 1) (S.at L) s = some ⟨σ, d⟩)
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ Outcome C e locals next out locals' next' ∧
      ContextOutcome C e locals next out locals' next' ∧
      InitializerResult k S L z (toString (Var.fresh "se" next)) s σ :=
  let ⟨same, outcome, context⟩ := captureExpr_success C e sc locals next memo out locals' next' memo' run
  ⟨same, outcome, context, initializer_result k S L z _ root⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference
