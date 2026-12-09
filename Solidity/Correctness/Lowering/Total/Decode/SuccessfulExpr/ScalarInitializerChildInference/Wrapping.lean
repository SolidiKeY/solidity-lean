import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Assign
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion

/-! Source child inference for scalar initializers rooted in unchecked wrapping arithmetic.
A `Draft.Input.wrapping` root (`.addW .subW .mulW .powW`, spelled `WrapOp.syntax`) has no
`Decode.binop` entry, so it is disjoint from the ordinary binary roots. Its actual
`Source.Typed.inferN` equation is derived from the two operand equations at the predecessor
fuel; `T z = s` reads `s` through `Typed.infer`, at fuel `s.nodes.length + 1`. `Operand` is the
induction-ready operand form the original step discharges. `S.at L` is any Source context:
relating it to the producer's locals, and whole-constant and registered-call roots, are the
composition's. Only the root is unchecked (`checked := false`); every operand keeps its own
annotation.

Not derived here (left to the composition `w2e-scalar-initializer-child-inference`): relating
`S.at L` to the producer's locals (`RetainedContext`), the capture slot's retained-row
correspondence at `σ`, whole-constant roots inside capture (`inferN_const` gives their one-step
equation), and the operand equations themselves, which enter as `Operand` premises (one exact
result above the operand's size) for the original step to discharge by induction.
The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Wrapping
open Source (Syn STy Typed)
open ArithmeticInference (Family Reason binTy)
open Capture

/-! ## The wrapping spelling -/
/-- Source family of the canonical spelling: `+ - *` are arithmetic, `**` is power. -/
def family : WrapOp → Family | .pow => .exp | _ => .arith

theorem binOp (op : WrapOp) (a b : Syn .expr) :
    (op.syntax a b).binOp? = some ((family op).kind, a, b) := by cases op <;> rfl

theorem arith_binOp {op : WrapOp} (hp : op ≠ .pow) (a b : Syn .expr) :
    (op.syntax a b).binOp? = some (.arith, a, b) := by cases op <;> first | rfl | exact absurd rfl hp

theorem nodes (op : WrapOp) (a b : Syn .expr) :
    (op.syntax a b).nodes.length = a.nodes.length + b.nodes.length + 1 := by
  cases op <;> simp [WrapOp.syntax, Syn.nodes] <;> omega

theorem divMod (op : WrapOp) (a b : Syn .expr) : (op.syntax a b).isDivMod = false := by
  cases op <;> rfl

/-- The unchecked kernel of `+ - *` at a common type is exactly `WrapOp.apply`. -/
theorem apply_arith {D : Source.Layout} {τ : STy} {op : WrapOp} (hp : op ≠ .pow)
    (a b : Syn .expr) (x y : Source.Val D τ) :
    op.apply x (.val y) = Source.binVal false (op.syntax a b).binOpName x y := by
  cases op <;> first | exact absurd rfl hp | simp [WrapOp.apply, Source.RVal.get] <;> rfl

/-- The unchecked power kernel: the exponent's amount, then the base, with Source's refusals. -/
theorem apply_pow {D : Source.Layout} {τ σ : STy} (x : Source.Val D τ) (y : Source.RVal D σ) :
    WrapOp.pow.apply x y = (do Source.shiftVal false .exp (← y.amount) x) := rfl

variable {Γ : Source.Ctx} {n : Nat} {a b : Syn .expr} {τa τb τ : STy}
  {da : Typed Γ a τa} {db : Typed Γ b τb}

/-! ## Root equations at the predecessor fuel -/
/-- A nonconstant wrapping root reads both operands, left then right, one fuel unit lower. -/
theorem inferN_root (op : WrapOp) (constant : (op.syntax a b).const = none) :
    Typed.inferN (n + 1) Γ (op.syntax a b) = Source.inferBin Γ (op.syntax a b) a b
      (family op).kind (binOp op a b) (Typed.inferN n Γ a) (Typed.inferN n Γ b) := by
  rw [ArithmeticInference.inferN_bin (binOp op a b), ArithmeticInference.tryConst_none constant,
    Option.orElse_none]

/-- `+ - *` wrapping: the common numeric operand type is the result; no divisor check fires. -/
theorem inferN_arith (op : WrapOp) (hp : op ≠ .pow) (constant : (op.syntax a b).const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (numeric : τ.isNumeric = true) :
    Typed.inferN (n + 1) Γ (op.syntax a b) = some ⟨τ, .arith (arith_binOp hp a b) da db common
      numeric (by rw [divMod]; rfl)⟩ := by
  rw [ArithmeticInference.inferN_bin (arith_binOp hp a b),
    ArithmeticInference.tryConst_none constant, Option.orElse_none, left, right]
  exact ArithmeticInference.inferBin_arith _ common numeric _

/-- `**` wrapping: the integer base keeps its own type, the exponent its own amount type
(`SuccessfulExpr.inferN_powW`). -/
theorem inferN_pow (left : Typed.inferN n Γ a = some ⟨τa, da⟩)
    (right : Typed.inferN n Γ b = some ⟨τb, db⟩) (integer : τa.shiftTy.isInt = true)
    (amount : τb.isAmount = true) (both : (a.const.isSome && b.const.isSome) = false) :
    Typed.inferN (n + 1) Γ (WrapOp.pow.syntax a b) =
      some ⟨τa.shiftTy, .exp rfl da db integer amount both⟩ :=
  inferN_powW left right integer amount both

/-- A whole-constant spelling takes Source's constant-first branch, at every positive fuel. -/
theorem inferN_const (op : WrapOp) {q : Source.Q} (hc : (op.syntax a b).const = some q) :
    Typed.inferN (n + 1) Γ (op.syntax a b) =
      some ⟨.rational q, .const hc (by cases op <;> rfl) (by cases op <;> rfl)⟩ :=
  ArithmeticInference.inferN_const hc _ _

/-! ## Source refusals -/
/-- A refused operand refuses the wrapping root. -/
theorem inferN_child_refused (op : WrapOp) (constant : (op.syntax a b).const = none)
    (child : Typed.inferN n Γ a = none ∨ Typed.inferN n Γ b = none) :
    Typed.inferN (n + 1) Γ (op.syntax a b) = none := by
  rw [inferN_root op constant]
  exact ArithmeticInference.inferBin_none (binOp op a b) (by cases op <;> rfl) child

/-- The family's own check on the inferred operand types refuses the root. -/
theorem inferN_refused (op : WrapOp) {r : Reason} (constant : (op.syntax a b).const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (check : binTy Γ (family op) false (a.const.isSome && b.const.isSome) τa τb = .error r) :
    Typed.inferN (n + 1) Γ (op.syntax a b) = none := by
  rw [inferN_root op constant, left, right]
  exact ArithmeticInference.inferBin_error (binOp op a b) (by cases op <;> rfl)
    (by rw [divMod]; exact check)

/-- Mismatched operand types without a common type are refused (`+ - *`). -/
theorem inferN_mismatch (op : WrapOp) (hp : op ≠ .pow) (constant : (op.syntax a b).const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = none) :
    Typed.inferN (n + 1) Γ (op.syntax a b) = none :=
  inferN_refused op (r := if a.const.isSome && b.const.isSome then .unfolded else .incompatible)
    constant left right (by cases op <;> first | exact absurd rfl hp | simp [family, binTy, common])

/-- A non-numeric common type is refused (`+ - *`). -/
theorem inferN_nonnumeric (op : WrapOp) (hp : op ≠ .pow) (constant : (op.syntax a b).const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (numeric : τ.isNumeric = false) :
    Typed.inferN (n + 1) Γ (op.syntax a b) = none :=
  inferN_refused op (r := .incompatible) constant left right
    (by cases op <;> first | exact absurd rfl hp | simp [family, binTy, common, numeric])

/-- `**` refuses a non-integer base or a non-amount exponent. -/
theorem inferN_pow_refused (constant : (WrapOp.pow.syntax a b).const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (operands : (τa.shiftTy.isInt && τb.isAmount) = false) :
    Typed.inferN (n + 1) Γ (WrapOp.pow.syntax a b) = none :=
  inferN_refused .pow (r := .incompatible) constant left right
    (by simp [family, binTy, operands])

/-! ## Operands by induction -/
/-- Induction-ready operand equation: one exact result at every fuel above the operand's size. -/
def Operand (Γ : Source.Ctx) (a : Syn .expr) (τ : STy) (d : Typed Γ a τ) : Prop :=
  ∀ m, a.nodes.length < m → Typed.inferN m Γ a = some ⟨τ, d⟩

/-- The fixed production wrapper reads an operand's result. -/
theorem Operand.infer {d : Typed Γ a τ} (operand : Operand Γ a τ d) :
    Typed.infer Γ a = some ⟨τ, d⟩ := operand _ (Nat.lt_succ_self _)

/-- A one-step root equation, read at the production predecessor fuel `s.nodes.length` and
above, turns two operands into an operand, so nesting is by induction. -/
theorem Operand.wrapping (op : WrapOp) {dt : Typed Γ (op.syntax a b) τ}
    (left : Operand Γ a τa da) (right : Operand Γ b τb db)
    (step : ∀ n, Typed.inferN n Γ a = some ⟨τa, da⟩ → Typed.inferN n Γ b = some ⟨τb, db⟩ →
      Typed.inferN (n + 1) Γ (op.syntax a b) = some ⟨τ, dt⟩) :
    Operand Γ (op.syntax a b) τ dt := by
  intro m size
  have := nodes op a b
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n (left n (by omega)) (right n (by omega))

/-! ## Annotated roots: only the root is unchecked -/
open AnnotatedExpr in
/-- `+ - *`: the unchecked root converts both operands to the common type; each operand keeps
its own complete annotation at its original position, and the kernel is `WrapOp.apply`. -/
theorem annotated_arith (op : WrapOp) (hp : op ≠ .pow) (ma mb : Mode) (ambient : Bool)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (numeric : τ.isNumeric = true) :
    let ea : Expr Γ.env Γ.tys τa := ⟨da.toR, ma⟩
    let eb : Expr Γ.env Γ.tys τb := ⟨db.toR, mb⟩
    let left := ea.convert ambient (Source.common?_left common)
    let right := eb.convert ambient (Source.common?_right common)
    let built := Expr.binary (op.syntax a b).binOpName false left right
    built.at [0, 0] = some ⟨τa, ea⟩ ∧ built.at [1, 0] = some ⟨τb, eb⟩ ∧
      built.mode [] = false ∧ built.mode [0] = ambient ∧ built.mode [1] = ambient ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧
      (∀ path, built.mode (1 :: 0 :: path) = mb path) ∧
      built.erase = (Typed.arith (arith_binOp hp a b) da db common numeric
        (by rw [divMod]; rfl)).toR ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τ (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← right.eval G F fuel plan known
                            let x ← left.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← left.eval G F fuel plan known
                           let y ← right.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (op.apply (← Source.getV x) (.val (← Source.getV y))))) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, by cases op <;> first | exact absurd rfl hp | rfl, ?_⟩
  intro G F fuel plan known
  simp only [apply_arith hp a b]
  exact Expr.eval_binary G F fuel _ (by cases op <;> rfl) false _ _ plan known

open AnnotatedExpr in
/-- `**`: the unchecked root converts only the base; the exponent keeps its own type and the
amount index, and each operand keeps its own annotation. The kernel is that of `WrapOp.apply .pow`
(`apply_pow`); the amount is read before the base value, as in `Expr.eval_shiftLike`. -/
theorem annotated_pow (ma mb : Mode) (ambient : Bool) (integer : τa.shiftTy.isInt = true)
    (amount : τb.isAmount = true) (both : (a.const.isSome && b.const.isSome) = false) :
    let ea : Expr Γ.env Γ.tys τa := ⟨da.toR, ma⟩
    let eb : Expr Γ.env Γ.tys τb := ⟨db.toR, mb⟩
    let base := ea.convert ambient Source.shiftTy_conv
    let built := Expr.shiftLike .exp false base eb amount
    built.at [0, 0] = some ⟨τa, ea⟩ ∧ built.at [1] = some ⟨τb, eb⟩ ∧
      built.mode [] = false ∧ built.mode [0] = ambient ∧
      (∀ path, built.mode (0 :: 0 :: path) = ma path) ∧ (∀ path, built.mode (1 :: path) = mb path) ∧
      built.erase = (Typed.exp (e := WrapOp.pow.syntax a b) rfl da db integer amount both).toR ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F (fuel + 2) plan known = Source.withLibraryCalldata known τa.shiftTy (do
          let (x, y) ← match G.pipeline with
            | .legacy => do let y ← eb.eval G F fuel plan known
                            let x ← base.eval G F fuel plan known
                            pure (x, y)
            | .viaIR => do let x ← base.eval G F fuel plan known
                           let y ← eb.eval G F fuel plan known
                           pure (x, y)
          return .val (← Source.EM.lift (Source.shiftVal false .exp
            (← Source.EM.lift y.amount) (← Source.getV x)))) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun G F fuel plan known => Expr.eval_shiftLike G F fuel .exp false _ _ amount plan known⟩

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
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · simp only [show Typed.infer (S.at L) s = none from root, Option.bind_none]
    · rfl
  · rfl

variable {T : Tables} {R : CallSpellExt.Registry}

/-- A wrapping initializer entering capture unchanged: the actual run fixes memo and its exact
outcome; the canonical spelling is `op.syntax` over the operand spellings, whose carriers keep
the wrapping tag. `step` is the one-step root rule over the operand equations, a parameter so
that each root rule plugs in; `capture_arith_initializer` and `capture_pow_initializer` discharge
it from Source's own side conditions. The result decides every Source declaration reading the
initializer or its `se` capture. -/
theorem capture_wrapping_initializer (C : Contract) [FreshNames] (k : ScalarKind)
    (S : Source.Ctx) (L : List (String × STy)) (z : String) (op : WrapOp) {ea eb : RawExpr}
    {a b : Syn .expr} {τa τb σ : STy} {da : Typed (S.at L) a τa} {db : Typed (S.at L) b τb}
    {d : Typed (S.at L) (op.syntax a b) σ}
    (carrierA : Input T R C ea a) (carrierB : Input T R C eb b)
    (left : Operand (S.at L) a τa da) (right : Operand (S.at L) b τb db)
    (step : ∀ n, Typed.inferN n (S.at L) a = some ⟨τa, da⟩ →
      Typed.inferN n (S.at L) b = some ⟨τb, db⟩ →
      Typed.inferN (n + 1) (S.at L) (op.syntax a b) = some ⟨σ, d⟩)
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop op.raw ea eb) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.binop op.raw ea eb) (op.syntax a b)) ∧
      Operand (S.at L) (op.syntax a b) σ d ∧ memo' = memo ∧
      Outcome C (.binop op.raw ea eb) locals next out locals' next' ∧
      InitializerResult k S L z (toString (Var.fresh "se" next)) (op.syntax a b) σ :=
  let root := Operand.wrapping op left right step
  let ⟨same, outcome, _⟩ := captureExpr_success C _ sc locals next memo out locals' next' memo' run
  ⟨⟨.wrapping op carrierA carrierB⟩, root, same, outcome, initializer_result k S L z _ root.infer⟩
/-- `+W -W *W` initializers: the root derivation is built from the operand derivations and
Source's common-type and numeric checks, not assumed. -/
theorem capture_arith_initializer (C : Contract) [FreshNames] (k : ScalarKind)
    (S : Source.Ctx) (L : List (String × STy)) (z : String) (op : WrapOp) (hp : op ≠ .pow)
    {ea eb : RawExpr} {a b : Syn .expr} {τa τb σ : STy}
    {da : Typed (S.at L) a τa} {db : Typed (S.at L) b τb}
    (carrierA : Input T R C ea a) (carrierB : Input T R C eb b)
    (left : Operand (S.at L) a τa da) (right : Operand (S.at L) b τb db)
    (constant : (op.syntax a b).const = none)
    (common : STy.common? S.isBase S.mapFree τa τb = some σ) (numeric : σ.isNumeric = true)
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop op.raw ea eb) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.binop op.raw ea eb) (op.syntax a b)) ∧
      Operand (S.at L) (op.syntax a b) σ
        (.arith (arith_binOp hp a b) da db common numeric (by rw [divMod]; rfl)) ∧
      memo' = memo ∧ Outcome C (.binop op.raw ea eb) locals next out locals' next' ∧
      InitializerResult k S L z (toString (Var.fresh "se" next)) (op.syntax a b) σ :=
  capture_wrapping_initializer C k S L z op carrierA carrierB left right
    (fun _ l r => inferN_arith op hp constant l r common numeric) run

/-- `**W` initializers: the base keeps its integer type, the exponent its amount type; the root
derivation is built from Source's power checks, not assumed. -/
theorem capture_pow_initializer (C : Contract) [FreshNames] (k : ScalarKind)
    (S : Source.Ctx) (L : List (String × STy)) (z : String)
    {ea eb : RawExpr} {a b : Syn .expr} {τa τb : STy}
    {da : Typed (S.at L) a τa} {db : Typed (S.at L) b τb}
    (carrierA : Input T R C ea a) (carrierB : Input T R C eb b)
    (left : Operand (S.at L) a τa da) (right : Operand (S.at L) b τb db)
    (integer : τa.shiftTy.isInt = true) (amount : τb.isAmount = true)
    (both : (a.const.isSome && b.const.isSome) = false)
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop .powW ea eb) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.binop .powW ea eb) (WrapOp.pow.syntax a b)) ∧
      Operand (S.at L) (WrapOp.pow.syntax a b) τa.shiftTy (.exp rfl da db integer amount both) ∧
      memo' = memo ∧ Outcome C (.binop .powW ea eb) locals next out locals' next' ∧
      InitializerResult k S L z (toString (Var.fresh "se" next)) (WrapOp.pow.syntax a b)
        τa.shiftTy :=
  capture_wrapping_initializer C k S L z .pow carrierA carrierB left right
    (fun _ l r => inferN_pow l r integer amount both) run
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Wrapping
