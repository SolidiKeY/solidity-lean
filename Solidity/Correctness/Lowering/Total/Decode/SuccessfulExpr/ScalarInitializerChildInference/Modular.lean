import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion

/-! Source child inference for scalar initializers rooted in `addmod` or `mulmod`.
The producer spells `.modular op a b k` as `op(a, b, k)` (`Input.modular`). The actual
`Source.Typed.inferN` root equation comes from three operand equations at the predecessor fuels
(`n + 3`, `n + 2`, `n + 1` under root fuel `n + 5`, reusing `Normalize.inferN_builtin` and
`inferN_args_three`); `Operand` is their induction-ready form and `T z = s` reads `s` at the
production fuel `s.nodes.length + 1` in `S.at L`. Operands and result are `uint256`; wrong arity,
non-integer operands, a constant zero modulus and a refused operand stay Source refusals. Legacy
evaluates the arguments last to first (`evalArgsRev`), and `evalBuiltin` converts them in the
same order. Relating `S.at L` to the producer's locals
and the unshadowed builtin name are the composition's. The target
`Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Modular
open Source (Syn STy Typed TypedArgs Builtin IntTy)
open Capture Normalize

/-- The Source builtin selected by a modular root. -/
def builtin : ModOp → Builtin | .addmod => .addmod | .mulmod => .mulmod

theorem builtin_name (op : ModOp) : (builtin op).name = op.toStr := by cases op <;> rfl

/-- Both modular builtins are admitted. -/
theorem status (op : ModOp) : (builtin op).status = .admitted (op.toStr ++ "Builtin") := by
  cases op <;> rfl

/-- Canonical Source spelling of `.modular op a b k`: three positional arguments, in order. -/
def spelling (op : ModOp) (a b k : Syn .expr) : Syn .expr :=
  .call (.ident op.toStr) (.positional (.cons a (.cons b (.cons k .nil))))

theorem spelling_nodes (op : ModOp) (a b k : Syn .expr) :
    (spelling op a b k).nodes.length = a.nodes.length + b.nodes.length + k.nodes.length + 7 := by
  simp [spelling, Syn.nodes]; omega

/-- In a context without a local or declaration of that name, the spelling selects the builtin. -/
theorem resolve (S : Source.Ctx) (L : List (String × STy)) (op : ModOp)
    (unbound : (L.map Prod.fst).idxOf? op.toStr = none)
    (undeclared : S.env.lookup S.scope op.toStr = []) :
    (S.at L).resolve op.toStr = some (.builtin (builtin op)) := by
  simp only [Source.Ctx.resolve, Source.Ctx.at, Source.Env.resolve, unbound, undeclared]
  cases op <;> rfl

/-! ## The Source call type -/
/-- Three operands that convert implicitly to `uint256`, the last not a constant zero. -/
theorem callTy_three (op : ModOp) (isBase : Source.DeclName → Source.DeclName → Bool)
    (mapFree : Source.DeclName → Bool) (x y k : STy) :
    (builtin op).callTy isBase mapFree [x, y, k] =
      if ([x, y, k].all (·.implicit isBase mapFree (.int IntTy.u256)) && !k.isZeroConst) then
        some (.int IntTy.u256) else none := by
  cases op <;> rfl

/-- Any other number of arguments is refused. -/
theorem callTy_arity (op : ModOp) {isBase mapFree} {σs : List STy} (arity : σs.length ≠ 3) :
    (builtin op).callTy isBase mapFree σs = none := by
  rcases σs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first
    | exact absurd rfl arity | cases op <;> rfl

/-- An accepted call type is `uint256` over exactly three `uint256`-convertible operands. -/
theorem callTy_some {op : ModOp} {isBase mapFree} {σs : List STy} {τ : STy}
    (typing : (builtin op).callTy isBase mapFree σs = some τ) :
    τ = .int IntTy.u256 ∧ ∃ x y k, σs = [x, y, k] ∧
      x.implicit isBase mapFree (.int IntTy.u256) = true ∧
      y.implicit isBase mapFree (.int IntTy.u256) = true ∧
      k.implicit isBase mapFree (.int IntTy.u256) = true ∧ k.isZeroConst = false := by
  by_cases arity : σs.length = 3
  case neg => rw [callTy_arity op arity] at typing; cases typing
  rcases σs with _ | ⟨x, _ | ⟨y, _ | ⟨k, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try (simp at arity; done)
  rw [callTy_three] at typing
  split at typing
  · cases typing
    rename_i h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨rfl, x, y, k, rfl, h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  · cases typing

/-! ## Root equations at the predecessor fuel -/
variable {Γ : Source.Ctx} {n : Nat} {a b k : Syn .expr} {τa τb τk τ : STy}
  {da : Typed Γ a τa} {db : Typed Γ b τb} {dk : Typed Γ k τk}

/-- The typed root built from the three operand derivations. -/
abbrev typed (op : ModOp) (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (da : Typed Γ a τa) (db : Typed Γ b τb) (dk : Typed Γ k τk)
    (callType : (builtin op).callTy Γ.isBase Γ.mapFree [τa, τb, τk] = some τ) :
    Typed Γ (spelling op a b k) τ :=
  .builtinCall selected (status op) (.cons da (.cons db (.cons dk .nil))) callType

/-- The modular root reads its operands left to right at decreasing fuel. -/
theorem inferN_modular (op : ModOp) (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (left : Typed.inferN (n + 3) Γ a = some ⟨τa, da⟩)
    (middle : Typed.inferN (n + 2) Γ b = some ⟨τb, db⟩)
    (modulus : Typed.inferN (n + 1) Γ k = some ⟨τk, dk⟩)
    (callType : (builtin op).callTy Γ.isBase Γ.mapFree [τa, τb, τk] = some τ) :
    Typed.inferN (n + 5) Γ (spelling op a b k) =
      some ⟨τ, typed op selected da db dk callType⟩ :=
  inferN_builtin (inferN_args_three left middle modulus) selected (status op) callType

/-! ## Source refusals -/
/-- A selected builtin whose arguments are refused, or whose call type refuses the inferred
argument types, refuses the call. -/
theorem inferN_builtin_refused {f : String} {args : Syn (.list .expr)} {bfn : Builtin}
    (selected : Γ.resolve f = some (.builtin bfn))
    (refused : TypedArgs.inferN n Γ args = none ∨
      ∃ σs da, TypedArgs.inferN n Γ args = some ⟨σs, da⟩ ∧
        bfn.callTy Γ.isBase Γ.mapFree σs = none) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) = none := by
  rcases refused with none | ⟨σs, da, inferred, typing⟩
  · exact CalleeInference.inferN_call_args_none none
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ args >>= _) = _
  rw [inferred]
  show Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _
  rw [CalleeInference.convMatch_none (by simp [Source.Ctx.convTarget, selected])]
  have struct : Γ.structOf f = none := by simp only [Source.Ctx.structOf, selected]
  split
  · rename_i hs; rw [struct] at hs; cases hs
  · split
    · rename_i b' hr
      cases hr.symm.trans selected
      split
      · rename_i ht; rw [typing] at ht; cases ht
      · rfl
    · rename_i h; exact absurd selected (h bfn)

/-- A refused operand refuses the root. -/
theorem inferN_child_refused (op : ModOp)
    (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (child : Typed.inferN (n + 3) Γ a = none ∨
      (∃ r, Typed.inferN (n + 3) Γ a = some r) ∧ Typed.inferN (n + 2) Γ b = none ∨
      (∃ r, Typed.inferN (n + 3) Γ a = some r) ∧
        (∃ r, Typed.inferN (n + 2) Γ b = some r) ∧ Typed.inferN (n + 1) Γ k = none) :
    Typed.inferN (n + 5) Γ (spelling op a b k) = none := by
  refine inferN_builtin_refused selected (.inl ?_)
  rcases child with h | ⟨⟨_, ha⟩, h⟩ | ⟨⟨_, ha⟩, ⟨_, hb⟩, h⟩
  · simp [TypedArgs.inferN, h, bind, Option.bind]
  · simp [TypedArgs.inferN, h, ha, bind, Option.bind]
  · simp [TypedArgs.inferN, h, ha, hb, bind, Option.bind]

/-- Operands that do not all convert to `uint256` (a `bool`, a signed integer, ...) or a
constant zero modulus are refused after all three operands were inferred. -/
theorem inferN_operands_refused (op : ModOp)
    (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (left : Typed.inferN (n + 3) Γ a = some ⟨τa, da⟩)
    (middle : Typed.inferN (n + 2) Γ b = some ⟨τb, db⟩)
    (modulus : Typed.inferN (n + 1) Γ k = some ⟨τk, dk⟩)
    (operands : ([τa, τb, τk].all (·.implicit Γ.isBase Γ.mapFree (.int IntTy.u256)) &&
      !τk.isZeroConst) = false) :
    Typed.inferN (n + 5) Γ (spelling op a b k) = none :=
  inferN_builtin_refused selected (.inr ⟨_, _, inferN_args_three left middle modulus, by
    rw [callTy_three, operands]; rfl⟩)

/-- A modular name with any other number of successfully inferred arguments is refused. -/
theorem inferN_arity_refused (op : ModOp) {args : Syn (.list .expr)} {σs : List STy}
    {dargs : TypedArgs Γ args σs} (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (inferred : TypedArgs.inferN n Γ args = some ⟨σs, dargs⟩) (arity : σs.length ≠ 3) :
    Typed.inferN (n + 1) Γ (.call (.ident op.toStr) (.positional args)) = none :=
  inferN_builtin_refused selected (.inr ⟨_, _, inferred, callTy_arity op arity⟩)

/-! ## Operands by induction -/
/-- Induction-ready operand equation: one exact result at every fuel above the operand's size. -/
def Operand (Γ : Source.Ctx) (a : Syn .expr) (τ : STy) (d : Typed Γ a τ) : Prop :=
  ∀ m, a.nodes.length < m → Typed.inferN m Γ a = some ⟨τ, d⟩

/-- The production wrapper `Typed.infer` reads an operand's result. -/
theorem Operand.infer {d : Typed Γ a τ} (operand : Operand Γ a τ d) :
    Typed.infer Γ a = some ⟨τ, d⟩ := operand _ (Nat.lt_succ_self _)

/-- Three operands make a modular root an operand, so nesting is by induction. -/
theorem Operand.modular (op : ModOp) (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (left : Operand Γ a τa da) (middle : Operand Γ b τb db) (modulus : Operand Γ k τk dk)
    (callType : (builtin op).callTy Γ.isBase Γ.mapFree [τa, τb, τk] = some τ) :
    Operand Γ (spelling op a b k) τ (typed op selected da db dk callType) := by
  intro m size
  rw [spelling_nodes] at size
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
  exact inferN_modular op selected (left _ (by omega)) (middle _ (by omega))
    (modulus _ (by omega)) callType

/-! ## Annotation and evaluation order -/
section Annotation
open Source (Glob Fr)
open Source.FailureExecution (RuntimePlan)
variable {E : Source.Env} {Δ : Source.RCtx} (ea : AnnotatedExpr.Expr E Δ τa)
  (eb : AnnotatedExpr.Expr E Δ τb) (ek : AnnotatedExpr.Expr E Δ τk)

/-- The annotated operand list of a modular root. -/
abbrev operands : AnnotatedExpr.Args E Δ [τa, τb, τk] :=
  .cons ea (.cons eb (.cons ek .nil))

/-- Each operand keeps its slot and its complete annotation, hence its own checked or
unchecked mode; the root carries `checked`. -/
theorem annotated (checked : Bool) (op : ModOp)
    (h : (builtin op).callTy E.isBase E.mapFree [τa, τb, τk] = some τ) :
    let built := AnnotatedExpr.Expr.builtin checked (builtin op) (operands ea eb ek) h
    built.at [0, 0] = some ⟨τa, ea⟩ ∧ built.at [0, 1, 0] = some ⟨τb, eb⟩ ∧
      built.at [0, 1, 1, 0] = some ⟨τk, ek⟩ ∧ built.mode [] = checked ∧
      (∀ path, built.mode (0 :: 0 :: path) = ea.mode path) ∧
      (∀ path, built.mode (0 :: 1 :: 0 :: path) = eb.mode path) ∧
      ∀ path, built.mode (0 :: 1 :: 1 :: 0 :: path) = ek.mode path :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The annotated root over the inferred operand derivations erases to the inferred root. -/
theorem annotated_erase (checked : Bool) (op : ModOp)
    (selected : Γ.resolve op.toStr = some (.builtin (builtin op)))
    (callType : (builtin op).callTy Γ.isBase Γ.mapFree [τa, τb, τk] = some τ)
    (ma mb mk : AnnotatedExpr.Mode) :
    (AnnotatedExpr.Expr.builtin checked (builtin op)
      (operands (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa) ⟨db.toR, mb⟩
        ⟨dk.toR, mk⟩)
      callType).erase = (typed op selected da db dk callType).toR :=
  rfl

/-- A modular root evaluates its arguments first, in the pipeline's order: reversed on the
legacy pipeline, as written on via-IR. -/
theorem evalBuiltin_args (G : Glob E) (F : Fr) (n : Nat) (m : AnnotatedExpr.Mode) (op : ModOp)
    {σs : List STy} (args : Source.RArgs E Δ σs) (τ : STy) (p : RuntimePlan) (known : Bool) :
    ∃ K, AnnotatedExpr.evalBuiltin G F (n + 1) m (builtin op) args τ p known =
      (AnnotatedExpr.Args.eval ⟨args, m⟩ G F n p known (G.pipeline = .legacy)) >>= K := by
  cases op <;> cases hp : G.pipeline <;>
    (apply Exists.intro; rw [AnnotatedExpr.evalBuiltin.eq_def]
     simp only [builtin, hp, AnnotatedExpr.Args.eval, decide_true, decide_false, Bool.or_true,
       Bool.true_or, Bool.and_true, Bool.and_false, reduceCtorEq, ↓reduceIte]; rfl)

/-- Legacy order: the modulus first, then the middle and the left operand, each one helper
fuel unit higher, and the results in written order. -/
theorem args_eval_legacy (G : Glob E) (F : Fr) (n : Nat) (p : RuntimePlan) (known : Bool) :
    (operands ea eb ek).eval G F (n + 4) p known true = (do
      let vs ← (do
        let vs ← (do let vk ← ek.eval G F (n + 1) p known; pure (.cons vk .nil))
        let vb ← eb.eval G F (n + 2) p known; pure (.cons vb vs))
      let va ← ea.eval G F (n + 3) p known; pure (.cons va vs)) := by
  simp only [operands, AnnotatedExpr.Args.eval_cons]; rfl

/-- Via-IR order: left, middle, modulus, as written. -/
theorem args_eval_viaIR (G : Glob E) (F : Fr) (n : Nat) (p : RuntimePlan) (known : Bool) :
    (operands ea eb ek).eval G F (n + 4) p known false = (do
      let va ← ea.eval G F (n + 3) p known
      let vs ← (do
        let vb ← eb.eval G F (n + 2) p known
        let vs ← (do let vk ← ek.eval G F (n + 1) p known; pure (.cons vk .nil))
        pure (.cons vb vs))
      pure (.cons va vs)) := by
  simp only [operands, AnnotatedExpr.Args.eval_cons]; rfl
end Annotation

/-! ## The scalar initializer -/
/-- Source verdicts of a modular initializer `s` in the production context: the unchanged
`T z = s`, the capture `y` read at `uint256`, the capture's own `uint256 y = s`, and `T z = y`
with the same conversion verdict. -/
def InitializerResult (kind : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z y : String) (s : Syn .expr) : Prop :=
  let u := STy.int IntTy.u256
  ScalarDeclResult kind S L z s (u.implicit S.isBase S.mapFree kind.ty) ∧
  (∃ d, Typed.infer (S.at ((y, u) :: L)) (.ident y) = some ⟨u, d⟩) ∧
  (∃ sd, Source.StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (ScalarKind.integer IntTy.u256).elem) none y) (.some s)) =
      some ⟨(y, u) :: L, sd⟩) ∧
  ScalarDeclResult kind S ((y, u) :: L) z (.ident y) (u.implicit S.isBase S.mapFree kind.ty)

/-- The root equation at production fuel decides every declaration reading the initializer. -/
theorem initializer_result (kind : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z y : String) {s : Syn .expr} {d : Typed (S.at L) s (.int IntTy.u256)}
    (root : Typed.infer (S.at L) s = some ⟨.int IntTy.u256, d⟩) :
    InitializerResult kind S L z y s := by
  obtain ⟨dy, captured⟩ := infer_capture S L y (.int IntTy.u256) (Syn.ident y).nodes.length
  exact ⟨kind.decl_result S L z root, ⟨dy, captured⟩,
    (ScalarKind.integer IntTy.u256).infer_decl S L y root, kind.decl_result S _ z captured⟩

/-- A root refused at production fuel refuses every initialized declaration of it. -/
theorem initializer_refused (S : Source.Ctx) (L : List (String × STy)) (z : String)
    {sk : Source.SCtx} (t : Syn .typeName) (l : Option Source.DataLoc) {s : Syn .expr}
    (root : Typed.infer (S.at L) s = none) :
    Source.StmtD.inferSimple S (k := sk) L (.declVar (.varDecl t l z) (.some s)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · simp only [root, Option.bind_none]
    · rfl
  · rfl

variable {T : Tables} {R : CallSpellExt.Registry}

/-- A modular initializer entering capture unchanged: the producer's carrier spells it as the
Source call over the operand spellings, and the root is an operand of the three operand
equations. The actual capture run fixes memo and `Outcome`, which says which branch was taken;
the declaration verdicts are Source facts over the canonical `se` name and describe the emitted
name only on the scalar branch. `S.at L` is not related to `locals` here: that and the slot's
retained-row correspondence are the composition's. -/
theorem capture_modular_initializer (C : Contract) [FreshNames] (kind : ScalarKind)
    (S : Source.Ctx) (L : List (String × STy)) (z : String) (op : ModOp)
    {ea eb ek : RawExpr} {sa sb sk : Syn .expr} {da : Typed (S.at L) sa τa}
    {db : Typed (S.at L) sb τb} {dk : Typed (S.at L) sk τk}
    (ca : Input T R C ea sa) (cb : Input T R C eb sb) (ck : Input T R C ek sk)
    (left : Operand (S.at L) sa τa da) (middle : Operand (S.at L) sb τb db)
    (modulus : Operand (S.at L) sk τk dk)
    (selected : (S.at L).resolve op.toStr = some (.builtin (builtin op)))
    (callType : (builtin op).callTy (S.at L).isBase (S.at L).mapFree [τa, τb, τk] =
      some (.int IntTy.u256))
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.modular op ea eb ek) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.modular op ea eb ek) (spelling op sa sb sk)) ∧
      Operand (S.at L) (spelling op sa sb sk) (.int IntTy.u256)
        (typed op selected da db dk callType) ∧
      memo' = memo ∧ Outcome C (.modular op ea eb ek) locals next out locals' next' ∧
      InitializerResult kind S L z (toString (Var.fresh "se" next)) (spelling op sa sb sk) :=
  let root := Operand.modular op selected left middle modulus callType
  let ⟨same, outcome, _⟩ := captureExpr_success C _ sc locals next memo out locals' next' memo' run
  ⟨⟨.modular op ca cb ck⟩, root, same, outcome, initializer_result kind S L z _ root.infer⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Modular
