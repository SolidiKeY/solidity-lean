import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.RegisteredCalls
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-!
Source child inference for scalar initializers `T z = f(args)` whose root is the unregistered
`Input.call f args` (`R.claims f = false`): internal function calls and identifier builtins.
The root equation of the actual `Source.Typed.inferN` is derived at the fuel `Typed.infer`
selects, in the context `S.at L`, for the canonical spelling. Arguments enter only through
`Children`: one named equation per position, in order, at the predecessor fuel the call passes
it. Callee selection, the builtin lookup and the conversion checks are local facts of the live
context, not assumptions about the root. `addmod`/`mulmod` belong to the modular part: their
producer input is `Input.modular`, so no hypothesis here mentions them.
These facts do not assert decoding success or `Solidity.Goals.lowerLoopsCorrect`.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Call

open Source (Syn STy Typed TypedArgs)
open CalleeInference CalleeSelection CallSpellExt Capture

abbrev RawArgs := List (RawExpr × Syn .expr)

/-- The canonical positional spelling of `Input.call`, in argument order. -/
def spelled (args : RawArgs) : Syn (.list .expr) := args.foldr (fun p ts => .cons p.2 ts) .nil
/-- The canonical root spelling of an unregistered call. -/
def root (f : String) (args : RawArgs) : Syn .expr := .call (.ident f) (.positional (spelled args))
/-- The fuel `Typed.infer` passes to the root's argument list. -/
def listFuel (args : RawArgs) : Nat := (spelled args).nodes.length + 3

theorem argExprs_spelled (args : RawArgs) : argExprs (spelled args) = args.map Prod.snd := by
  induction args with
  | nil => simp [spelled, argExprs]
  | cons p args ih => simpa [spelled, argExprs] using ih

theorem infer_root (Γ : Source.Ctx) (f : String) (args : RawArgs) :
    Typed.infer Γ (root f args) = Typed.inferN (listFuel args + 1) Γ (root f args) := by
  unfold Typed.infer root listFuel; rw [call_nodes]

/-- The producer's carrier and registered decoder agree on the root spelling. -/
theorem root_input {T : Tables} {R : Registry} (C : Contract) (f : String) (args : RawArgs)
    (claims : R.claims f = false)
    (children : ∀ i : Fin args.length, Input T R C (args[i]).1 (args[i]).2) :
    Nonempty (Input T R C (.call f (args.map Prod.fst)) (root f args)) :=
  ⟨.call f claims children⟩

variable {Γ : Source.Ctx} {n : Nat} {f : String} {args : RawArgs} {σs ps rs : List STy}
  {d : Source.Decl}

/-- The named local child equations: position `i` infers `σs[i]` at the fuel `n - 1 - i` that
a list inferred at fuel `n` passes it. Nothing is said about the root. -/
structure Children (Γ : Source.Ctx) (n : Nat) (args : RawArgs) (σs : List STy) : Prop where
  arity : σs.length = args.length
  fuel : args.length < n
  child : ∀ i a σ, (args.map Prod.snd)[i]? = some a → σs[i]? = some σ →
    ∃ d, Typed.inferN (n - 1 - i) Γ a = some ⟨σ, d⟩

/-- At `Typed.infer`'s fuel the list always has enough fuel; only the equations remain. -/
theorem Children.atInfer (arity : σs.length = args.length)
    (child : ∀ i a σ, (args.map Prod.snd)[i]? = some a → σs[i]? = some σ →
      ∃ d, Typed.inferN ((spelled args).nodes.length + 2 - i) Γ a = some ⟨σ, d⟩) :
    Children Γ (listFuel args) args σs :=
  ⟨arity, by
    have := argExprs_length_lt (spelled args)
    rw [argExprs_spelled, List.length_map] at this; unfold listFuel; omega,
   fun i a σ ha hσ => child i a σ ha hσ⟩

/-- The child equations assemble the actual argument-list result, order preserved. -/
theorem Children.typed (ch : Children Γ n args σs) :
    ∃ da, TypedArgs.inferN n Γ (spelled args) = some ⟨σs, da⟩ :=
  argsN_of_each (by rw [argExprs_spelled, List.length_map]; exact ch.fuel)
    (by rw [argExprs_spelled, List.length_map]; exact ch.arity)
    (by rw [argExprs_spelled]; exact ch.child)

/-- A child refused at its own fuel refuses the root, whatever the callee. -/
theorem child_refused {i : Nat} {a : Syn .expr} (ha : (args.map Prod.snd)[i]? = some a)
    (refused : Typed.inferN (n - 1 - i) Γ a = none) :
    Typed.inferN (n + 1) Γ (root f args) = none :=
  inferN_call_fail_at (by rw [argExprs_spelled]; exact ha) refused

/-! ## Internal calls -/

/-- The selected overload converts every argument implicitly to its parameter. -/
theorem selected_fit (hsel : (Γ.functions f).filter (fits Γ σs) = [d])
    (hsig : d.fnSig Γ.env = some (ps, rs)) : Source.argsFit Γ.isBase Γ.mapFree σs ps = true := by
  have h := (List.mem_filter.mp (hsel ▸ List.mem_singleton_self d)).2
  simpa only [fits, hsig] using h

/-- **Internal call**: a singleton overload filter in the live context selects the callee,
and the root infers its return type with the `Typed.callInternal` derivation. -/
theorem inferN_internal (ch : Children Γ n args σs)
    (hsel : (Γ.functions f).filter (fits Γ σs) = [d]) (hsig : d.fnSig Γ.env = some (ps, rs)) :
    ∃ da, TypedArgs.inferN n Γ (spelled args) = some ⟨σs, da⟩ ∧
      Typed.inferN (n + 1) Γ (root f args) = some ⟨STy.ret rs, typedCall da hsel hsig⟩ :=
  let ⟨da, h⟩ := ch.typed; ⟨da, h, inferN_call_selected h hsel hsig⟩

/-- Unknown, ambiguous or arity-mismatched callee: no singleton overload, no result. -/
theorem inferN_unselected (ch : Children Γ n args σs) (other : NotOther Γ f)
    (unselected : ∀ o, (Γ.functions f).filter (fits Γ σs) ≠ [o]) :
    Typed.inferN (n + 1) Γ (root f args) = none :=
  let ⟨_, h⟩ := ch.typed; inferN_call_none h other unselected

/-- An unresolved name is refused before overload selection, with or without arguments. -/
theorem unknown_refused (unknown : Γ.resolve f = none) :
    Typed.inferN (n + 1) Γ (root f args) = none := by
  cases h : TypedArgs.inferN n Γ (spelled args) with
  | none => exact inferN_call_args_none h
  | some r =>
    refine inferN_call_none (da := r.2) h ⟨?_, ?_, fun b hb => by rw [unknown] at hb; cases hb⟩
      fun o ho => ?_
    · simp only [Source.Ctx.convTarget, unknown]
    · simp only [Source.Ctx.structOf, unknown]
    · simp only [Source.Ctx.functions, unknown, List.filter_nil] at ho; cases ho

/-- Two accepting overloads are ambiguous. -/
theorem ambiguous_refused {d₁ d₂ : Source.Decl} {rest : List Source.Decl}
    (ch : Children Γ n args σs)
    (several : (Γ.functions f).filter (fits Γ σs) = d₁ :: d₂ :: rest) :
    Typed.inferN (n + 1) Γ (root f args) = none :=
  inferN_unselected ch
    (notOther_of_functions (List.mem_filter.mp (several ▸ List.mem_cons_self)).1)
    fun o ho => by rw [several] at ho; cases ho

/-- No candidate of the argument count: the arity mismatch is refused. -/
theorem arity_refused (ch : Children Γ n args σs) (other : NotOther Γ f)
    (arity : ∀ o ∈ Γ.functions f, ∀ ps rs, o.fnSig Γ.env = some (ps, rs) →
      ps.length ≠ args.length) :
    Typed.inferN (n + 1) Γ (root f args) = none := by
  refine inferN_unselected ch other fun o ho => ?_
  obtain ⟨member, fit⟩ := List.mem_filter.mp (ho ▸ List.mem_singleton_self o)
  unfold fits at fit
  split at fit
  · rename_i ps rs sig
    simp only [Source.argsFit, Bool.and_eq_true, beq_iff_eq] at fit
    exact arity o member ps rs sig (fit.1.symm.trans ch.arity)
  · cases fit

/-! ## Identifier builtins -/

/-- **Identifier builtin**: a name the live context resolves to an admitted builtin infers
the builtin's own result type from the argument types; no declaration competes. -/
theorem inferN_builtin {b : Source.Builtin} {feature : String} {τ : STy}
    (ch : Children Γ n args σs) (hr : Γ.resolve f = some (.builtin b))
    (hst : b.status = .admitted feature) (hτ : b.callTy Γ.isBase Γ.mapFree σs = some τ) :
    ∃ da, TypedArgs.inferN n Γ (spelled args) = some ⟨σs, da⟩ ∧
      Typed.inferN (n + 1) Γ (root f args) = some ⟨τ, .builtinCall hr hst da hτ⟩ := by
  obtain ⟨da, hargs⟩ := ch.typed
  refine ⟨da, hargs, ?_⟩
  unfold root
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ _ >>= _) = _
  rw [hargs]
  show Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _
  rw [convMatch_none (by simp only [Source.Ctx.convTarget, hr])]
  split
  · rename_i hs; simp only [Source.Ctx.structOf, hr] at hs; cases hs
  · split
    · rename_i b' hr'
      cases Option.some.inj (hr'.symm.trans hr)
      split
      · rename_i feature' τ' hst' hτ'
        cases hst'.symm.trans hst; cases hτ'.symm.trans hτ; rfl
      · rename_i no; exact absurd hτ (no feature τ hst)
    · rename_i no; exact absurd hr (no b)

/-- A builtin refusing the argument types (count or conversion) refuses the root. -/
theorem builtin_refused {b : Source.Builtin} (ch : Children Γ n args σs)
    (hr : Γ.resolve f = some (.builtin b))
    (refused : b.callTy Γ.isBase Γ.mapFree σs = none) :
    Typed.inferN (n + 1) Γ (root f args) = none := by
  obtain ⟨da, hargs⟩ := ch.typed
  unfold root
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ _ >>= _) = _
  rw [hargs]
  show Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _
  rw [convMatch_none (by simp only [Source.Ctx.convTarget, hr])]
  split
  · rename_i hs; simp only [Source.Ctx.structOf, hr] at hs; cases hs
  · split
    · rename_i b' hr'
      cases Option.some.inj (hr'.symm.trans hr)
      split
      · rename_i hτ'; cases hτ'.symm.trans refused
      · rfl
    · rename_i no; exact absurd hr (no b)

/-! ## Annotation: order, implicit conversions and child modes -/

open AnnotatedExpr in
/-- The annotated internal call over annotated children whose terms are the inferred
arguments is the inferred root: its term is the root derivation's resolved term, built by
the selected parameters' implicit conversions; every child occurrence, with its own mode,
sits under slot 0 in argument order; only the root carries `checked`. -/
theorem internal_annotation {ts : Syn (.list .expr)} (da : TypedArgs Γ ts σs)
    (hsel : (Γ.functions f).filter (fits Γ σs) = [d]) (hsig : d.fnSig Γ.env = some (ps, rs))
    (checked : Bool) (children : AnnotatedExpr.Args Γ.env Γ.tys σs) (terms : children.term = da.toR) :
    let e := Expr.internalCall checked d hsig (children.convert ps (selected_fit hsel hsig))
    e.term = (typedCall da hsel hsig).toR ∧ e.mode [] = checked ∧
      ∀ path, e.at (0 :: path) = children.at path := by
  obtain ⟨term, mode⟩ := children
  cases terms
  exact ⟨rfl, rfl, fun path => (Expr.internalCall_at ..).trans (Args.convert_at ..)⟩

open AnnotatedExpr in
/-- The annotated builtin keeps the unconverted argument container: the builtin's own
conversions stay inside its evaluation (`Expr.eval_builtin`). -/
theorem builtin_annotation {ts : Syn (.list .expr)} {b : Source.Builtin} {feature : String}
    {τ : STy} (da : TypedArgs Γ ts σs) (hr : Γ.resolve f = some (.builtin b))
    (hst : b.status = .admitted feature) (hτ : b.callTy Γ.isBase Γ.mapFree σs = some τ)
    (checked : Bool) (children : AnnotatedExpr.Args Γ.env Γ.tys σs) (terms : children.term = da.toR) :
    let e := Expr.builtin checked b children hτ
    e.term = (Typed.builtinCall hr hst da hτ).toR ∧ e.mode [] = checked ∧
      e.mode.child 0 = children.mode := by
  obtain ⟨term, mode⟩ := children
  cases terms
  exact ⟨rfl, rfl, rfl⟩

/-! ## The scalar declaration -/

/-- No elementary scalar declaration accepts a tuple: zero or several returns are refused. -/
theorem tuple_refused (k : ScalarKind) (isBase mapFree) (rs : List STy) :
    (STy.tuple rs).implicit isBase mapFree k.ty = false := by
  rcases k with _ | _ | (_ | _) | _ <;> rfl

theorem ret_tuple : ∀ {rs : List STy}, rs.length ≠ 1 → STy.ret rs = .tuple rs
  | [], _ | _ :: _ :: _, _ => rfl
  | [_], h => absurd rfl h

variable (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy)) (z : String)

/-- **Internal initializer**: `T z = f(args)` at the production context and `Typed.infer`'s
fuel. The declaration's verdict is the conversion of the callee's return type alone. -/
theorem internal_initializer (ch : Children (S.at L) (listFuel args) args σs)
    (hsel : ((S.at L).functions f).filter (fits (S.at L) σs) = [d])
    (hsig : d.fnSig (S.at L).env = some (ps, rs)) :
    (∃ da, Typed.infer (S.at L) (root f args) = some ⟨STy.ret rs, typedCall da hsel hsig⟩) ∧
    ScalarDeclResult k S L z (root f args) ((STy.ret rs).implicit S.isBase S.mapFree k.ty) := by
  obtain ⟨da, _, h⟩ := inferN_internal ch hsel hsig
  rw [← infer_root] at h
  exact ⟨⟨da, h⟩, k.decl_result S L z h⟩

/-- **Name and overload resolution** (e2b): in an assembled `Callee.withFunctions` scope the
model alias selects its unshadowed entry, whose retained return slots type the root. -/
theorem alias_initializer {T : Tables} {R : Registry} {scope : String}
    {leadingParts : Syn (.list (.part false))} {fs : List (Name × FunDecl)} {u : Syn .unit}
    {a : Name} {fd : FunDecl} {source : SourceFunction} {index : Nat}
    (h : Callee.withFunctions T R scope leadingParts fs = some u) (henv : S.env = u.env)
    (hsc : S.scope = some scope) (hl : Semantics.lookupBy a fs = some fd)
    (hf : CalleeAliases.firstIndex a fs = some index) (hs : fd.sourceDecl = some source)
    (hne : source.name ≠ "") (hloc : (L.map Prod.fst).idxOf? source.name = none)
    (hcall : callable fd = true) (hps : Callee.Slots fd.widths fd.params ps)
    (hfit : Source.argsFit S.isBase S.mapFree σs ps = true)
    (hothers : OthersReject S.isBase S.mapFree σs fs source.name index)
    (hpre : PrefixRejects (S.at L) σs scope leadingParts source.name)
    (ch : Children (S.at L) (listFuel args) args σs) :
    ∃ rs, Callee.Slots fd.widths fd.rets rs ∧
      (∃ d, Typed.infer (S.at L) (root source.name args) = some ⟨STy.ret rs, d⟩) ∧
      ScalarDeclResult k S L z (root source.name args)
        ((STy.ret rs).implicit S.isBase S.mapFree k.ty) := by
  obtain ⟨_, rs, _, slots, _, _, _, inferred⟩ :=
    alias_infer (Γ := S.at L) (args := spelled args) h henv hsc hl hf hs hne hloc hcall hps hfit
      hothers hpre (by rw [argExprs_spelled, List.length_map]; exact ch.arity)
      fun i e σ hi hσ => by
        have := ch.child i e σ (by rw [← argExprs_spelled]; exact hi) hσ
        rwa [show listFuel args - 1 - i = (spelled args).nodes.length + 2 - i from by
          unfold listFuel; omega] at this
  exact ⟨rs, slots, ⟨_, inferred⟩, k.decl_result S L z inferred⟩

/-- Zero or several returns at a scalar declaration: the call infers, the declaration is refused. -/
theorem internal_returns_refused (ch : Children (S.at L) (listFuel args) args σs)
    (hsel : ((S.at L).functions f).filter (fits (S.at L) σs) = [d])
    (hsig : d.fnSig (S.at L).env = some (ps, rs)) (returns : rs.length ≠ 1) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (root f args))) = none := by
  have result := (internal_initializer k S L z ch hsel hsig).2
  rw [ret_tuple returns, tuple_refused] at result
  exact result.refused

/-- **Builtin initializer**: the same declaration verdict over the builtin's result type. -/
theorem builtin_initializer {b : Source.Builtin} {feature : String} {τ : STy}
    (ch : Children (S.at L) (listFuel args) args σs)
    (hr : (S.at L).resolve f = some (.builtin b)) (hst : b.status = .admitted feature)
    (hτ : b.callTy (S.at L).isBase (S.at L).mapFree σs = some τ) :
    (∃ da, Typed.infer (S.at L) (root f args) = some ⟨τ, .builtinCall hr hst da hτ⟩) ∧
    ScalarDeclResult k S L z (root f args) (τ.implicit S.isBase S.mapFree k.ty) := by
  obtain ⟨da, _, h⟩ := inferN_builtin ch hr hst hτ
  rw [← infer_root] at h
  exact ⟨⟨da, h⟩, k.decl_result S L z h⟩

/-- A root refused by Source refuses the unchanged declaration; no capture can repair it. -/
theorem root_refused_decl {a : Syn .expr} (refused : Typed.infer (S.at L) a = none) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · simp only [refused, Option.bind_none]
    · rfl
  · rfl

/-- What an actual capture run of the unchanged initializer fixes once its root has Source
type `σ`: the exact producer outcome, and the verdict of `T z = …` both as written and over
any name the capture returns, whose slot has the initializer's own type. -/
def CaptureResult (C : Contract) [FreshNames] (e : RawExpr) (a : Syn .expr) (σ : STy)
    (locals : ECtx) (next : Nat) (out : SProg C × RawExpr) (locals1 : ECtx) (next1 : Nat) : Prop :=
  Outcome C e locals next out locals1 next1 ∧
  ScalarDeclResult k S L z a (σ.implicit S.isBase S.mapFree k.ty) ∧
  ∀ y, out.2 = .name y →
    (∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩) ∧
    (∀ j : ScalarKind, j.ty = σ → ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem j.elem) none y) (.some a)) = some ⟨(y, σ) :: L, sd⟩) ∧
    ScalarDeclResult k S ((y, σ) :: L) z (.ident y) (σ.implicit S.isBase S.mapFree k.ty)

private theorem capture_result (C : Contract) [FreshNames] {e : RawExpr} {a : Syn .expr}
    {σ : STy} {d : Typed (S.at L) a σ} (child : Typed.infer (S.at L) a = some ⟨σ, d⟩)
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ CaptureResult k S L z C e a σ locals next out locals1 next1 := by
  obtain ⟨memoEq, outcome, _⟩ := captureExpr_success C e sc locals next memo out locals1 next1 memo1 run
  refine ⟨memoEq, outcome, k.decl_result S L z child, fun y _ => ?_⟩
  obtain ⟨d1, captured⟩ := infer_capture S L y σ (Syn.ident y).nodes.length
  exact ⟨⟨d1, captured⟩, by rintro j rfl; exact j.infer_decl S L y child,
    k.decl_result S _ z captured⟩

variable (C : Contract) [FreshNames]

/-- **Unchanged capture of an internal-call initializer**: the root equation comes from the
child equations and the live selection, never from the run; the run fixes the outcome. -/
theorem capture_internal (ch : Children (S.at L) (listFuel args) args σs)
    (hsel : ((S.at L).functions f).filter (fits (S.at L) σs) = [d])
    (hsig : d.fnSig (S.at L).env = some (ps, rs))
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call f (args.map Prod.fst)) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ CaptureResult k S L z C (.call f (args.map Prod.fst)) (root f args)
      (STy.ret rs) locals next out locals1 next1 :=
  let ⟨_, h⟩ := (internal_initializer k S L z ch hsel hsig).1
  capture_result k S L z C h run

/-- **Unchanged capture of a builtin initializer**, under the same reading. -/
theorem capture_builtin {b : Source.Builtin} {feature : String} {τ : STy}
    (ch : Children (S.at L) (listFuel args) args σs)
    (hr : (S.at L).resolve f = some (.builtin b)) (hst : b.status = .admitted feature)
    (hτ : b.callTy (S.at L).isBase (S.at L).mapFree σs = some τ)
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call f (args.map Prod.fst)) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ CaptureResult k S L z C (.call f (args.map Prod.fst)) (root f args)
      τ locals next out locals1 next1 :=
  let ⟨_, h⟩ := (builtin_initializer k S L z ch hr hst hτ).1
  capture_result k S L z C h run

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Call
