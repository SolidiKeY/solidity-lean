import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Access
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.RegisteredCalls
import Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation

/-! Source child inference for non-name scalar initializers `T z = e` whose root is
(a) `Input.existing` over a claimed (registered) call whose registry spelling is a positional
Source call `g(ts)`, or (b) `Input.named`, a named struct construction whose ordered positional
call the producer selects. The root `Typed.infer` equation is derived at `S.at L`, the
registry's (or the ordered call's) own spelling and `Typed.infer`'s fuel. The Source arguments
`ts` enter only through `Children`: one named equation per position, in order, at the fuel the
call passes it. The raw claimed arguments stay opaque, kept by the registry equation and the
landed `Registered` record. A struct result at an elementary scalar declaration is derived as
the Source refusal. No root equation, `InferCompleteT`, faithfulness, decoding or
correspondence is assumed; `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Registered

open Source (Syn STy Typed TypedArgs)
open CalleeInference CalleeSelection CallSpellExt Capture

/-- The positional Source call treated here. -/
abbrev root (g : String) (ts : Syn (.list .expr)) : Syn .expr := .call (.ident g) (.positional ts)
/-- The fuel `Typed.infer` passes to the root's argument list. -/
abbrev listFuel (ts : Syn (.list .expr)) : Nat := ts.nodes.length + 3
/-- The declaration-ordered raw arguments of `f({ns: args})`, zero-padded as the producer does. -/
abbrev ordered (C : Contract) (f : String) (ns : List String) (args : List RawExpr) : List RawExpr :=
  ((C.structFields f).map (·.1)).map fun g => (Semantics.lookupBy g (ns.zip args)).getD (.num 0)

variable {T : Tables} {R : Registry} {Γ : Source.Ctx} {f g : String} {raw : List RawExpr}
  {ts : Syn (.list .expr)} {σs ps rs : List STy} {d : Source.Decl} {c : CallSpelling}

theorem infer_root (Γ : Source.Ctx) (g : String) (ts : Syn (.list .expr)) :
    Typed.infer Γ (root g ts) = Typed.inferN (listFuel ts + 1) Γ (root g ts) := by
  unfold Typed.infer root listFuel; rw [call_nodes]

/-- A claimed call has exactly the registry's spelling, carried by `Input.existing`. -/
theorem claimed_root (C : Contract) {s : Syn .expr} (selected : R.lookup f = some c)
    (spelled : c.spell raw = some s) :
    Nonempty (Input T R C (.call f raw) s) ∧ Calls.expr T R (.call f raw) = some s ∧
      ∀ t, ExprX T R (.call f raw) t → t = s :=
  have h : ExprX T R (.call f raw) s := .claimed selected spelled
  ⟨⟨.existing h⟩, Calls.of_spelling h,
    fun _ ht => Option.some.inj ((Calls.of_spelling ht).symm.trans (Calls.of_spelling h))⟩

/-- The ordered call is the landed first-match selection (`namedOrigin`, zero-padded). -/
theorem ordered_selections (C : Contract) (f : String) (ns : List String) (args : List RawExpr) :
    ordered C f ns args = (RegisteredAnnotation.namedSelections ns args
      ((C.structFields f).map (·.1))).map Prod.snd :=
  (RegisteredAnnotation.namedSelections_values ns args _).symm

/-- A successful named hoist runs its callback on exactly the ordered call; its guards
give the `Input.named` carrier over any carrier of that call. -/
theorem named_root (C : Contract) [FreshNames] {rc : ElabRec C} {ns : List String}
    {args : List RawExpr} {sc st st' m m' out} {t : Syn .expr}
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (child : Input T R C (.call f (ordered C f ns args)) t) :
    rc.hoist (.call f (ordered C f ns args)) sc st m = .ok ((out, st'), m') ∧
      Nonempty (Input T R C (.named f ns args) t) :=
  ⟨((named_run C rc f ns args sc st st' m m' out).mp run).2.2.2, Input.named_of_run C run child⟩

/-- Position `i` of the Source arguments infers `σs[i]` at the fuel the root passes it. -/
structure Children (Γ : Source.Ctx) (ts : Syn (.list .expr)) (σs : List STy) : Prop where
  arity : σs.length = (argExprs ts).length
  child : ∀ i a σ, (argExprs ts)[i]? = some a → σs[i]? = some σ →
    ∃ d, Typed.inferN (ts.nodes.length + 2 - i) Γ a = some ⟨σ, d⟩

/-- The child equations assemble the actual argument-list result, order preserved. -/
theorem Children.typed (ch : Children Γ ts σs) :
    ∃ da, TypedArgs.inferN (listFuel ts) Γ ts = some ⟨σs, da⟩ :=
  argsN_of_each (by have := argExprs_length_lt ts; unfold listFuel; omega) ch.arity ch.child

/-- A child refused at its own fuel refuses the root, whatever the callee. -/
theorem child_refused {i : Nat} {a : Syn .expr} (ha : (argExprs ts)[i]? = some a)
    (refused : Typed.inferN (ts.nodes.length + 2 - i) Γ a = none) :
    Typed.infer Γ (root g ts) = none :=
  (infer_root Γ g ts).trans (inferN_call_fail_at ha refused)

/-- Builtin callee: the live admitted builtin types the root by its own `callTy`. -/
theorem infer_builtin {b : Source.Builtin} {feature : String} {τ : STy} (ch : Children Γ ts σs)
    (hr : Γ.resolve g = some (.builtin b)) (hst : b.status = .admitted feature)
    (hτ : b.callTy Γ.isBase Γ.mapFree σs = some τ) :
    ∃ da, TypedArgs.inferN (listFuel ts) Γ ts = some ⟨σs, da⟩ ∧
      Typed.infer Γ (root g ts) = some ⟨τ, .builtinCall hr hst da hτ⟩ :=
  let ⟨da, h⟩ := ch.typed
  ⟨da, h, (infer_root Γ g ts).trans (Normalize.inferN_builtin h hr hst hτ)⟩

/-- Internal callee: the live singleton overload types the root, arguments in order. -/
theorem infer_internal (ch : Children Γ ts σs)
    (hsel : (Γ.functions g).filter (fits Γ σs) = [d]) (hsig : d.fnSig Γ.env = some (ps, rs)) :
    ∃ da, TypedArgs.inferN (listFuel ts) Γ ts = some ⟨σs, da⟩ ∧
      Typed.infer Γ (root g ts) = some ⟨STy.ret rs, typedCall da hsel hsig⟩ :=
  let ⟨da, h⟩ := ch.typed
  ⟨da, h, (infer_root Γ g ts).trans (inferN_call_selected h hsel hsig)⟩

/-- Struct constructor: declaration lookup and the member-fit guard type a memory struct. -/
theorem infer_struct {dn : Source.DeclName} {fs : List (String × STy)} (ch : Children Γ ts σs)
    (hc : Γ.convTarget g = none) (hs : Γ.structOf g = some dn)
    (hf : Γ.env.structFields dn .memory = some fs)
    (hfit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true) :
    ∃ da, TypedArgs.inferN (listFuel ts) Γ ts = some ⟨σs, da⟩ ∧
      Typed.infer Γ (root g ts) = some ⟨.struct .memory dn, .structNew hs hf da hfit⟩ :=
  let ⟨da, h⟩ := ch.typed
  ⟨da, h, (infer_root Γ g ts).trans (Normalize.inferN_structNew h hc hs hf hfit)⟩

/-- No singleton overload (unknown, ambiguous, wrong arity or ill-fitting): refused. -/
theorem internal_refused (ch : Children Γ ts σs) (other : NotOther Γ g)
    (unselected : ∀ o, (Γ.functions g).filter (fits Γ σs) ≠ [o]) :
    Typed.infer Γ (root g ts) = none :=
  let ⟨_, h⟩ := ch.typed
  (infer_root Γ g ts).trans (inferN_call_none h other unselected)

/-- Struct and builtin refusals of the actual dispatch, after successful argument inference. -/
private theorem dispatch_refused {n : Nat} {da : TypedArgs Γ ts σs}
    (hargs : TypedArgs.inferN n Γ ts = some ⟨σs, da⟩) (hc : Γ.convTarget g = none)
    {r} (run : Typed.inferN (n + 1) Γ (root g ts) = r) :
    (∀ dn, Γ.structOf g = some dn →
      (∀ fs, Γ.env.structFields dn .memory = some fs →
        Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = false) → r = none) ∧
    (∀ b, Γ.resolve g = some (.builtin b) → b.callTy Γ.isBase Γ.mapFree σs = none →
      r = none) := by
  unfold root at run
  rw [Typed.inferN] at run
  change (TypedArgs.inferN n Γ _ >>= _) = _ at run
  rw [hargs] at run
  change Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _ at run
  rw [convMatch_none hc] at run
  refine ⟨fun dn hs unfit => ?_, fun b hr untyped => ?_⟩
  · split at run
    · rename_i dn' hs'
      cases Option.some.inj (hs'.symm.trans hs)
      split at run
      · rename_i fs hf
        simp only [unfit fs hf, Bool.false_eq_true, ↓reduceDIte] at run
        exact run.symm
      · exact run.symm
    · rename_i hs'; cases hs'.symm.trans hs
  · split at run
    · rename_i dn hs
      simp only [Source.Ctx.structOf, hr] at hs; cases hs
    · split at run
      · rename_i b' hr'
        cases Option.some.inj (hr'.symm.trans hr)
        split at run
        · rename_i hτ; cases hτ.symm.trans untyped
        · exact run.symm
      · rename_i no; exact absurd hr (no b)

/-- Struct refusal: the inferred argument types do not fit the declared members. -/
theorem struct_refused {dn : Source.DeclName} (ch : Children Γ ts σs)
    (hc : Γ.convTarget g = none) (hs : Γ.structOf g = some dn)
    (unfit : ∀ fs, Γ.env.structFields dn .memory = some fs →
      Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = false) :
    Typed.infer Γ (root g ts) = none :=
  let ⟨_, h⟩ := ch.typed
  (infer_root Γ g ts).trans ((dispatch_refused h hc rfl).1 dn hs unfit)

/-- Wrong arity at a struct constructor is a member-fit refusal. -/
theorem struct_arity_refused {dn : Source.DeclName} (ch : Children Γ ts σs)
    (hc : Γ.convTarget g = none) (hs : Γ.structOf g = some dn)
    (arity : ∀ fs, Γ.env.structFields dn .memory = some fs → fs.length ≠ (argExprs ts).length) :
    Typed.infer Γ (root g ts) = none :=
  struct_refused ch hc hs fun fs hf => by
    cases fit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) with
    | false => rfl
    | true =>
      simp only [Source.argsFit, Bool.and_eq_true, beq_iff_eq, List.length_map] at fit
      exact absurd (fit.1.symm.trans ch.arity) (arity fs hf)

/-- Builtin refusal: the builtin rejects the argument types (count or conversion). -/
theorem builtin_refused {b : Source.Builtin} (ch : Children Γ ts σs)
    (hr : Γ.resolve g = some (.builtin b))
    (untyped : b.callTy Γ.isBase Γ.mapFree σs = none) :
    Typed.infer Γ (root g ts) = none :=
  let ⟨_, h⟩ := ch.typed
  (infer_root Γ g ts).trans
    ((dispatch_refused h (by simp only [Source.Ctx.convTarget, hr]) rfl).2 b hr untyped)

/-- No elementary scalar declaration accepts a struct, at any location. -/
theorem struct_scalar_refused (k : ScalarKind) (isBase mapFree) (l : Source.DataLoc)
    (dn : Source.DeclName) : (STy.struct l dn).implicit isBase mapFree k.ty = false := by
  rcases k with _ | _ | (_ | _) | _ <;> rfl

/-- A root refused by Source refuses the unchanged declaration; no capture can repair it. -/
theorem root_refused_decl (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) {a : Syn .expr} (refused : Typed.infer (S.at L) a = none) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · simp only [refused, Option.bind_none]
    · rfl
  · rfl

variable (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy)) (z : String)

/-- The carrier, the root equation and the actual Source verdict on `T z = a`. -/
def ScalarInit (T : Tables) (R : Registry) (C : Contract) (e : RawExpr) (a : Syn .expr)
    {τ : STy} (dt : Typed (S.at L) a τ) : Prop :=
  Nonempty (Input T R C e a) ∧ Typed.infer (S.at L) a = some ⟨τ, dt⟩ ∧
    ScalarDeclResult k S L z a (τ.implicit S.isBase S.mapFree k.ty)

variable (C : Contract) {b : Source.Builtin} {feature : String} {τ : STy}
  {dn : Source.DeclName} {fs : List (String × STy)}

/-- **Registered builtin call** `T z = f(raw)` spelled `g(ts)`: capture entry, root equation,
verdict, and the landed `Registered` record annotated at a caller-supplied argument mode. -/
theorem scalarInit_builtin [FreshNames] {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call f raw) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (selected : R.lookup f = some c) (spelled : c.spell raw = some (root g ts))
    (ch : Children (S.at L) ts σs) (hr : (S.at L).resolve g = some (.builtin b))
    (hst : b.status = .admitted feature)
    (hτ : b.callTy (S.at L).isBase (S.at L).mapFree σs = some τ)
    (checked : Bool) (rawMode argumentMode : AnnotatedExpr.Mode) :
    ∃ da : TypedArgs (S.at L) ts σs,
      (memo1 = memo ∧ Outcome C (.call f raw) locals next out locals1 next1) ∧
      ScalarInit k S L z T R C (.call f raw) (root g ts) (.builtinCall hr hst da hτ) ∧
      let built := AnnotatedExpr.Expr.builtin checked b ⟨da.toR, argumentMode⟩ hτ
      (RegisteredAnnotation.Registered.infer T R (S.at L) f raw (listFuel ts + 1) rawMode).map
        (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
          some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr (S.at L).env (S.at L).tys τ) :=
  let ⟨da, ha, h⟩ := infer_builtin ch hr hst hτ
  ⟨da, entry C run, ⟨(claimed_root C selected spelled).1, h, k.decl_result S L z h⟩,
    RegisteredAnnotation.Registered.infer_builtin selected spelled ha hr hst hτ rawMode
      argumentMode checked⟩

/-- **Registered internal call**: the selected overload's return slots type the root. -/
theorem scalarInit_internal [FreshNames] {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call f raw) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (selected : R.lookup f = some c) (spelled : c.spell raw = some (root g ts))
    (ch : Children (S.at L) ts σs)
    (hsel : ((S.at L).functions g).filter (fits (S.at L) σs) = [d])
    (hsig : d.fnSig (S.at L).env = some (ps, rs)) (rawMode m : AnnotatedExpr.Mode) :
    ∃ da : TypedArgs (S.at L) ts σs,
      (memo1 = memo ∧ Outcome C (.call f raw) locals next out locals1 next1) ∧
      ScalarInit k S L z T R C (.call f raw) (root g ts) (typedCall da hsel hsig) ∧
      (RegisteredAnnotation.Registered.infer T R (S.at L) f raw (listFuel ts + 1) rawMode).map
        (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) =
          some (⟨STy.ret rs, ⟨(typedCall da hsel hsig).toR, m⟩⟩ :
            Σ τ, AnnotatedExpr.Expr (S.at L).env (S.at L).tys τ) :=
  let ⟨da, ha, h⟩ := infer_internal ch hsel hsig
  ⟨da, entry C run, ⟨(claimed_root C selected spelled).1, h, k.decl_result S L z h⟩,
    RegisteredAnnotation.Registered.infer_internal selected spelled ha hsel hsig rawMode m⟩

omit k z in
/-- A struct root at an elementary scalar declaration: Source infers the constructor and
then refuses the declaration at the conversion check. Derived, not assumed. -/
theorem struct_decl_refused (k : ScalarKind) (z : String) (ch : Children (S.at L) ts σs)
    (hc : (S.at L).convTarget g = none) (hs : (S.at L).structOf g = some dn)
    (hf : (S.at L).env.structFields dn .memory = some fs)
    (hfit : Source.argsFit (S.at L).isBase (S.at L).mapFree σs (fs.map Prod.snd) = true) :
    ∃ da : TypedArgs (S.at L) ts σs,
      Typed.infer (S.at L) (root g ts) = some ⟨.struct .memory dn, .structNew hs hf da hfit⟩ ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none z) (.some (root g ts))) = none := by
  obtain ⟨da, _, h⟩ := infer_struct ch hc hs hf hfit
  have result := k.decl_result S L z h
  rw [struct_scalar_refused] at result
  exact ⟨da, h, result.refused⟩

/-- **Registered struct constructor** at a scalar declaration: spelled, inferred, refused. -/
theorem scalarInit_struct_refused (selected : R.lookup f = some c)
    (spelled : c.spell raw = some (root g ts)) (ch : Children (S.at L) ts σs)
    (hc : (S.at L).convTarget g = none) (hs : (S.at L).structOf g = some dn)
    (hf : (S.at L).env.structFields dn .memory = some fs)
    (hfit : Source.argsFit (S.at L).isBase (S.at L).mapFree σs (fs.map Prod.snd) = true) :
    Nonempty (Input T R C (.call f raw) (root g ts)) ∧
    ∃ da : TypedArgs (S.at L) ts σs,
      Typed.infer (S.at L) (root g ts) = some ⟨.struct .memory dn, .structNew hs hf da hfit⟩ ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none z) (.some (root g ts))) = none :=
  ⟨(claimed_root C selected spelled).1, struct_decl_refused S L k z ch hc hs hf hfit⟩

/-- **Named struct construction** `T z = f({ns: args})` with an unclaimed name: the actual
hoist selects the ordered call, whose spelled arguments `ts` are in declaration order; Source
infers the memory struct and refuses the scalar declaration. -/
theorem scalarInit_named_refused [FreshNames] {rc : ElabRec C} {ns : List String}
    {args : List RawExpr} {sc st st' m m' out}
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (unclaimed : R.claims f = false) (spells : ExprsX T R (ordered C f ns args) ts)
    (ch : Children (S.at L) ts σs)
    (hc : (S.at L).convTarget f = none) (hs : (S.at L).structOf f = some dn)
    (hf : (S.at L).env.structFields dn .memory = some fs)
    (hfit : Source.argsFit (S.at L).isBase (S.at L).mapFree σs (fs.map Prod.snd) = true) :
    rc.hoist (.call f (ordered C f ns args)) sc st m = .ok ((out, st'), m') ∧
    Nonempty (Input T R C (.named f ns args) (root f ts)) ∧
    ∃ da : TypedArgs (S.at L) ts σs,
      Typed.infer (S.at L) (root f ts) = some ⟨.struct .memory dn, .structNew hs hf da hfit⟩ ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none z) (.some (root f ts))) = none :=
  let ⟨callback, carrier⟩ := named_root C run (.existing (.call f unclaimed spells))
  ⟨callback, carrier, struct_decl_refused S L k z ch hc hs hf hfit⟩

/-- **Named construction under a claimed name**: the registry reads the ordered arguments,
so the registered theorems apply with `raw := ordered C f ns args`. -/
theorem named_claimed [FreshNames] {rc : ElabRec C} {ns : List String} {args : List RawExpr}
    {sc st st' m m' out} {s : Syn .expr}
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (selected : R.lookup f = some c) (spelled : c.spell (ordered C f ns args) = some s) :
    rc.hoist (.call f (ordered C f ns args)) sc st m = .ok ((out, st'), m') ∧
      Nonempty (Input T R C (.named f ns args) s) :=
  named_root C run (.existing (.claimed selected spelled))

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Registered
