import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection

/-! Normalization equations for the actual producer and Source inference.
The child inference equations remain local obligations at the indicated fuel.
These facts do not assert value preservation of constant folding. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize

open Source (Syn STy Typed)
open CallSpellExt ElabControlProof

variable {T : Tables} {R : Registry} {Γ : Source.Ctx}

/-- Successful folding preserves canonical spelling, including registered calls. -/
theorem foldConst_spells (Γ : Source.Ctx) {e out s} (he : ExprX T R e s)
    (run : e.foldConst = .ok out) : ∃ t, ExprX T R out t := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, τ, d, ht, _⟩
  · exact ⟨s, h ▸ he⟩
  · exact ⟨t, ht⟩

/-- The unchanged branch uses its child's actual inference equation; a folded
literal is inferred at every positive fuel, without an assumed decoder result. -/
theorem foldConst_inferN {e out s τ} {d : Typed Γ s τ} (n : Nat)
    (he : ExprX T R e s) (hi : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩)
    (run : e.foldConst = .ok out) :
    ∃ t ρ, ∃ dt : Typed Γ t ρ,
      ExprX T R out t ∧ Typed.inferN (n + 1) Γ t = some ⟨ρ, dt⟩ := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, ρ, dt, ht, hi⟩
  · exact ⟨s, τ, d, h ▸ he, hi⟩
  · exact ⟨t, ρ, dt, ht, hi n⟩

/-- Folding also preserves the original-input carrier, retaining wrapping and
named annotations when unchanged; folded literals use its existing constructor. -/
theorem foldConst_input_inferN (C : Contract) {e out s τ}
    {d : Typed Γ s τ} (n : Nat) (he : Input T R C e s)
    (hi : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩)
    (run : e.foldConst = .ok out) :
    ∃ t ρ, ∃ dt : Typed Γ t ρ,
      Nonempty (Input T R C out t) ∧
        Typed.inferN (n + 1) Γ t = some ⟨ρ, dt⟩ := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, ρ, dt, ht, hi⟩
  · exact ⟨s, τ, d, h ▸ ⟨he⟩, hi⟩
  · exact ⟨t, ρ, dt, ⟨.existing ht⟩, hi n⟩

/-- Successful named preparation orders arguments by the contract declaration.
The callback's actual output carries its own spelling and inference equation;
neither the original order nor v1 spelling is imposed on that output. -/
theorem named_inferN (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (n : Nat)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr)
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (child : ∀ p st₁ m₁,
      rc.hoist (.call f (((C.structFields f).map (·.1)).map fun g =>
        (Semantics.lookupBy g (ns.zip args)).getD (.num 0))) sc st m =
          .ok ((p, st₁), m₁) →
      ∃ t τ, ∃ d : Typed Γ t τ,
        ExprX T R p.2 t ∧ Typed.inferN n Γ t = some ⟨τ, d⟩) :
    ∃ t τ, ∃ d : Typed Γ t τ,
      ExprX T R out.2 t ∧ Typed.inferN n Γ t = some ⟨τ, d⟩ := by
  exact child out st' m' ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.2

/-- The positional Source struct constructor uses actual argument inference,
conversion resolution, declaration lookup, and member-fit guards. -/
theorem inferN_structNew {n : Nat} {f : String} {args : Syn (.list .expr)}
    {σs : List STy} {da : Source.TypedArgs Γ args σs} {dn : Source.DeclName}
    {fs : List (String × STy)}
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩)
    (hc : Γ.convTarget f = none) (hs : Γ.structOf f = some dn)
    (hf : Γ.env.structFields dn .memory = some fs)
    (hfit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) =
      some ⟨_, .structNew hs hf da hfit⟩ := by
  show (Source.TypedArgs.inferN n Γ args >>= _) = _
  rw [ha]
  show Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _
  rw [CalleeInference.convMatch_none hc]
  split <;> rename_i h <;> have he := h.symm.trans hs <;> cases he
  split <;> rename_i h <;> have he := h.symm.trans hf <;> cases he
  simp [hfit]

/-- Fractional constants are refused before typing or capture; no success
hypothesis can silently admit a nonintegral rational result. -/
theorem foldConst_fraction_refused {e : RawExpr} {a b : Int}
    (h : e.constRat? = some (a, b))
    (bad : (b == 0 || a % b != 0) = true) :
    e.foldConst = .error "a non-integral rational constant" := by
  simp [RawExpr.foldConst, h, bad]
  rfl

/-- Out-of-order effects cannot reach the struct callback. -/
theorem named_effect_refused (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr)
    (bad : (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = true)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr) :
    hoistWith C rc (.named f ns args) sc st m ≠ .ok ((out, st'), m') := by
  intro run
  have h := ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.1
  rw [bad] at h
  cases h

/-- The existing node callback, exposed only to state its recursive child
obligations. The definitional bridge below ties it to the actual producer. -/
def orderNamedStep (funs : List (Name × FunDecl)) : RawExpr → Except String RawExpr := fun
    | .call f as =>
      if funs.any (·.1 == f) then pure (.call f as)
      else if let some op := ModOp.ofName? f then
        match as with
        | [a, b, k] => pure (.modular op a b k)
        | _ => throw s!"{f} takes three uint arguments"
      else pure (.call f as)
    | .named f ns as => match funs.find? (·.1 == f) with
      | some (_, d) => do
        let ps := d.params.map (·.1)
        unless ns.length == ps.length && ps.all ns.contains do
          throw s!"{f}(\{…}) names each parameter of {f} once: {ps}"
        if ns != ps && as.any (·.hasIncDec) then
          throw s!"{f}(\{…}): an argument with an effect, out of the parameters' order"
        pure (.call f (ps.map fun p => (Semantics.lookupBy p (ns.zip as)).getD (.num 0)))
      | none => pure (.named f ns as)
    | e => pure e

/-- No new normalizer: this is the actual producer's node callback. -/
theorem orderNamed_eq_mapM (funs : List (Name × FunDecl)) (e : RawExpr) :
    e.orderNamed funs = e.mapM (orderNamedStep funs) := rfl

/-- Fuel passed to the children after the actual normalizer rewrites a node. -/
def orderNamedFuel (e : RawExpr) : Nat := RawExpr.mapMSlack + e.fuel - 1

/-- Every input has the successor fuel needed for the producer's root step. -/
theorem orderNamedFuel_succ (e : RawExpr) :
    orderNamedFuel e + 1 = RawExpr.mapMSlack + e.fuel := by
  unfold orderNamedFuel
  have h : 0 < RawExpr.mapMSlack + e.fuel := by unfold RawExpr.mapMSlack; omega
  omega

/-- Unfold the actual normalizer once; recursive calls retain its actual fuel. -/
theorem orderNamed_unfold (funs : List (Name × FunDecl)) (e : RawExpr) :
    e.orderNamed funs = RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel e + 1) e := by
  rw [orderNamed_eq_mapM]
  unfold RawExpr.mapM
  rw [orderNamedFuel_succ]

/-- Successful declared-function ordering retains both refusal guards and
recursively normalizes exactly the declaration-ordered arguments. Zero padding
and duplicate selections remain the producer's behavior, without a size premise. -/
theorem orderNamed_named_run (funs : List (Name × FunDecl)) (f g : String)
    (ns : List String) (args : List RawExpr) (out : RawExpr) (d : FunDecl)
    (found : funs.find? (·.1 == f) = some (g, d)) :
    (.named f ns args : RawExpr).orderNamed funs = .ok out ↔
    let ps := d.params.map (·.1)
    (ns.length == ps.length && ps.all ns.contains) = true ∧
      (ns != ps && args.any (·.hasIncDec)) = false ∧
      ∃ es, out = .call f es ∧
        (ps.map fun p => (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
          (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es := by
  dsimp only
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ]
  by_cases hn : (ns.length == (d.params.map (·.1)).length &&
    (d.params.map (·.1)).all ns.contains) = true
  · by_cases he : (ns != d.params.map (·.1) && args.any (·.hasIncDec)) = true
    · simp only [orderNamedStep, found, hn, he,
          ↓reduceIte, bind, pure, Except.bind,
          Except.pure, Bool.true_eq_false, false_and, and_false] <;> simp
    · cases child : ((d.params.map (·.1)).map fun p =>
        (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
          (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) <;>
        simp only [orderNamedStep, found, hn, he,
          ↓reduceIte, bind, pure, Except.bind,
          Except.pure, Bool.false_eq_true, true_and, child] <;> simp [eq_comm]
  · simp only [orderNamedStep, found, hn, ↓reduceIte,
          bind, Except.bind, Bool.false_eq_true, false_and] <;> simp

/-- Determinism identifies the actual transformed argument list supplied by the
local child equation; the producer success supplies all parent refusal guards. -/
theorem orderNamed_output {funs f g ns args out d es}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es) :
    out = .call f es := by
  obtain ⟨_, _, xs, hx, hc⟩ := (orderNamed_named_run funs f g ns args out d found).mp run
  have he : xs = es := Except.ok.inj (hc.symm.trans children)
  exact he ▸ hx

/-- Unclaimed normalized calls use canonical spellings of the actual recursive
outputs. The registry remains arbitrary, including claimed children. -/
theorem orderNamed_spells {funs f g ns args out d es ts}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts) :
    ExprX T R out (.call (.ident f) (.positional ts)) := by
  rw [orderNamed_output found run children]
  exact .call f unclaimed spells

/-- Actual Source call inference after named ordering: arguments use their
local inference equation, and callee dispatch is the existing procedure, not
an inference-completeness hypothesis. -/
theorem orderNamed_inferN {funs f g ns args out d es ts σs τ n}
    {da : Source.TypedArgs Γ ts σs}
    {dt : Typed Γ (.call (.ident f) (.positional ts)) τ}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (argsInfer : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (dispatch : CalleeInference.NotOther Γ f)
    (callee : Source.inferCall Γ f ts σs da = some ⟨τ, dt⟩) :
    ExprX T R out (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) = some ⟨τ, dt⟩ :=
  ⟨orderNamed_spells found run children unclaimed spells,
    (CalleeInference.inferN_call_dispatch argsInfer dispatch).trans callee⟩

/-- Claimed parents retain the actual registered callback's transformed-argument
spelling and its local Source inference equation; no v1 restriction or shared
semantic faithfulness assumption is introduced. -/
theorem orderNamed_claimed_inferN {funs f g ns args out d es c s τ n}
    {dt : Typed Γ s τ}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (registered : R.lookup f = some c) (spell : c.spell es = some s)
    (infer : Typed.inferN n Γ s = some ⟨τ, dt⟩) :
    ExprX T R out s ∧ Typed.inferN n Γ s = some ⟨τ, dt⟩ := by
  rw [orderNamed_output found run children]
  exact ⟨.claimed registered spell, infer⟩

/-- Undeclared names are retained for struct hoisting, with children recursively
normalized in their original order. This branch introduces no function guards. -/
theorem orderNamed_unresolved_run (funs : List (Name × FunDecl)) (f : String)
    (ns : List String) (args : List RawExpr) (out : RawExpr)
    (found : funs.find? (·.1 == f) = none) :
    (.named f ns args : RawExpr).orderNamed funs = .ok out ↔
      ∃ es, out = .named f ns es ∧ args.mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es := by
  rw [orderNamed_unfold, RawExpr.mapMFuel_succ]
  simp only [orderNamedStep, found, pure_bind]
  cases child : args.mapM
    (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) <;>
    simp only [bind, pure, Except.bind, Except.pure] <;> simp [eq_comm]

/-- A declared function's name-set refusal prevents every successful output. -/
theorem orderNamed_names_refused {funs f g ns args out d}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (bad : (ns.length == (d.params.map (·.1)).length &&
      (d.params.map (·.1)).all ns.contains) = false) :
    (.named f ns args : RawExpr).orderNamed funs ≠ .ok out := by
  intro run
  have h := ((orderNamed_named_run funs f g ns args out d found).mp run).1
  rw [bad] at h
  cases h

/-- Out-of-order effects are refused before recursive function-argument work. -/
theorem orderNamed_effect_refused {funs f g ns args out d}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (bad : (ns != d.params.map (·.1) && args.any (·.hasIncDec)) = true) :
    (.named f ns args : RawExpr).orderNamed funs ≠ .ok out := by
  intro run
  have h := ((orderNamed_named_run funs f g ns args out d found).mp run).2.1
  rw [bad] at h
  cases h

/-- Actual selected declarations discharge call dispatch and call inference after
named ordering. Only child inference and the real overload/signature lookup
facts are supplied; no callee-inference success premise is required. -/
theorem orderNamed_selected_inferN {funs f g ns args out d es ts σs n ps rs}
    {da : Source.TypedArgs Γ ts σs} {fd : Source.Decl}
    (found : funs.find? (fun p : Name × FunDecl => p.1 == f) = some (g, d))
    (run : (.named f ns args : RawExpr).orderNamed funs = .ok out)
    (children : ((d.params.map (·.1)).map fun p =>
      (Semantics.lookupBy p (ns.zip args)).getD (.num 0)).mapM
        (RawExpr.mapMFuel (orderNamedStep funs) (orderNamedFuel (.named f ns args))) = .ok es)
    (unclaimed : R.claims f = false) (spells : ExprsX T R es ts)
    (argsInfer : Source.TypedArgs.inferN n Γ ts = some ⟨σs, da⟩)
    (selected : (Γ.functions f).filter (CalleeSelection.fits Γ σs) = [fd])
    (signature : fd.fnSig Γ.env = some (ps, rs)) :
    ExprX T R out (.call (.ident f) (.positional ts)) ∧
      Typed.inferN (n + 1) Γ (.call (.ident f) (.positional ts)) =
        some ⟨STy.ret rs, CalleeSelection.typedCall da selected signature⟩ :=
  let member : fd ∈ (Γ.functions f).filter (CalleeSelection.fits Γ σs) :=
    selected.symm ▸ List.mem_cons_self
  orderNamed_inferN found run children unclaimed spells argsInfer
    (CalleeInference.notOther_of_functions (List.mem_filter.mp member).1)
    (CalleeSelection.inferCall_selected da selected signature)

/-- Operation-local evaluation uses the actual Source child evaluator and frame;
only the parent operation wraps. This does not place annotations in claimed calls. -/
def evalWrapE {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (op : WrapOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ)
    (plan : Source.FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    Source.EM E Δ (Source.RVal E.layout τ) := do
  let (x, y) ← Source.evalPair G F n a b plan calldataKnown
  return .val (← Source.EM.lift (op.apply (← Source.getV x) y))

/-- Any actual child halt propagates with its resulting state, before wrapping. -/
theorem evalWrapE_child_halt {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (op : WrapOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ) (plan) (known : Bool)
    (st st' : Source.Locals E.layout Δ × Source.St E) (h : Source.Halt)
    (child : Source.evalPair G F n a b plan known st = (.error h, st')) :
    evalWrapE op G F n a b plan known st = (.error h, st') := by
  simp [evalWrapE, bind, ExceptT.bind, ExceptT.mk, StateT.bind,
    child, ExceptT.bindCont, pure, StateT.pure]

/-- Successful actual children supply the parent operands without changing their modes. -/
theorem evalWrapE_child_values {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (op : WrapOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ) (plan) (known : Bool)
    (st st' : Source.Locals E.layout Δ × Source.St E)
    (x : Source.Val E.layout τ) (y : Source.RVal E.layout σ)
    (child : Source.evalPair G F n a b plan known st = (.ok (.val x, y), st')) :
    evalWrapE op G F n a b plan known st = ((op.apply x y).map Source.RVal.val, st') := by
  simp [evalWrapE, bind, ExceptT.bind, ExceptT.mk, StateT.bind, child,
    ExceptT.bindCont, Source.getV, Source.EM.lift, Source.RVal.get,
    pure, Except.pure, ExceptT.pure, StateT.pure]
  cases op.apply x y <;> rfl

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
