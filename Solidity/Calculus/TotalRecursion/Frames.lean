import Solidity.Calculus.Symex
import Solidity.Calculus.TotalRecursion.Sound

/-!
# A group's frames, read off a source call, and its use rule

`rec_frame% P "f" ["f" ↦ i, "g" ↦ j]` is the frame of the function `f` in the
program `P` (a definition by `sol{ … }`): what a `RecGroup.body` has at `f`'s
index, each call of a function of the group taking its frames left and its body
from the frame's arguments.  Where `P` opens `f` at several places it is the
first one's.  Nothing trusts it: `F.callBody recDepth i` is the
body of the source's call by `rfl`, or the examples do not check.
-/

namespace Solidity.TotalRecursion

open Solidity (Modality Mutability)
open Lean Meta Elab Term

namespace Frames

/-- The callee of a recursive call. -/
def callee? (e : Expr) : Option String :=
  if e.isAppOfArity ``Stmt.callRec 10 then
    match (e.getArg! 5).consumeMData with
    | .lit (.strVal f) => some f
    | _ => none
  else none

/-- The step of the unrolling of the first call of `f` in `e`. -/
partial def step? (f : String) (e : Expr) : Option Expr := do
  let found := e.find? fun s => callee? s == some f &&
    (s.getArg! 9).isLambda && (s.getArg! 9).bindingBody!.isAppOf ``recUnroll
  let step := (← found).getArg! 9 |>.bindingBody!.getArg! 2
  return step

/-- The calls of `e` of a function of the group, at `d` and `t`. -/
def close (idx : List (String × Expr)) (d t : Expr) (e : Expr) : Expr :=
  e.replace fun s => do
    let i ← idx.lookup (← callee? s)
    return mkAppN s.getAppFn ((s.getAppArgs.set! 6 (mkApp d i)).set! 9 (mkApp t i))

end Frames

/-- `rec_frame% P "f" ["f" ↦ i, …]`: see the module's docstring. -/
syntax (name := recFrame) "rec_frame% " ident ppSpace str " [" (str " ↦ " term),* "]" : term

@[term_elab recFrame] def elabRecFrame : TermElab := fun stx expected? => do
  let `(rec_frame% $P $f [$[$gs ↦ $is],*]) := stx | throwUnsupportedSyntax
  let some ty := expected? | throwError "rec_frame%: the expected type is not known"
  let .forallE _ dTy rest _ ← whnf (← instantiateMVars ty) | throwError "rec_frame%: not a frame"
  let ι := (← whnf dTy).bindingDomain!
  let idx ← (gs.zip is).toList.mapM fun (g, i) => do
    return (g.getString, ← instantiateMVars (← elabTermEnsuringType i ι))
  let c ← realizeGlobalConstNoOverloadWithInfo P
  let some v := (← getConstInfo c).value? | throwError "rec_frame%: {c} has no body"
  withLocalDeclD `d dTy fun d => do
    let .forallE _ tTy _ _ ← whnf (rest.instantiate1 d) | throwError "rec_frame%: not a frame"
    withLocalDeclD `t tTy fun t => do
      let step ← do
        let some s := Frames.step? f.getString v
          | throwError "rec_frame%: no call of {f} in {c}"
        pure s
      -- the frames left and the body below, which only calls of `f` itself read
      let body := Frames.close idx d t (step.beta #[mkNatLit 0, mkConst ``Unit.unit])
      if body.hasLooseBVars then throwError "rec_frame%: {f} calls a function left out of the group"
      mkLambdaFVars #[d, t] body

/-! ## The strategy on a frame's goal

A goal of `Measured.frame` has free variables where a program has literals:
the values `r` of the measure, and the frames left `d i` and the body below
`t i` of each call.  The compiled strategy (`sol_step`, `sol_symex`) runs on
formulas whose only free variables are such frames, each a variable of its
own; it carries a literal along without reading it. -/

namespace Frames

/-- The subterms of `e` that `p` holds of, outermost first. -/
partial def subterms (p : Expr → Bool) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if p e then (if acc.contains e then acc else acc.push e) else
  match e with
  | .app f a => subterms p a (subterms p f acc)
  | .lam _ d b _ | .forallE _ d b _ => subterms p b (subterms p d acc)
  | .letE _ d v b _ => subterms p b (subterms p v (subterms p d acc))
  | .mdata _ b | .proj _ _ b => subterms p b acc
  | _ => acc

/-- The numeral that stands for the `k`th symbolic literal, as the strategy
quotes it (`qPrimVal`). -/
def numeral (k : Nat) : Expr :=
  mkApp3 (mkConst ``PrimTy.ofLit) (toExpr PrimTy.uint) (toExpr (2 ^ 200 + k : Int)) rflTrue

/-- The type of a frame below, its `Prog` written out. -/
def thunkType (e : Expr) : MetaM Expr := do
  let .forallE x d b i ← whnf (← inferType e) | throwError "at_literals: not a frame{indentExpr e}"
  return .forallE x d (← whnf b) i

/-- `e` with `below` and `equals` written out, a literal per component. -/
def unfoldOrder (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun s => do
    if s.isAppOf ``below || s.isAppOf ``equals then
      if s.hasLooseBVars then return .continue
      return .visit (← whnfD s)
    return .continue)

end Frames

/-- A symbolic literal in `dl{ … }` is its value: `‹r.fst›`, a component of the
measure's value `r`, for `‹Tm.app0 (Op0.lit r.fst)›`.  Printed
so under `pp.sol.dl false` as well: `dl{ … }` prints its `‹ … ›` under it. -/
@[app_delab Solidity.Tm.app0]
def delabOpenLit : PrettyPrinter.Delaborator.Delab := do
  let e ← PrettyPrinter.Delaborator.SubExpr.getExpr
  unless e.isAppOfArity ``Tm.app0 4 && e.appArg!.isAppOfArity ``Op0.lit 3 &&
    e.appArg!.appArg!.hasFVar do failure
  PrettyPrinter.Delaborator.SubExpr.withAppArg <|
    PrettyPrinter.Delaborator.SubExpr.withAppArg PrettyPrinter.Delaborator.delab

/-- `at_literals tac`: `tac`, which leaves the local context as it is, on the
goal with a numeral no program writes for each symbolic literal, and a
variable for each `d i` and `t i` of a recursive call; both are put back in
its proof and in the goals it leaves.  The kernel checks the proof put back:
that of a tactic that read a numeral fails there, and a goal it left may then
show a numeral. -/
elab "at_literals " tac:tactic : tactic => do
  let g₁ ← Tactic.getMainGoal
  let rest := (← Tactic.getGoals).erase g₁
  let g ← g₁.withContext do
    g₁.replaceTargetDefEq (← Frames.unfoldOrder (← instantiateMVars (← g₁.getType)))
  let gs ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let opn (e : Expr) := e.hasFVar && !e.hasLooseBVars
    let lits := (Frames.subterms (fun e => e.isAppOfArity ``Op0.lit 3 &&
      (e.getArg! 1).isConstOf ``PrimTy.uint && opn e.appArg!) ty).map (·.appArg!)
    let calls := Frames.subterms (fun e => e.isAppOfArity ``Stmt.callRec 10) ty
    let frames := calls.foldl (init := #[]) fun acc s =>
      #[s.getArg! 6, s.getArg! 9].foldl (init := acc) fun acc e =>
        if e.isApp && e.getAppFn.isFVar && opn e && !acc.contains e then acc.push e else acc
    let decls ← frames.mapM fun e => do
      let ty ← inferType e
      let ty ← if (← whnf ty).isForall then Frames.thunkType e else pure ty
      return (`below, fun _ => pure ty)
    withLocalDeclsD decls fun xs => do
      let swaps := lits.mapIdx (fun k v => (v, Frames.numeral k)) ++ frames.zip xs
      let out := fun e => (swaps.find? (·.1 == e)).map (·.2)
      let back := fun e => (swaps.find? (·.2 == e)).map (·.1)
      let g₀ ← mkFreshExprSyntheticOpaqueMVar (ty.replace out) (← g.getTag)
      let left ← Tactic.run g₀.mvarId! (Tactic.evalTactic tac)
      let mut new := #[]
      for h in left do
        let ty := (← instantiateMVars (← h.getType)).replace back
        new := new.push (mkMVar h, ← g.withContext do
          mkFreshExprSyntheticOpaqueMVar ty (← h.getTag))
      g.assign ((← instantiateMVars g₀).replace fun e =>
        back e <|> (new.find? (·.1 == e)).map (·.2))
      return new.toList.map (·.2.mvarId!)
  Tactic.setGoals (gs ++ rest)

variable {C : Contract} {ι : Type} {n : Nat} {F : RecGroup C ι n} [DecidableEq ι]

/-- **The use rule**: a measured group's call has its callee's diamond contract
(`useRecContract`), where `req` gives `requires` and a measure with fewer
tuples below it than the call has frames.  Unlike `RecContract.unroll`'s, the
contract holds of a call that returns (`Measured.returns`). -/
theorem RecGroup.Measured.contract {μ : ι → Mutability} (h : F.Measured μ) (i : ι) (D : Nat)
    {req : Fml C (F.ps i)} (hr : ∀ σ, holds σ req →
      holds σ (F.requires i) ∧ weight F.bound (F.rank i σ) < D) :
    RecContract (μ i) (F.callBody D i ()) req (F.ensures i) .diamond := by
  refine ⟨fun ret σ hσ => ?_, ?_⟩
  · obtain ⟨o, ho, he⟩ := h.returns i D σ (hr σ hσ).1 (hr σ hσ).2 ret
    rw [ho]
    exact ⟨he, nofun⟩
  · refine unroll_induct (F := F) (base := fun _ => Prog.recBase) (base' := fun _ => Prog.recBase)
      (D := D) (fun i _ b _ => Prog.within (μ i) b = true ∧ writesRets (F.rs i).length b = true)
      (fun _ => ⟨rfl, rfl⟩) (fun _ hP => hP) (fun i _ d t _ ih => h.within i d t ih) i

/-- **Refused**: a call that by its partial contract ends nowhere (the box
contract `ensures false`, met by exhausted runs alone or by other halts) has
neither obligation, whatever the group's measure (`ret`: some call can take its
results). -/
theorem RecGroup.refused {i : ι} {Γ Γ' : Ctx} (ret : CallRet Γ (F.rs i) Γ')
    {μ : Mutability} {req : Fml C (F.ps i)} (σ : State C (F.ps i))
    (hr : holds σ (F.requires i)) (hq : holds σ req)
    (h : ∀ D, RecContract μ (F.callBody D i ()) req (.not .tt) .box) :
    ¬ F.Decreases ∧ ∀ μ, ¬ F.Measured μ := by
  have hn : ∀ D, ¬ F.Returns i (F.callBody D i ()) σ := fun D hd => by
    obtain ⟨o, ho, _⟩ := hd ret
    have := ((h D).1 ret σ hq).1
    rw [ho] at this
    exact this trivial
  exact ⟨fun hd => hn _ (hd.returns i _ σ hr (Nat.lt_succ_self _)),
    fun μ hd => hn _ (hd.returns i _ σ hr (Nat.lt_succ_self _))⟩

/-- `unbounded h`: the side condition `Unbounded` of a frame, by its syntax,
the callees' by `h`. -/
macro "unbounded " h:term : tactic => `(tactic|
  repeat first
    | exact $h _
    | exact .nil
    | apply Unbounded.ite
    | apply Unbounded.block
    | apply Unbounded.loop
    | apply Unbounded.call
    | apply Unbounded.callRec
    | refine Unbounded.own rfl ?_)

end Solidity.TotalRecursion
