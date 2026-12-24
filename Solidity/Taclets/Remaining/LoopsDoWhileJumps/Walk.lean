import Solidity.Calculus.ProvesDerive
import Solidity.Taclets.Remaining.LoopsDoWhile.FirstIteration

/-!
# A walk that unwinds loops with a written invariant

`Stmt.step` takes the invariant rule at such a loop, so `sol_prove` never uses
`Proves.unwindInv`.  `run u` is its walk with one choice more: at a loop with a written
invariant for which the plan `u` gives `(n, a')`, that rule with these arguments.
`sol_prove_unwinding u` is the tactic: one kernel evaluation, a goal `leafᵢ` per leaf the
closer leaves, as `sol_prove`.  A `¬X` premise is assumed, never proved instead (`notLeft`).
-/

namespace Solidity.Taclets.Remaining.LoopsDoWhileJumps

open Solidity Solidity.Seq

variable {C : Contract} {α : Type}

/-- What to do at the loop `while (c) body` with the written invariant `I`: `(n, a')` for `n`
turns, the loop left annotated `a'`; `none` for the invariant rule.  Its arguments are the
invariant, `decreases`, whether there is a break test, the quantified clauses and `c`. -/
def Plan (C : Contract) : Type :=
  {Γ : Ctx} → Val C Γ .bool → Option (Val C Γ .uint) → Bool → List (LoopQ C Γ) →
    Val C Γ .bool → Option (Nat × LoopAnn C Γ)

/-- The turns the plan puts in the place of `s`, with the rule: `Proves.unwindInv`. -/
def Plan.turns? (u : Plan C) : {Γ Γ₁ : Ctx} → (s : Stmt C Γ Γ₁) → Option { s' : Stmt C Γ Γ₁ //
    ∀ {Γ₂ Γ₀ : Ctx} (H : Hyps C [] Γ) (m : Modality) (ω : Prog C Γ₁ Γ₂) (κ : Frames C Γ₂ Γ₀)
      (φ : Fml C Γ₀), Proves C .all [] H (.modal m (.cons s' .nil) (.pop .capture .refl (.seq ω κ)) φ) →
        Proves C .all [] H (.modal m (.cons s ω) κ φ) }
  | _, _, .loop (.inv I dec brk qs) c body =>
    (u I dec brk qs c).map fun p =>
      ⟨loopTurns p.2 c body p.1, fun _ _ _ _ _ h => .unwindInv p.1 p.2 h⟩
  | _, _, _ => none

/-- The premise of the rule where the plan uses it on the first statement. -/
def Plan.premise? (u : Plan C) (m : Modality) {Γ₀ : Ctx} (φ : Fml C Γ₀) :
    {Γ Γ₁ : Ctx} → Prog C Γ Γ₁ → Frames C Γ₁ Γ₀ → Option (Fml C Γ)
  | _, _, .nil, _ => none
  | _, _, .cons s ω, κ => (u.turns? s).map fun s' =>
      .modal m (.cons s'.1 .nil) (.pop .capture .refl (.seq ω κ)) φ

theorem Plan.premise?_sound {u : Plan C} {m : Modality} {Γ₀ : Ctx} {φ : Fml C Γ₀}
    {Γ Γ₁ : Ctx} {P : Prog C Γ Γ₁} {κ : Frames C Γ₁ Γ₀} {ψ : Fml C Γ} {H : Hyps C [] Γ}
    (h : u.premise? m φ P κ = some ψ) (d : Proves C .all [] H ψ) :
    Proves C .all [] H (.modal m P κ φ) := by
  cases P with
  | nil => cases h
  | cons s ω =>
    obtain ⟨s', _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact s'.2 H m ω κ φ d

/-- `Seq.runK` with the plan `u`: `n` bounds a path, `b` the walk, `k` is the largest index
`H` binds. -/
def runK (u : Plan C) (leaf : {Γ : Ctx} → Hyps C [] Γ → Fml C Γ → Option (List α)) :
    Nat → {Γ : Ctx} → Hyps C [] Γ → Nat → Fml C Γ → Nat → Option (List α × Nat)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, 0 => none
  | n + 1, _, H, k, φ, b + 1 =>
    match φ with
    | .tt => cond H.boxOnly (some ([], b)) ((leaf H .tt).map (·, b))
    | .and ψ χ => cond (Fml.and ψ χ).modalFree ((leaf H (.and ψ χ)).map (·, b))
        (both (runK u leaf n H k ψ) (runK u leaf n H k χ) b)
    | .imp a ψ => runK u leaf n (H.pre a) (max k a.maxIdx) ψ b
    | .upd m U ψ => runK u leaf n (H.upd m U) (max k U.maxIdx) ψ b
    | .all x p ψ => runK u leaf n (H.all x p) (max k x.idx) ψ b
    | .bind m x t ψ => runK u leaf n (H.bind m x t) (max k x.idx) ψ b
    | .allocAll x A ψ => runK u leaf n (H.allocAll x A) (max k x.idx) ψ b
    | .modal m P κ ψ => match u.premise? m ψ P κ with
      | some χ => runK u leaf n H k χ b
      | none => Seq.modal .all (fun H k φ b => runK u leaf n H k φ b) refuteLanded m H k P κ ψ b
    | φ => (leaf H φ).map (·, b)

/-- **The walk is a derivation.** -/
theorem runK_sound {u : Plan C} {P : α → Prop}
    {leaf : {Γ : Ctx} → Hyps C [] Γ → Fml C Γ → Option (List α)}
    (hleaf : ∀ {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) ls, leaf H φ = some ls →
      (∀ l ∈ ls, P l) → Proves C .all [] H φ) :
    ∀ (n : Nat) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) (b : Nat) (ls : List α) (b' : Nat),
      runK u leaf n H H.maxIdxH φ b = some (ls, b') → (∀ l ∈ ls, P l) → Proves C .all [] H φ
  | 0, _, _, _, _, _, _, h, _ => by simp only [runK, reduceCtorEq] at h
  | _ + 1, _, _, _, 0, _, _, h, _ => by simp only [runK, reduceCtorEq] at h
  | n + 1, _, H, φ, b + 1, ls, b', h, hl => by
    have ih := fun {Γ : Ctx} => @runK_sound u P leaf hleaf n Γ
    cases φ with
    | tt =>
      cases hb : H.boxOnly
      · exact leaf_sound hleaf (b := b) (by simpa only [runK, hb, cond_false] using h) hl
      · exact .closeTrue hb
    | and ψ χ =>
      cases hm : (Fml.and ψ χ).modalFree
      · simp only [runK, hm, cond_false] at h
        have := both_sound h hl (ih _ _) (ih _ _)
        exact .andIntro this.1 this.2
      · exact leaf_sound hleaf (b := b) (by simpa only [runK, hm, cond_true] using h) hl
    | imp a ψ => exact .intro (ih _ _ _ _ _ h hl)
    | upd m U ψ => exact .updIntro (ih _ _ _ _ _ h hl)
    | all x p ψ => exact .allIntro (ih _ _ _ _ _ h hl)
    | bind m x t ψ => exact .bindIntro (ih _ _ _ _ _ h hl)
    | allocAll x A ψ => exact .allocIntro (ih _ _ _ _ _ h hl)
    | modal m Q κ ψ =>
      simp only [runK] at h
      split at h
      · rename_i χ hχ
        exact Plan.premise?_sound hχ (ih _ _ _ _ _ h hl)
      · cases Q with
        | nil => exact .empty (ih _ _ _ _ _ h hl)
        | cons s ω =>
          simp only [Seq.modal] at h
          split at h
          · rename_i p hp
            rw [← Hyps.fresh_eq_freshK] at hp
            exact premise_sound ih (fun {_} H c h {_ _} live => refuteLanded_sound H c h live)
              H m s ω κ ψ p hp h hl
          · cases h
    | eq | wellFormed | not | havoc | anon | grow => exact leaf_sound hleaf h hl

/-- The walk of `⊢ φ` from the empty context, `steps` its bounds. -/
def run (u : Plan C) (leaf : {Γ : Ctx} → Hyps C [] Γ → Fml C Γ → Option (List α)) (steps : Nat)
    (φ : Fml C []) : Option (List α) :=
  (runK u leaf steps .nil 0 φ steps).map (·.1)

/-- The proof `sol_prove_unwinding` gives: the walk's leaves, each proved. -/
theorem proves_of_run {u : Plan C} {steps : Nat} {φ : Fml C []} {ls : List (SLeaf C)}
    (h : run u leafS steps φ = some ls) (hl : ∀ l ∈ ls, Proves C .all [] l.2.1 l.2.2) :
    Proves C .all [] .nil φ := by
  obtain ⟨⟨ls', b'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  exact runK_sound (P := fun l : SLeaf C => Proves C .all [] l.2.1 l.2.2) leafS_sound
    _ .nil φ _ _ _ hr hl

/-! ## Plans -/

/-- Every loop with a written invariant is annotated `unwind k` instead. -/
def bounded (k : Nat) : Plan C := fun _ _ _ _ _ => some (0, .unwind k)

/-- One turn of a loop `while (x || r)` with the invariant `I`, a lowered `do … while` with
its flag `x`, the loop left with `I && !x`; that loop keeps its invariant. -/
def pastFirst : Plan C := fun I dec brk qs c =>
  match I with
  | .binop .and _ _ _ (.unop .not _ _ _) => none
  | I => (LoopsDoWhile.firstFlag c).map fun x => (1, .inv (.binop (p := .bool) .and rfl rfl I
      (.unop (p := .bool) .not rfl rfl (.simple (.local x)))) dec brk qs)

/-! ## The tactic -/

/-- `sol_prove_unwinding (steps := n) u`: `⊢ φ` by the walk `run u`, a goal `leafᵢ` per leaf
left. -/
syntax (name := solProveUnwinding) "sol_prove_unwinding" "(" &"steps" ":=" num ")" term : tactic

open Lean Elab Tactic Meta in
@[tactic solProveUnwinding]
def evalSolProveUnwinding : Tactic := fun stx => withMainContext do
  let `(tactic| sol_prove_unwinding (steps := $n) $u) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let_expr Proves C R Γ₀ _ H φ := (← instantiateMVars (← g.getType)) | throwUnsupportedSyntax
  unless R.isConstOf ``RuleSet.all && Γ₀.isAppOf ``List.nil && H.isAppOf ``Hyps.nil do
    throwError "sol_prove_unwinding: not `⊢ φ`"
  let some c := C.constName? | throwError "sol_prove_unwinding: the contract is not a constant"
  let u ← instantiateMVars (← Term.elabTermEnsuringType u (mkApp (mkConst ``Plan) C))
  let φe ← Symex.evaluable φ
  let np := toExpr (← Seq.paramCount H φe)
  let leafTy := mkApp (mkConst ``SLeaf) C
  let quoted ← unsafe evalExpr (Option (List Expr))
    (mkApp (mkConst ``Option [0]) (mkApp (mkConst ``List [0]) (mkConst ``Expr)))
    (mkAppN (mkConst ``run) #[C, mkConst ``Expr, u,
      mkApp3 (mkConst ``leafQuoteS) C (quoteConstName c) np, toExpr n.getNat, φe])
  let some leaves := quoted | throwError "sol_prove_unwinding: the walk does not end"
  let ls ← mkListLit leafTy leaves
  let lhs := mkAppN (mkConst ``run) #[C, leafTy, u, mkApp (mkConst ``leafS) C, toExpr n.getNat, φ]
  let rhs ← mkAppM ``Option.some #[ls]
  let h ← Derive.kernelLemma (← mkEq lhs rhs) (← mkEqRefl rhs)
  let mut hl := mkApp2 (mkConst ``SLeaf.nil) C R
  let mut goals := []
  for l in leaves.reverse, i in [0:leaves.length] do
    let #[_, _, Γ, p] := l.getAppArgs | throwError "sol_prove_unwinding: not a leaf"
    let ty := mkAppN (mkConst ``Proves) #[C, R, ctxE [], Γ, p.getArg! 2, p.getArg! 3]
    let gi ← mkFreshExprSyntheticOpaqueMVar ty (Name.mkSimple s!"leaf{leaves.length - i}")
    goals := gi.mvarId! :: goals
    hl ← mkAppM ``SLeaf.cons #[gi, hl]
  g.assign (← mkAppOptM ``proves_of_run #[C, u, mkNatLit n.getNat, φ, ls, h, hl])
  replaceMainGoal goals

end Solidity.Taclets.Remaining.LoopsDoWhileJumps
