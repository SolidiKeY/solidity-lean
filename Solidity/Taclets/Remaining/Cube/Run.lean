import Solidity.Calculus.Closers

/-!
# A residual leaf, run

`sol_prove` leaves a leaf `⊨ {U₁} … {Uₙ} a = b` where its closer cannot
decide it: a copy exposes the old slots of an array of arrays, or a read
follows an element of a memory object.  `chk` runs such a leaf on a state:
it applies each update (`Upd.applyV`), drops the premises, and reads the last
equation, all by evaluation in the kernel.  `chk_sound` gives `holds`.

`Cfg` is a leaf partway run.  `cube_run n` moves a goal `c.chk = true` on by
`n` steps and computes the state it reaches, so that the cases of an old
array met later share the run before them.  `cube_eval` closes such a goal
where the kernel evaluates it to `true`.
-/

namespace Solidity.Taclets.Cube

open Solidity Lean Meta Elab Tactic

variable {C : Contract}

/-- A local's typed value from its bare one. -/
def ofV (H : HTy) (t : LTy) : t.VDen C → t.TDenote C H :=
  @LTy.casesOn (fun t => t.VDen C → t.TDenote C H) t
    (fun _ v => v) (fun _ v => v)
    (fun R v => (v : Option Nat).bind fun id => HRef.ofId? H R id)
    (fun v => v) (fun v => v) (fun v => v)

theorem ofV_ofT {H : HTy} (t : LTy) (v : t.TDenote C H) : ofV H t (LTy.VDen.ofT t v) = v := by
  cases t with
  | mem R =>
    cases v with
    | none => rfl
    | some r =>
      show HRef.ofId? H R r.id = some r
      unfold HRef.ofId?
      rw [dif_pos r.get?]
  | _ => rfl

/-- The locals over `H` from their bare values. -/
def envOf (H : HTy) : (Δ : Ctx) → LocsV C Δ → TEnv C H Δ
  | [], _ => ()
  | t :: Δ, ℓ => (ofV H t (ℓ t .here), envOf H Δ fun u i => ℓ u (.there i))

theorem envOf_get {H : HTy} : (Δ : Ctx) → (e : TEnv C H Δ) → (ℓ : LocsV C Δ) →
    (∀ (t : LTy) (i : Idx Δ t), LTy.VDen.ofT t (TEnv.get i e) = ℓ t i) → envOf H Δ ℓ = e
  | [], _, _, _ => rfl
  | t :: Δ, e, ℓ, h => by
    show (ofV H t (ℓ t .here), envOf H Δ fun u i => ℓ u (.there i)) = e
    rw [← h t .here, envOf_get Δ e.2 _ fun u i => h u (.there i)]
    show (ofV H t (LTy.VDen.ofT t e.1), e.2) = e
    rw [ofV_ofT]
    rfl

/-- The state an update leaves, from its global part and its locals. -/
def land {Δ : Ctx} (g : State C []) (ℓ : LocsV C Δ) : State C Δ :=
  ⟨g.storage, g.H, g.heap, envOf g.H Δ ℓ, g.net, g.selfBalance, g.tx⟩

theorem land_eq {Δ : Ctx} {g : State C []} {ℓ : LocsV C Δ} {σ : State C Δ} (hg : σ.glob = g)
    (hl : ∀ {t : LTy} (i : Idx Δ t), σ.getV i = ℓ t i) : land g ℓ = σ := by
  subst hg
  show (⟨σ.storage, σ.H, σ.heap, envOf σ.H Δ ℓ, σ.net, σ.selfBalance, σ.tx⟩ : State C Δ) = σ
  rw [envOf_get Δ σ.env ℓ fun _ i => hl i]

/-- Whether two readings return one value. -/
def eqB {p : PrimTy} (x y : Option p.Denote) : Bool :=
  match x, y with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- A value of each local type. -/
def _root_.Solidity.LTy.vdflt : (t : LTy) → t.VDen C
  | .val p => PrimTy.dflt p
  | .alias _ => none
  | .mem _ => none
  | .old => Storage.init C
  | .oldNet => []
  | .kint => (0 : Int)

/-- A value for each local a leaf binds, in order, at every type. -/
abbrev Vals (C : Contract) : Type := Nat → (t : LTy) → t.VDen C

open Classical in
/-- `v` first, then `ω`. -/
noncomputable def Vals.cons {t : LTy} (v : t.VDen C) (ω : Vals C) : Vals C
  | 0, u => if h : t = u then h ▸ v else ω 0 u
  | n + 1, u => ω n u

/-- **A leaf, run**: each update applied to the state, a bound local set to
the next value of `ω`, the last equation read; a premise is dropped. -/
noncomputable def chk {Γ : Ctx} (φ : Fml C Γ) : State C Γ → Vals C → Bool :=
  @Fml.rec C (fun Γ _ => State C Γ → Vals C → Bool)
    (fun _ _ => true)
    (fun a b σ _ => eqB (a.eval σ) (b.eval σ))
    (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ ih σ ω => ih σ ω)
    (fun _ U _ ih σ ω => ((U.applyV σ).map fun q => ih (land q.1.1 q.2) ω).getD false)
    (fun _ _ _ _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ t _ ih σ ω => ih (σ.push (ofV σ.H t (ω 0 t))) fun n => ω (n + 1))
    (fun _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ => false) Γ φ

theorem chk_sound {Γ : Ctx} (φ : Fml C Γ) : (σ : State C Γ) → (∀ ω, chk φ σ ω = true) →
    holds σ φ := by
  induction φ with
  | tt => exact fun _ _ => trivial
  | eq a b =>
    intro σ h
    have h : eqB (a.eval σ) (b.eval σ) = true := h fun _ t => LTy.vdflt t
    unfold eqB at h
    split at h
    · rename_i x y hx hy
      exact (holds_eq_of_eval hx hy).2 (of_decide_eq_true h)
    · cases h
  | imp _ ψ _ ih => exact fun σ h _ => ih σ h
  | upd m U φ ih =>
    intro σ h
    have h : ∀ ω, ((U.applyV σ).map fun q => chk φ (land q.1.1 q.2) ω).getD false = true := h
    show U.afterT m σ (holds · φ)
    rw [Upd.afterT_applyV]
    cases hq : U.applyV σ with
    | none => rw [hq] at h; cases h fun _ t => LTy.vdflt t
    | some q =>
      rw [hq] at h
      intro σ' hg hl
      have := ih _ h
      rwa [land_eq hg hl] at this
  | bind m x t φ ih =>
    intro σ h
    show m.forallB fun v : t.TDenote C σ.H => holds (σ.push v) φ
    refine Modality.forallB_intro fun v => ih _ fun ω => ?_
    have h := h (Vals.cons (LTy.VDen.ofT t v) ω)
    change chk φ (σ.push (ofV σ.H t (Vals.cons (LTy.VDen.ofT t v) ω 0 t))) ω = true at h
    have e : Vals.cons (LTy.VDen.ofT t v) ω 0 t = LTy.VDen.ofT t v := dif_pos rfl
    rwa [e, ofV_ofT] at h
  | _ => exact fun _ h => Bool.noConfusion (h fun _ t => LTy.vdflt t)

/-- A leaf partway run. -/
structure Cfg (C : Contract) where
  {Γ : Ctx}
  φ : Fml C Γ
  σ : State C Γ
  ω : Vals C
  /-- How many values of `ω` are used. -/
  k : Nat

/-- What is left to run. -/
noncomputable def Cfg.chk (c : Cfg C) : Bool := Cube.chk c.φ c.σ fun n => c.ω (n + c.k)

/-- One connective, an update or a binder run. -/
noncomputable def Cfg.step (c : Cfg C) : Option (Cfg C) :=
  @Fml.casesOn C (fun Γ _ => State C Γ → Option (Cfg C)) c.Γ c.φ
    (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ _ => none)
    (fun _ ψ σ => some ⟨ψ, σ, c.ω, c.k⟩)
    (fun _ U φ σ => (U.applyV σ).map fun q => ⟨φ, land q.1.1 q.2, c.ω, c.k⟩)
    (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ t φ σ => some ⟨φ, σ.push (ofV σ.H t (c.ω c.k t)), c.ω, c.k + 1⟩)
    (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ => none) c.σ

theorem Cfg.chk_step : (c : Cfg C) → {d : Cfg C} → c.step = some d →
    c.chk = d.chk
  | ⟨φ, σ, ω, k⟩, d, h => by
    cases φ with
    | imp _ ψ => cases h; rfl
    | bind m x t φ =>
      cases h
      show Cube.chk φ (σ.push (ofV σ.H t (ω (0 + k) t))) (fun n => ω (n + 1 + k)) =
        Cube.chk φ (σ.push (ofV σ.H t (ω k t))) fun n => ω (n + (k + 1))
      rw [Nat.zero_add]
      simp only [Nat.add_assoc, Nat.add_comm 1 k]
    | upd m U φ =>
      change (U.applyV σ).map (fun q => (⟨φ, land q.1.1 q.2, ω, k⟩ : Cfg C)) = some d at h
      show ((U.applyV σ).map fun q => Cube.chk φ (land q.1.1 q.2) _).getD false = _
      cases hq : U.applyV σ with
      | none => rw [hq] at h; cases h
      | some q => rw [hq] at h; cases h; rfl
    | _ => cases h

/-- `n` steps. -/
noncomputable def Cfg.run : Nat → Cfg C → Option (Cfg C)
  | 0, c => some c
  | n + 1, c => c.step.bind (Cfg.run n)

theorem Cfg.chk_run : (n : Nat) → (c : Cfg C) → {d : Cfg C} →
    c.run n = some d → d.chk = true → c.chk = true
  | 0, _, _, h, hd => by cases h; exact hd
  | n + 1, c, d, h, hd => by
    change c.step.bind (Cfg.run n) = some d at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨c', h₁, h₂⟩ := h
    rw [Cfg.chk_step c h₁]
    exact Cfg.chk_run n c' h₂ hd

/-- `True` where `b` is `true`: the kernel evaluates `b` to check it. -/
@[reducible] def Holds (b : Bool) : Prop := @Bool.rec (fun _ => Prop) False True b

theorem of_holds {b : Bool} (h : Holds b) : b = true := by
  cases b with
  | false => exact h.elim
  | true => rfl

/-- Closes `b = true` where the kernel evaluates `b` to `true`. -/
elab "cube_eval" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, b, _) := (← whnfR (← instantiateMVars (← g.getType))).eq?
    | throwError "cube_eval: not an equation"
  g.assign (mkApp2 (mkConst ``of_holds) b (mkConst ``True.intro))

/-- A value the kernel computes at the type `T`, its constructors in head
position at every depth; a stuck part is the first of `keep` it is, else the smaller of what
it was and where it is stuck. -/
partial def nfVal (keep : Array Expr) (T e : Expr) : MetaM Expr := do
  let env ← getEnv
  let lctx ← getLCtx
  let w ← ofExceptKernelException (Kernel.whnf env lctx e)
  if w.isLit || w.isSort || w.isForall || w.isLambda || w.isFVar then return w
  let .const c us := w.getAppFn | return ← stuck env lctx w
  let some (.ctorInfo ci) := env.find? c | return ← stuck env lctx w
  let mut args := w.getAppArgs
  let T ← ofExceptKernelException (Kernel.whnf env lctx T)
  if T.isAppOf ci.induct then
    for a in T.getAppArgs, k in [0:ci.numParams] do args := args.set! k a
  if args.size != ci.numParams + ci.numFields then return w
  let mut ty := ci.type.instantiateLevelParams ci.levelParams us
  let mut out := mkConst c us
  for h : k in [0:args.size] do
    let .forallE _ d b _ := ty | return w
    let mut a := args[k]
    if k ≥ ci.numParams then
      if ← isProp d then
        a ← reprove env lctx d.headBeta a
      else unless (← whnf d).isSort do
        a ← nfVal keep d a
    out := .app out a
    ty := b.instantiate1 a
  return out
where
  /-- A small proof of `d`: the one that comes with a value holds the whole
  run before it. -/
  reprove (env : Environment) (lctx : LocalContext) (d a : Expr) : MetaM Expr := do
    if let some (_, l, r) := d.eq? then
      if Kernel.isDefEqGuarded env lctx l r then return ← mkEqRefl r
    if d.hasFVar then return a
    try mkDecideProof d catch _ => pure a
  stuck (env : Environment) (lctx : LocalContext) (w : Expr) : MetaM Expr := do
    for k in keep do
      if Kernel.isDefEqGuarded env lctx e k then return k
    return if (← w.numObjs) < (← e.numObjs) then w else e

/-- `cube_run n keep t, …`: the goal `Cfg.chk c = true` after `n` steps of
`c`, its state computed; the tail `l` of an array's old slots is kept too. -/
elab "cube_run " n:num " keep " ts:term,* : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, _) := (← whnfR (← instantiateMVars (← g.getType))).eq?
    | throwError "cube_run: not an equation"
  let c := l.appArg!
  let keep ← ts.getElems.mapM fun t => do instantiateMVars (← elabTerm t none)
  let mut keep := keep
  for x in ← getLCtx do
    if (← instantiateMVars x.type).isAppOf ``SList then
      let mut l := x.toExpr
      for _ in [0:8] do
        l ← mkAppM ``SList.ofList #[← mkAppM ``SList.toList #[l]]
        keep := keep.push l
  let C := l.appFn!.appArg!
  let run := mkApp3 (mkConst ``Cfg.run) C (mkRawNatLit n.getNat) c
  let W := fun e => do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  let r ← W run
  unless r.isAppOf ``Option.some do throwError "cube_run: the run halts or is stuck:{indentExpr r}"
  let d ← W r.appArg!
  let Γ ← nfVal keep (mkConst ``Ctx) (d.getArg! 1)
  let σ ← nfVal keep (mkApp2 (mkConst ``State) C Γ) (d.getArg! 3)
  let d := mkAppN d.getAppFn #[C, Γ, ← W (d.getArg! 2), σ, ← W (d.getArg! 4), ← W (d.getArg! 5)]
  let goal ← mkEq (mkApp2 (mkConst ``Cfg.chk) C d) (mkConst ``Bool.true)
  let new ← mkFreshExprSyntheticOpaqueMVar goal (← g.getTag)
  let hrun ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``Cfg) C) d)
  g.assign (mkAppN (mkConst ``Cfg.chk_run) #[C, mkRawNatLit n.getNat, c, d, hrun, new])
  replaceMainGoal [new.mvarId!]

end Solidity.Taclets.Cube
