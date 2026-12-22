import Solidity.Correctness.Elab.Congruence

/-!
# Refinement of elaborator computations up to a designated refusal

`Up b sc x y`: from every state, `x` run at `sc` either refuses with `b` or runs
exactly as `y`.  Read as an order, `throw b` is least, and the elaborator's arms
are monotone in their callbacks wherever no refusal is observed.  `up_run` is
`ElabAgree.agree_run` at this relation.
-/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree

/-- `x` refines to `y` at the scope `sc`: it refuses with `b` or runs as `y`. -/
def Up {α : Type} (b : String) (sc : ElabScope) (x y : ElabM α) : Prop :=
  ∀ st m, x sc st m = .error b ∨ x sc st m = y sc st m

variable {b : String} {sc : ElabScope}

theorem up_refl {α : Type} (b : String) (sc : ElabScope) (x : ElabM α) : Up b sc x x :=
  fun _ _ => .inr rfl

theorem up_of_agree {α : Type} {x y : ElabM α} (h : Agree sc x y) : Up b sc x y :=
  fun st m => .inr (h st m)

/-- A bind: its first stage, then the continuations at its outputs. -/
theorem up_bind {α β : Type} {b : String} {sc : ElabScope} {x y : ElabM α} {f g : α → ElabM β}
    (hx : Up b sc x y) (hf : ∀ a, Out sc x a → Up b sc (f a) (g a)) :
    Up b sc (x >>= f) (y >>= g) := by
  intro st m
  change (do let ((a, s), n) ← x sc st m; f a sc s n) = _ ∨
    (do let ((a, s), n) ← x sc st m; f a sc s n) = (do let ((a, s), n) ← y sc st m; g a sc s n)
  rcases hx st m with e | e
  · exact .inl (by rw [e]; rfl)
  · rw [← e]
    cases he : x sc st m with
    | error err => exact .inr rfl
    | ok v => exact hf v.1.1 ⟨st, m, v.1.2, v.2, he⟩ v.1.2 v.2

/-- A list loop whose bodies refine at the list's elements. -/
theorem up_forIn {α β : Type} {b : String} {sc : ElabScope} (xs : List α) (init : β)
    (f g : α → β → ElabM (ForInStep β)) (h : ∀ a ∈ xs, ∀ s, Up b sc (f a s) (g a s)) :
    Up b sc (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact up_refl _ _ _
  | cons a as ih =>
    simp only [List.forIn_cons]
    refine up_bind (h a (by simp) init) fun r _ => ?_
    cases r with
    | done s => exact up_refl _ _ _
    | yield s => exact ih s fun x hx => h x (by simp [hx])

theorem up_ite {α : Type} {b : String} {sc : ElabScope} {c : Prop} [Decidable c]
    {x y x' y' : ElabM α} (ht : c → Up b sc x x') (he : ¬c → Up b sc y y') :
    Up b sc (if c then x else y) (if c then x' else y') := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem up_dite {α : Type} {b : String} {sc : ElabScope} {c : Prop} [Decidable c]
    {x x' : c → ElabM α} {y y' : ¬c → ElabM α}
    (ht : ∀ h, Up b sc (x h) (x' h)) (he : ∀ h, Up b sc (y h) (y' h)) :
    Up b sc (if h : c then x h else y h) (if h : c then x' h else y' h) := by
  split
  · exact ht _
  · exact he _

theorem up_read_bind {β : Type} {b : String} {sc : ElabScope} {f g : ElabScope → ElabM β}
    (h : Up b sc (f sc) (g sc)) : Up b sc (read >>= f) (read >>= g) :=
  fun st m => h st m

theorem up_pure_bind {α β : Type} {b : String} {sc : ElabScope} (a : α) {f g : α → ElabM β}
    (h : Up b sc (f a) (g a)) : Up b sc (pure a >>= f) (pure a >>= g) :=
  fun st m => h st m

theorem up_throw_bind {α β : Type} {b : String} {sc : ElabScope} (e : String)
    (f g : α → ElabM β) : Up b sc ((throw e : ElabM α) >>= f) (throw e >>= g) :=
  fun _ _ => .inr rfl

/-- A computation in a changed scope. -/
theorem up_reader {α : Type} {f : ElabScope → ElabScope} {x y : ElabM α}
    (h : Up b (f sc) x y) : Up b sc (withReader f x) (withReader f y) := h

/-- A handler observes a refusal, so its computation must agree exactly. -/
theorem up_catch {α : Type} {x y : ElabM α} {f g : String → ElabM α}
    (h : Agree sc x y) (hf : ∀ e, Up b sc (f e) (g e)) :
    Up b sc (tryCatch x f) (tryCatch y g) := by
  intro st m
  change Except.tryCatch (x sc st m) (fun e => f e sc st m) = _ ∨
    Except.tryCatch (x sc st m) (fun e => f e sc st m) =
      Except.tryCatch (y sc st m) (fun e => g e sc st m)
  rw [← h st m]
  cases x sc st m with
  | error e => exact hf e st m
  | ok a => exact .inr rfl

namespace Engine
open Lean Meta Elab Tactic

/-- The parts `(α, sc, x, y)` of a goal `Up b sc x y`. -/
def parts? (t : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  if t.isAppOfArity ``Solidity.ElabRefine.Up 5 then
    let a := t.getAppArgs
    some (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!)
  else none

def mkUp (α b sc x y : Expr) : Expr := mkApp5 (mkConst ``Solidity.ElabRefine.Up) α b sc x y

/-- A hypothesis `∀ as, Up b sc (f as) (g as)` for the local `f` heading `x`. -/
def localUp? (x y : Expr) : MetaM (Option Expr) := do
  let f := x.getAppFn
  unless f.isFVar do return none
  let args := x.getAppArgs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let body := ty.getForallBody
    if let some (_, _, _, l, r) := parts? body then
      let n := args.size
      let bound (e : Expr) : Bool := e.getAppNumArgs == n &&
        (List.range n).all fun i => e.getAppArgs[i]! == .bvar (n - 1 - i)
      if l.getAppFn == f && ty.getForallBinderNames.length == n && bound l && bound r &&
          y == mkAppN r.getAppFn args then
        return some (mkAppN d.toExpr args)
  return none

/-- Continue at a definitionally equal target, without recording the old one:
the program copies a type hint would keep dominate the proof's size. -/
def retype (g : MVarId) (t : Expr) : MetaM MVarId := g.withContext do
  let m ← mkFreshExprSyntheticOpaqueMVar t (← g.getTag)
  g.assign m
  return m.mvarId!

/-- Close a goal holding an equation between two different constructors. -/
def closeClash (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    let some (cl, _) ← constructorApp? l | continue
    let some (cr, _) ← constructorApp? r | continue
    if cl.name != cr.name then
      g.assign (← mkNoConfusion (← g.getType) d.toExpr)
      return true
  return false

/-- Prove `Up b sc x y` for two computations of the same shape, returning
the goals it leaves: the invocations at which the two differ. -/
partial def run (inl : List Nat) (cnt : IO.Ref Nat) (g : MVarId) :
    MetaM (List MVarId) := g.withContext do
  let t ← g.getType
  let some (α, b, sc, x, y) := parts? t | return [g]
  if x == y then
    g.assign (mkApp4 (mkConst ``Solidity.ElabRefine.up_refl) α b sc x)
    return []
  let retarget (x' y' : Expr) : MetaM (List MVarId) := do
    run inl cnt (← retype g (mkUp α b sc x' y'))
  match x, y with
  | .letE n tL vL bL _, .letE _ tR vR bR _ =>
    if tL == tR && vL == vR then
      let (xv, g2) ← (← g.define n tL vL).intro1
      let g3 ← retype g2
        (mkUp α b sc (bL.instantiate1 (mkFVar xv)) (bR.instantiate1 (mkFVar xv)))
      return ← run inl cnt g3
    let idx ← cnt.modifyGet fun k => (k, if vL.isLambda then k + 1 else k)
    if vL.isLambda && inl.contains idx then
      return ← retarget (bL.instantiate1 vL) (bR.instantiate1 vR)
    let jp? ← (do
      unless tL == tR && vL.isLambda && vR.isLambda do return none
      let r ← withLocalDeclD n tL fun xL => withLocalDeclD n tL fun xR => do
        let hyp ← forallTelescope tL fun as _ => do
          mkForallFVars as (← mkAppM ``Solidity.ElabRefine.Up #[b, sc, mkAppN xL as, mkAppN xR as])
        let side ← forallTelescope tL fun as _ => do
          mkForallFVars as (← mkAppM ``Solidity.ElabRefine.Up
            #[b, sc, (mkAppN vL as).headBeta, (mkAppN vR as).headBeta])
        pure (← mkLambdaFVars #[xL, xR] hyp, side)
      pure (some r) : MetaM (Option (Expr × Expr))) <|> pure none
    match jp? with
    | some (hypOf, side) =>
      let ms ← mkFreshExprSyntheticOpaqueMVar side
      let g1 ← g.assert `hside side ms
      let (hs, g2) ← g1.intro1
      let (xL, g4) ← (← g2.define n tL vL).intro1
      let (xR, g6) ← (← g4.define n tL vR).intro1
      let g9 ← g6.withContext do
        let hyp := hypOf.beta #[mkFVar xL, mkFVar xR]
        let g7 ← g6.assert `hjp hyp (mkFVar hs)
        let (_, g8) ← g7.intro1
        retype g8 (mkUp α b sc (bL.instantiate1 (mkFVar xL)) (bR.instantiate1 (mkFVar xR)))
      let (_, ms') ← ms.mvarId!.intros
      return (← run inl cnt ms') ++ (← run inl cnt g9)
    | none =>
      if tL == tR && vL.isLambda && vR.isLambda then
        let me ← mkFreshExprSyntheticOpaqueMVar (← mkEq vL vR)
        let m ← mkFreshExprSyntheticOpaqueMVar (.forallE n tL (mkUp α b sc bL bR) .default)
        let motive := Expr.lam n tL (mkUp α b sc (bL.instantiate1 vL) bR) .default
        g.assign (← mkAppOptM ``Eq.subst #[none, motive, vL, vR, me, mkApp m vL])
        let (_, m') ← m.mvarId!.intro n
        return me.mvarId! :: (← run inl cnt m')
      return ← retarget (bL.instantiate1 vL) (bR.instantiate1 vR)
  | _, _ => pure ()
  if x.isAppOfArity ``Bind.bind 6 && y.isAppOfArity ``Bind.bind 6 then
    let xa := x.getAppArgs
    let ya := y.getAppArgs
    if xa[2]! == ya[2]! then
      let (α₁, x₁, f, y₁, k) := (xa[2]!, xa[4]!, xa[5]!, ya[4]!, ya[5]!)
      if x₁ == y₁ then
        if x₁.isAppOf ``MonadReader.read || x₁.isAppOf ``MonadReaderOf.read then
          let m ← mkFreshExprSyntheticOpaqueMVar (mkUp α b sc (f.beta #[sc]) (k.beta #[sc]))
          g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_read_bind) #[α, b, sc, f, k, m])
          return ← run inl cnt m.mvarId!
        if x₁.isAppOfArity ``Pure.pure 4 then
          let a := x₁.appArg!
          let m ← mkFreshExprSyntheticOpaqueMVar (mkUp α b sc (f.beta #[a]) (k.beta #[a]))
          g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_pure_bind) #[α₁, α, b, sc, a, f, k, m])
          return ← run inl cnt m.mvarId!
        if x₁.isAppOfArity ``MonadExcept.throw 5 || x₁.isAppOfArity ``throw 5 then
          g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_throw_bind) #[α₁, α, b, sc, x₁.appArg!, f, k])
          return []
      let mx ← mkFreshExprSyntheticOpaqueMVar (mkUp α₁ b sc x₁ y₁)
      let fty ← withLocalDeclD `a α₁ fun a =>
        withLocalDeclD `ha (mkApp4 (mkConst ``Solidity.ElabAgree.Out) α₁ sc x₁ a) fun h =>
          mkForallFVars #[a, h] (mkUp α b sc (f.beta #[a]) (k.beta #[a]))
      let mf ← mkFreshExprSyntheticOpaqueMVar fty
      g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_bind) #[α₁, α, b, sc, x₁, y₁, f, k, mx, mf])
      let (_, mf') ← mf.mvarId!.introN 2
      return (← run inl cnt mx.mvarId!) ++ (← run inl cnt mf')
  if x.isAppOfArity ``ite 5 && y.isAppOfArity ``ite 5 then
    let xa := x.getAppArgs
    let ya := y.getAppArgs
    if xa[1]! == ya[1]! then
      let c := xa[1]!
      let mt ← mkFreshExprSyntheticOpaqueMVar (← mkArrow c (mkUp α b sc xa[3]! ya[3]!))
      let me ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot c) (mkUp α b sc xa[4]! ya[4]!))
      g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_ite)
        #[α, b, sc, c, xa[2]!, xa[3]!, xa[4]!, ya[3]!, ya[4]!, mt, me])
      let (_, mt') ← mt.mvarId!.intro1
      let (_, me') ← me.mvarId!.intro1
      return (← run inl cnt mt') ++ (← run inl cnt me')
  if x.isAppOfArity ``dite 5 && y.isAppOfArity ``dite 5 then
    let xa := x.getAppArgs
    let ya := y.getAppArgs
    if xa[1]! == ya[1]! then
      let c := xa[1]!
      let tty ← withLocalDeclD `h c fun h =>
        mkForallFVars #[h] (mkUp α b sc (xa[3]!.beta #[h]) (ya[3]!.beta #[h]))
      let ety ← withLocalDeclD `h (mkNot c) fun h =>
        mkForallFVars #[h] (mkUp α b sc (xa[4]!.beta #[h]) (ya[4]!.beta #[h]))
      let mt ← mkFreshExprSyntheticOpaqueMVar tty
      let me ← mkFreshExprSyntheticOpaqueMVar ety
      g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_dite)
        #[α, b, sc, c, xa[2]!, xa[3]!, ya[3]!, xa[4]!, ya[4]!, mt, me])
      let (_, mt') ← mt.mvarId!.intro1
      let (_, me') ← me.mvarId!.intro1
      return (← run inl cnt mt') ++ (← run inl cnt me')
  if x.isAppOfArity ``forIn 9 && y.isAppOfArity ``forIn 9 then
    let xa := x.getAppArgs
    let ya := y.getAppArgs
    if xa[1]!.isAppOf ``List && xa[6]! == ya[6]! && xa[7]! == ya[7]! then
      let (el, st, xs, f, k) := (xa[2]!, xa[4]!, xa[6]!, xa[8]!, ya[8]!)
      let ty ← withLocalDeclD `a el fun a => do
        withLocalDeclD `hm (← mkAppM ``Membership.mem #[xs, a]) fun hm =>
          withLocalDeclD `b st fun s => do
            mkForallFVars #[a, hm, s]
              (mkUp (← inferType (f.beta #[a, s])).appArg! b sc (f.beta #[a, s]) (k.beta #[a, s]))
      let m ← mkFreshExprSyntheticOpaqueMVar ty
      g.assign (mkAppN (mkConst ``Solidity.ElabRefine.up_forIn) #[el, st, b, sc, xs, xa[7]!, f, k, m])
      let (_, m') ← m.mvarId!.introN 3
      return ← run inl cnt m'
  if let some pf ← localUp? x y then
    g.assign pf
    return []
  if x.getAppFn.isFVar && y.getAppFn.isFVar then
    if let some vL ← x.getAppFn.fvarId!.getValue? then
      if let some vR ← y.getAppFn.fvarId!.getValue? then
        return ← retarget (vL.beta x.getAppArgs) (vR.beta y.getAppArgs)
  let x' ← withConfig (fun c => { c with zeta := false }) (whnfCore x)
  let y' ← withConfig (fun c => { c with zeta := false }) (whnfCore y)
  if x' != x || y' != y then return ← retarget x' y'
  if let some app ← matchMatcherApp? x then
    for d in app.discrs do
      -- the index of another discriminant is split with it
      let index ← app.discrs.anyM fun e => do
        pure (d.isFVar && e != d && (← inferType e).containsFVar d.fvarId!)
      if d.isFVar && !index then
        let g ← (do
          let some v ← d.fvarId!.getValue? | pure g
          let g1 ← g.assert `hdef (← mkEq d v) (← mkEqRefl d)
          pure (← g1.intro1).2 : MetaM MVarId) <|> pure g
        let r ← (do pure (some (← g.cases d.fvarId!)) : MetaM _) <|> pure none
        if let some subs := r then
          let mut out := []
          for s in subs do out := out ++ (← run inl cnt s.mvarId)
          return out
    let r ← (do pure (some (← Split.splitMatch g x)) : MetaM (Option (List MVarId))) <|> pure none
    if let some subs := r then
      let mut out := []
      for s in subs do
        -- an alternative another constructor's discriminant excludes
        if ← closeClash s then continue
        out := out ++ (← run inl cnt s)
      return out
  return [g]

/-- Reduce an `Up` goal to the invocations at which its two sides differ. -/
elab "up_run" inl:(num)* : tactic => do
  let gs ← run (inl.toList.map (·.getNat)) (← IO.mkRef 0) (← getMainGoal)
  replaceMainGoal gs

/-- Close `Up b sc (rc.f as) (rd.f as)` with the field `f` of a record of refinements. -/
elab "up_field " h:ident : tactic => withMainContext do
  let some (_, _, _, x, _) := parts? (← instantiateMVars (← getMainTarget)) | throwError "not Up"
  let .const n _ := x.getAppFn | throwError "no field"
  let field := mkIdent (.str .anonymous n.getString!)
  evalTactic (← `(tactic| with_reducible apply ($h).$field:ident))

end Engine

end Solidity.ElabRefine
