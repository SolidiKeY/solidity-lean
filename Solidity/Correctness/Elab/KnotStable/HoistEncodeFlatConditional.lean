import Solidity.Correctness.Elab.HoistEncodeCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! Standard flat ABI encoding: cut agreement from its reached callback sites. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]

/-- The production nested-encoding dispatch test, in the input context. -/
def encodeHasNested (args : List RawExpr) (Γ : ECtx) : Bool :=
  args.any fun a => ((match synth C Γ.toNCtx a with
    | .ok (.mpath (.ref R) _) | .ok (.path (.ref R) _) =>
      AbiTy.of (.ref R) (placeShape C Γ a) ""
    | _ => none) : Option AbiTy).any (!·.flat)

/-- When nested dispatch declines at its initial test, no callback runs and
both the context/counter and memo are exactly the input state. -/
theorem encodeNested_flat_run
    (kind : RawExpr → ElabM AbiKind)
    (mem : RawExpr → ElabM (SProg C × String))
    (stmts : List RawStmt → ElabM (SProg C))
    (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hflat : encodeHasNested C args st.1 = false) :
    abiEncodeNested? C kind mem stmts args marks sel sc st memo =
      .ok ((none, st), memo) := by
  simp only [abiEncodeNested?, ctx, get, getThe, liftM, MonadLift.monadLift,
    MonadLiftT.monadLift, MonadStateOf.get, ReaderT.bind, StateT.bind, bind,
    ReaderT.pure, StateT.pure, pure, StateT.get, Except.bind, Except.pure]
  split
  · rename_i h
    change encodeHasNested C args st.1 = true at h
    rw [hflat] at h
    cases h
  · rfl

/-! Certificates record obligations, not assumed callback agreement. Their
bind/loop fields ask for later obligations only at actual successful outputs.
The elaborator below constructs these certificates from the production body;
it does not construct an alternative encoder. -/
namespace FlatEncode

structure Check {β : Type} (sc : ElabScope) (cut full : ElabM β) where
  sites : (ECtx × Nat) → CallMemo → Prop
  sound : ∀ st memo, sites st memo → cut sc st memo = full sc st memo

namespace Check

def same {β : Type} (sc : ElabScope) (x : ElabM β) : Check sc x x :=
  ⟨fun _ _ => True, fun _ _ _ => rfl⟩

def bind {β γ : Type} {sc : ElabScope} {x y : ElabM β}
    {f g : β → ElabM γ} (first : Check sc x y)
    (next : ∀ a, Check sc (f a) (g a)) : Check sc (x >>= f) (y >>= g) where
  sites st memo := first.sites st memo ∧ ∀ a st' memo',
    y sc st memo = .ok ((a, st'), memo') → (next a).sites st' memo'
  sound st memo h := by
    change (do let ((a, s), m) ← x sc st memo; f a sc s m) =
      (do let ((a, s), m) ← y sc st memo; g a sc s m)
    rw [first.sound st memo h.1]
    cases hr : y sc st memo with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨a, s⟩, m⟩
      exact (next a).sound s m (h.2 a s m hr)

def pureBind {β γ : Type} {sc : ElabScope} (a : β) {f g : β → ElabM γ}
    (next : Check sc (f a) (g a)) : Check sc (pure a >>= f) (pure a >>= g) :=
  ⟨next.sites, fun st memo h => next.sound st memo h⟩

def readBind {β : Type} {sc : ElabScope} {f g : ElabScope → ElabM β}
    (next : Check sc (f sc) (g sc)) : Check sc (read >>= f) (read >>= g) :=
  ⟨next.sites, fun st memo h => next.sound st memo h⟩

def throwBind {β γ : Type} (sc : ElabScope) (err : String) (f g : β → ElabM γ) :
    Check sc ((throw err : ElabM β) >>= f) (throw err >>= g) :=
  ⟨fun _ _ => True, fun _ _ _ => rfl⟩

def branch {β : Type} {sc : ElabScope} {c : Prop} [Decidable c]
    {x y x' y' : ElabM β} (ht : c → Check sc x x')
    (he : ¬c → Check sc y y') : Check sc (if c then x else y) (if c then x' else y') := by
  split
  · exact ht ‹_›
  · exact he ‹_›

def dbranch {β : Type} {sc : ElabScope} {c : Prop} [Decidable c]
    {x x' : c → ElabM β} {y y' : ¬c → ElabM β}
    (ht : ∀ h, Check sc (x h) (x' h)) (he : ∀ h, Check sc (y h) (y' h)) :
    Check sc (if h : c then x h else y h) (if h : c then x' h else y' h) := by
  split
  · exact ht _
  · exact he _

def loop {A B : Type} (sc : ElabScope)
    (f g : A → B → ElabM (ForInStep B))
    (body : ∀ a b, Check sc (f a b) (g a b)) :
    (xs : List A) → (init : B) → Check sc (forIn xs init f) (forIn xs init g)
  | [], init => same sc (pure init)
  | a :: as, init => by
    simp only [List.forIn_cons]
    exact bind (body a init) fun r => match r with
      | .done b => same sc (pure b)
      | .yield b => loop sc f g body as b

def stmts (C : Contract) (sc : ElabScope)
    (f g : RawStmt → ElabM (SProg C)) (body : ∀ s, Check sc (f s) (g s)) :
    (ss : List RawStmt) → Check sc (elabStmtsPWith C f ss) (elabStmtsPWith C g ss)
  | [] => same sc (pure [])
  | s :: ss => bind (body s) fun P =>
    bind (stmts C sc f g body ss) fun Q => same sc (pure (P ++ Q))

def request {α ι : Type} {β : ι → Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ι → ElabScope → α) (level : α) (k : ElabV2.Knot ι β) (i : ι)
    (sc : ElabScope) : Check sc (ElabV2.cut μ level k i) (k i) where
  sites _ _ := WellFoundedRelation.rel (μ i sc) level
  sound _ _ h := by simp only [ElabV2.cut, if_pos h]; rfl

/-- The parent owns nested dispatch. This boundary asks only for its actual
`none` result and exact common output state, never for flat-result equality. -/
def nested (C : Contract) [FreshNames] (sc : ElabScope)
    (kind : RawExpr → ElabM AbiKind)
    (mem mem' : RawExpr → ElabM (SProg C × String))
    (stmts stmts' : List RawStmt → ElabM (SProg C))
    (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr) :
    Check sc (abiEncodeNested? C kind mem stmts args marks sel)
      (abiEncodeNested? C kind mem' stmts' args marks sel) where
  sites st memo := ∃ st' memo',
    abiEncodeNested? C kind mem stmts args marks sel sc st memo = .ok ((none, st'), memo') ∧
    abiEncodeNested? C kind mem' stmts' args marks sel sc st memo = .ok ((none, st'), memo')
  sound _ _ h := by obtain ⟨_, _, hc, hf⟩ := h; exact hc.trans hf.symm

end Check

namespace Engine
open Lean Meta Elab Tactic

private def parts? (t : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if t.isAppOfArity ``Check 4 then
    let a := t.getAppArgs
    some (a[0]!, a[1]!, a[2]!, a[3]!)
  else none

private def mkCheck (β sc x y : Expr) : Expr := mkApp4 (mkConst ``Check) β sc x y

private def localCheck? (x y : Expr) : MetaM (Option Expr) := do
  let f := x.getAppFn
  unless f.isFVar do return none
  let args := x.getAppArgs
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if let some (_, _, l, r) := parts? ty.getForallBody then
      let n := args.size
      let bound (e : Expr) : Bool := e.getAppNumArgs == n &&
        (List.range n).all fun i => e.getAppArgs[i]! == .bvar (n - 1 - i)
      if l.getAppFn == f && ty.getForallBinderNames.length == n && bound l && bound r &&
          y == mkAppN r.getAppFn args then return some (mkAppN d.toExpr args)
  return none

/-- Avoid duplicate target hints for definitional rewrites; the resulting
certificate is still checked by Lean's kernel as an ordinary definition. -/
private def retargetGoal (g : MVarId) (target : Expr) : MetaM MVarId := g.withContext do
  let next ← mkFreshExprSyntheticOpaqueMVar target
  g.assign next
  return next.mvarId!

/-- Derive the site predicate and its soundness together. Unsupported syntax
is a remaining Lean goal, not an assumed agreement or a trusted fallback. -/
private partial def run (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let some (β, sc, x, y) := parts? (← instantiateMVars (← g.getType)) | return [g]
  let x := x.consumeMData
  let y := y.consumeMData
  let equal ← if x == y then pure true
    else if x.isAppOf ``Pure.pure && y.isAppOf ``Pure.pure then isDefEq x y else pure false
  if equal then
    g.assign (mkApp3 (mkConst ``Check.same) β sc x)
    return []
  let retarget (x' y' : Expr) := do
    run (← retargetGoal g (mkCheck β sc x' y'))
  let applyCheck (name : Lean.Name) := do
    let mut out := []
    for sub in ← g.apply (← mkConstWithFreshMVarLevels name) do
      let (_, sub) ← sub.intros
      out := out ++ (← run sub)
    return out
  if x.isAppOf ``abiEncodeNested? && y.isAppOf ``abiEncodeNested? then
    return ← applyCheck ``Check.nested
  if x.isAppOf ``ElabV2.cut then return ← applyCheck ``Check.request
  if x.isAppOf ``elabStmtsPWith && y.isAppOf ``elabStmtsPWith then
    return ← applyCheck ``Check.stmts
  match x, y with
  | .letE n tL vL bL _, .letE _ tR vR bR _ =>
    let sameType ← isDefEq tL tR
    if sameType && vL == vR then

      let (xv, g2) ← (← g.define n tL vL).intro1
      return ← run (← retargetGoal g2
        (mkCheck β sc (bL.instantiate1 (mkFVar xv)) (bR.instantiate1 (mkFVar xv))))
    if sameType && tL.isForall then

      let side ← forallTelescope tL fun as _ => do
        mkForallFVars as (← mkAppM ``Check #[sc, vL.beta as, vR.beta as])

      let ms ← mkFreshExprSyntheticOpaqueMVar side
      let (hs, g2) ← (← g.assert `hside side ms).intro1
      let (xL, g4) ← (← g2.define n tL vL).intro1
      let (xR, g6) ← (← g4.define n tL vR).intro1

      let g9 ← g6.withContext do
        let hyp ← forallTelescope tL fun as ty =>
          mkForallFVars as (mkCheck ty.appArg! sc (mkAppN (mkFVar xL) as) (mkAppN (mkFVar xR) as))
        let (_, g8) ← (← g6.assert `hjoin hyp (mkFVar hs)).intro1
        retargetGoal g8 (mkCheck β sc (bL.instantiate1 (mkFVar xL)) (bR.instantiate1 (mkFVar xR)))

      let (_, ms') ← ms.mvarId!.intros
      return (← run ms') ++ (← run g9)
    return ← retarget (bL.instantiate1 vL) (bR.instantiate1 vR)
  | _, _ => pure ()
  if x.isAppOfArity ``Bind.bind 6 && y.isAppOfArity ``Bind.bind 6 then
    let xa := x.getAppArgs; let ya := y.getAppArgs
    let (A, first, second, f, k) := (xa[2]!, xa[4]!, ya[4]!, xa[5]!, ya[5]!)
    if first == second then
      if first.isAppOfArity ``Pure.pure 4 then
        let a := first.appArg!
        let m ← mkFreshExprSyntheticOpaqueMVar (mkCheck β sc (f.beta #[a]) (k.beta #[a]))
        g.assign (mkAppN (mkConst ``Check.pureBind) #[A, β, sc, a, f, k, m])
        return ← run m.mvarId!
      if first.isAppOf ``MonadReader.read || first.isAppOf ``MonadReaderOf.read then
        let m ← mkFreshExprSyntheticOpaqueMVar (mkCheck β sc (f.beta #[sc]) (k.beta #[sc]))
        g.assign (mkAppN (mkConst ``Check.readBind) #[β, sc, f, k, m])
        return ← run m.mvarId!
      if first.isAppOf ``MonadExcept.throw || first.isAppOf ``throw then
        g.assign (mkAppN (mkConst ``Check.throwBind) #[A, β, sc, first.appArg!, f, k])
        return []
    let mx ← mkFreshExprSyntheticOpaqueMVar (mkCheck A sc first second)
    let ty ← withLocalDeclD `a A fun a =>
      mkForallFVars #[a] (mkCheck β sc (f.beta #[a]) (k.beta #[a]))
    let mf ← mkFreshExprSyntheticOpaqueMVar ty
    g.assign (mkAppN (mkConst ``Check.bind) #[A, β, sc, first, second, f, k, mx, mf])
    let (_, mf') ← mf.mvarId!.intro1
    return (← run mx.mvarId!) ++ (← run mf')
  if x.isAppOfArity ``ite 5 && y.isAppOfArity ``ite 5 then
    let xa := x.getAppArgs; let ya := y.getAppArgs
    let c := xa[1]!
    let dec ← whnf xa[2]!
    if dec.isAppOf ``Decidable.isTrue then return ← retarget xa[3]! ya[3]!
    if dec.isAppOf ``Decidable.isFalse then return ← retarget xa[4]! ya[4]!
    let mt ← mkFreshExprSyntheticOpaqueMVar (← mkArrow c (mkCheck β sc xa[3]! ya[3]!))
    let me ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot c) (mkCheck β sc xa[4]! ya[4]!))
    g.assign (mkAppN (mkConst ``Check.branch)
      #[β, sc, c, xa[2]!, xa[3]!, xa[4]!, ya[3]!, ya[4]!, mt, me])
    let (_, mt') ← mt.mvarId!.intro1; let (_, me') ← me.mvarId!.intro1
    return (← run mt') ++ (← run me')
  if x.isAppOfArity ``dite 5 && y.isAppOfArity ``dite 5 then
    return ← applyCheck ``Check.dbranch
  if x.isAppOfArity ``forIn 9 && y.isAppOfArity ``forIn 9 &&
      x.getAppArgs[1]!.isAppOf ``List then
    let xa := x.getAppArgs; let ya := y.getAppArgs
    let (A, B, f, k) := (xa[2]!, xa[4]!, xa[8]!, ya[8]!)
    let ty ← withLocalDeclD `a A fun a => withLocalDeclD `b B fun b => do
      mkForallFVars #[a, b] (← mkAppM ``Check #[sc, f.beta #[a, b], k.beta #[a, b]])
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    g.assign (mkAppN (mkConst ``Check.loop) #[A, B, sc, f, k, m, xa[6]!, xa[7]!])
    let (_, m') ← m.mvarId!.introN 2
    return ← run m'
  if let some pf ← localCheck? x y then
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
      if d.isFVar then
        if let some subs ← (do pure (some (← g.cases d.fvarId!))) <|> pure none then
          let mut out := []
          for s in subs do out := out ++ (← run s.mvarId)
          return out
    if let some subs ← (do pure (some (← Split.splitMatch g x))) <|> pure none then
      let mut out := []
      for s in subs do out := out ++ (← run s)
      return out
  return [g]

elab "encode_check" : tactic => do replaceMainGoal (← run (← getMainGoal))
end Engine
end FlatEncode

/-- Certificate construction is shared over the encoder's callback fields;
certificate data describe site obligations rather than assuming agreement. -/
def encodeFrontCertificate (rc rd : ElabRec C) (sc : ElabScope)
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr)
    (mem : ∀ a, FlatEncode.Check sc (rc.abiMemBytes a) (rd.abiMemBytes a))
    (stmts : ∀ ss, FlatEncode.Check sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    FlatEncode.Check sc (abiEncodeWith C rc true strs args marks sel)
      (abiEncodeWith C rd true strs args marks sel) := by
  unfold abiEncodeWith
  encode_check
  all_goals first | exact mem _ | exact stmts _

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The byte helper's capture request, or its callback-free named-memory path. -/
def encodeByteCertificate (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) (a : RawExpr) :
    FlatEncode.Check sc ((callBodyRec C (ElabV2.cut μ level k)).abiMemBytes a)
      ((callBodyRec C k).abiMemBytes a) := by
  change FlatEncode.Check sc (abiMemBytesWith C (fun s => ElabV2.cut μ level k (.stmt s)) a)
    (abiMemBytesWith C (fun s => k (.stmt s)) a)
  unfold abiMemBytesWith
  encode_check

/-- Standard encoding with the exact production callback record. -/
abbrev encodeFlatWithKnot (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr) :=
  abiEncodeWith C (callBodyRec C k) true strs args marks sel

/-- Structural coverage of the actual standard encoder. Every branch is
checked from its unchanged body, including every generated declaration. -/
def encodeFlatCertificate (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) :
    FlatEncode.Check sc (encodeFlatWithKnot C (ElabV2.cut μ level k) strs args marks sel)
      (encodeFlatWithKnot C k strs args marks sel) :=
  encodeFrontCertificate C _ _ sc strs args marks sel
    (encodeByteCertificate C μ level k sc)
    (fun ss => FlatEncode.Check.stmts C sc _ _
      (fun s => FlatEncode.Check.request μ level k (.stmt s) sc) ss)

/-- Nested-prefix `none` agreement, followed by strict decreases only at
callbacks actually reached in the flat continuation, at their exact states. -/
def encodeFlatSites (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  (encodeFlatCertificate C μ level k strs args marks sel sc).sites st memo

/-- Complete standard flat runs agree, including refusals, generated output,
context, fresh counter and memo. No concrete rank or whole-entry stability is asserted. -/
theorem encodeFlat_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : encodeFlatSites C μ level k strs args marks sel sc st memo) :
    encodeFlatWithKnot C (ElabV2.cut μ level k) strs args marks sel sc st memo =
      encodeFlatWithKnot C k strs args marks sel sc st memo :=
  (encodeFlatCertificate C μ level k strs args marks sel sc).sound st memo h

end Solidity.ElabAgree
