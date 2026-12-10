import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-! Floor preservation at the actual recursive invocations of the try arm. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Semantics

/-- The three record fields invoked by statement-1 try elaboration. -/
inductive TryEntry (C : Contract) where
  | self (g : String) (Γ : NCtx) (args : List (ExtArg C Γ.ctx)) (ρ : Ctx)
  | stmts (ss : List RawStmt)
  | scope (Γ : NCtx) (ss : List RawStmt)

def TryEntry.Result {C : Contract} : TryEntry C → Type
  | .self _ Γ _ ρ =>
    Option ((ps : Ctx) × (Γf : Ctx) × Args C Γ.ctx ps × Prog C (ρ ++ ps) Γf)
  | .stmts _ => SProg C
  | .scope Γ _ => Blk C Γ.ctx

def TryEntry.action {C : Contract} (rc : ElabRec C) (i : TryEntry C) : ElabM i.Result :=
  match i with
  | .self g Γ args ρ => rc.trySelfBody g (Γ := Γ) args ρ
  | .stmts ss => rc.elabStmtsP ss
  | .scope Γ ss => rc.elabScope Γ ss

/-- Complete actual input of one recursive invocation. -/
structure TrySite (C : Contract) where
  entry : TryEntry C
  reader : ElabScope
  state : ECtx × Nat
  memo : CallMemo

/-- A local induction obligation at this input, preserving all output data. -/
def TrySite.Floor {C : Contract} (n : Nat) (rc : ElabRec C) (s : TrySite C) : Prop :=
  ∀ b st' memo', n ≤ s.state.2 →
    run (s.entry.action rc) s.reader s.state s.memo = .ok ((b, st'), memo') → n ≤ st'.2

/-- A production execution trace. A primitive floor is proved locally; callbacks
are recorded without assuming any floor. Failed prefixes have no suffix sites. -/
inductive TryTrace (C : Contract) (rc : ElabRec C) :
    {α : Type} → ElabM α → ElabScope → (ECtx × Nat) → CallMemo → List (TrySite C) → Prop
  | primitive {α : Type} {x : ElabM α} {sc : ElabScope}
      {st : ECtx × Nat} {memo : CallMemo} (h : Above st.2 x) :
      @TryTrace C rc α x sc st memo []
  | call (i : TryEntry C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
      TryTrace C rc (i.action rc) sc st memo [⟨i, sc, st, memo⟩]
  | bindError {α β} {x : ElabM α} {f : α → ElabM β} {sc st memo es err}
      (prior : TryTrace C rc x sc st memo es)
      (failed : run x sc st memo = .error err) :
      TryTrace C rc (x >>= f) sc st memo es
  | bindOk {α β} {x : ElabM α} {f : α → ElabM β} {sc st memo es v next nextMemo fs}
      (prior : TryTrace C rc x sc st memo es)
      (returned : run x sc st memo = .ok ((v, next), nextMemo))
      (suffix : TryTrace C rc (f v) sc next nextMemo fs) :
      TryTrace C rc (x >>= f) sc st memo (es ++ fs)
  | get {α} {f : ECtx × Nat → ElabM α} {sc st memo es}
      (suffix : TryTrace C rc (f st) sc st memo es) :
      TryTrace C rc (get >>= f) sc st memo es
  | read {α} {f : ElabScope → ElabM α} {sc st memo es}
      (suffix : TryTrace C rc (f sc) sc st memo es) :
      TryTrace C rc (read >>= f) sc st memo es

/-- The parent needs floors only at members of the actual execution trace. -/
theorem TryTrace.floor {C : Contract} {rc : ElabRec C} {α x sc st memo sites}
    (trace : @TryTrace C rc α x sc st memo sites) (n : Nat) :
    (∀ site ∈ sites, site.Floor n rc) →
    ∀ b st' memo', n ≤ st.2 → run x sc st memo = .ok ((b, st'), memo') → n ≤ st'.2 := by
  induction trace with
  | primitive h =>
    intro _ b st' memo' hn hr
    exact Nat.le_trans hn (h _ _ _ _ _ _ (Nat.le_refl _) hr)
  | call i sc st memo =>
    intro hs b st' memo' hn hr
    exact hs ⟨i, sc, st, memo⟩ (List.mem_singleton_self _) b st' memo' hn hr
  | bindError prior failed ih =>
    intro _ b st' memo' _ hr
    obtain ⟨_, _, _, hx, _⟩ := (bind_ran _ _ _ _ _ _).1 hr
    rw [failed] at hx
    cases hx
  | bindOk prior returned suffix ihp ihs =>
    intro hs b st' memo' hn hr
    obtain ⟨_, _, _, hx, hf⟩ := (bind_ran _ _ _ _ _ _).1 hr
    rw [returned] at hx
    cases hx
    exact ihs (fun s h => hs s (List.mem_append_right _ h)) _ _ _
      (ihp (fun s h => hs s (List.mem_append_left _ h)) _ _ _ hn returned) hf
  | get suffix ih => exact ih
  | read suffix ih => exact ih

private def try_bind_receipt {C : Contract} {rc : ElabRec C}
    {α β : Type} {x : ElabM α} {f : α → ElabM β} {sc st memo}
    (prior : { es // TryTrace C rc x sc st memo es })
    (suffix : ∀ v next nextMemo, run x sc st memo = .ok ((v, next), nextMemo) →
      { fs // TryTrace C rc (f v) sc next nextMemo fs }) :
    { sites // TryTrace C rc (x >>= f) sc st memo sites } := by
  obtain ⟨es, hp⟩ := prior
  cases h : run x sc st memo with
  | error err => exact ⟨es, .bindError hp h⟩
  | ok result =>
    rcases result with ⟨⟨v, next⟩, nextMemo⟩
    obtain ⟨fs, hq⟩ := suffix v next nextMemo h
    exact ⟨es ++ fs, .bindOk hp h hq⟩

private def try_get_receipt {C : Contract} {rc : ElabRec C} {α : Type}
    {f : ECtx × Nat → ElabM α} {sc st memo}
    (h : { es // TryTrace C rc (f st) sc st memo es }) :
    { es // TryTrace C rc (get >>= f) sc st memo es } := ⟨h.val, .get h.property⟩
private def try_read_receipt {C : Contract} {rc : ElabRec C} {α : Type}
    {f : ElabScope → ElabM α} {sc st memo}
    (h : { es // TryTrace C rc (f sc) sc st memo es }) :
    { es // TryTrace C rc (read >>= f) sc st memo es } := ⟨h.val, .read h.property⟩
private def try_pure_receipt {C : Contract} {rc : ElabRec C} {α β : Type}
    (v : α) {f : α → ElabM β} {sc st memo}
    (h : { es // TryTrace C rc (f v) sc st memo es }) :
    { es // TryTrace C rc (pure v >>= f) sc st memo es } := by
  simpa only [pure_bind] using h

/-- Restoring saved locals retains the actual current counter and memo. -/
theorem try_restore_above (n : Nat) (saved : ECtx) :
    Above n (do let (_, k) ← get; set (saved, k) : ElabM PUnit) := by
  apply above_get
  intro s hs
  exact above_set hs

private theorem try_mapM_above {α β : Type} {n : Nat} (xs : List α)
    (f : α → ElabM β) (hf : ∀ a, Above n (f a)) : Above n (xs.mapM f) := by
  induction xs with
  | nil => exact above_pure _ _
  | cons a xs ih =>
    simp only [List.mapM_cons]
    exact above_bind (hf a) fun _ => above_bind ih fun _ => above_pure _ _

scoped macro "try_primitive_step" : tactic => `(tactic| (first
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact above_liftM _ _
  | with_reducible exact nctx_above _
  | with_reducible exact simpleOf_above _ _ _ _
  | with_reducible exact synthM_above _ _ _
  | with_reducible exact declare_above _ _ _ _
  | with_reducible exact declareShape_above _ _ _
  | with_reducible exact above_set (by first | assumption | exact Nat.le_refl _)
  | with_reducible refine above_get fun s hs => ?_
  | with_reducible refine above_read fun sc => ?_
  | with_reducible apply above_bind
  | with_reducible apply above_forIn
  | with_reducible apply try_mapM_above
  | (with_reducible intro _; try dsimp only)
  | split | dsimp only))

/- The walker reads the unchanged elaborator term. Callback-free portions get
proved primitive floors; the three record projections become concrete sites. -/
syntax (name := tryFloorReceiptStep) "try_floor_receipt_step" : tactic
open Lean Meta Elab Tactic in
@[tactic tryFloorReceiptStep] def evalTryFloorReceiptStep : Tactic := fun _ => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``Subtype do throwError "expected production receipt"
  let body := t.appArg!.bindingBody!
  unless body.isAppOf ``TryTrace do throwError "expected TryTrace"
  let rc := body.getAppArgs[1]!
  unless rc.isFVar do throwError "expected fixed callback record"
  let retarget (g : MVarId) (op : Expr) : MetaM MVarId := do
    let normalized := mkAppN body.getAppFn (body.getAppArgs.set! 3 op)
    let predicate := mkLambda t.appArg!.bindingName! .default t.appArg!.bindingDomain! normalized
    g.change (mkAppN t.getAppFn (t.getAppArgs.set! 1 predicate))
  let mut op := body.getAppArgs[3]!.consumeMData.headBeta
  while op.isLet do
    let value := op.letValue!
    if value.isLambda && value.containsFVar rc.fvarId! && op.letBody!.hasLooseBVar 0 then
      let closed ← mkLambdaFVars #[rc] value
      let family ← mkAuxDefinition (← Term.mkAuxName `try_production_family)
        (← inferType closed) closed
      let (v, g) ← (← (← getMainGoal).define op.letName! (← inferType closed) family).intro1
      let g ← withTransparency .default <| retarget g (op.letBody!.instantiate1 (mkApp (mkFVar v) rc))
      g.withContext do
        let sideType ← lambdaTelescope value fun params _ => do
          withLocalDeclD `scope (← inferType body.getAppArgs[4]!) fun sc => do
          withLocalDeclD `state (← inferType body.getAppArgs[5]!) fun st => do
          withLocalDeclD `memo (← inferType body.getAppArgs[6]!) fun memo => do
            let action := mkAppN (mkApp (mkFVar v) rc) params
            let prop ← withLocalDeclD `sites (mkApp (mkConst ``List [0])
                (mkApp (mkConst ``TrySite) body.getAppArgs[0]!)) fun sites => do
              let tr ← mkAppM ``TryTrace #[body.getAppArgs[0]!, rc, action, sc, st, memo, sites]
              mkAppM ``Subtype #[← mkLambdaFVars #[sites] tr]
            mkForallFVars (params ++ #[sc, st, memo]) prop
        let side ← mkFreshExprSyntheticOpaqueMVar sideType
        let (_, proof) ← side.mvarId!.intros
        let saved ← getGoals
        setGoals [proof]
        evalTactic (← `(tactic| with_reducible repeat' first
          | contradiction | try_floor_receipt_step | intro v))
        unless (← getGoals).isEmpty do
          throwTacticEx `try_floor_receipt_step (← getMainGoal) "unfinished production continuation"
        setGoals saved
        let receipt ← mkAuxDefinition (← Term.mkAuxName `try_production_receipt)
          sideType (← instantiateMVars side)
        let (_, main) ← (← g.assert `production_trace sideType receipt).intro1
        replaceMainGoal [main]
      return
    op := (op.letBody!.instantiate1 value).consumeMData.headBeta
  if op.getAppFn.isFVar then
    for d in ← getLCtx do
      if d.type.containsFVar op.getAppFn.fvarId! && d.type.getForallBody.isAppOf ``Subtype then
        let saved ← saveState
        try
          let gs ← (← getMainGoal).apply d.toExpr
          if gs.isEmpty then
            replaceMainGoal []
            return
        catch _ => pure ()
        saved.restore
    let d ← op.getAppFn.fvarId!.getDecl
    let some value := d.value? | throwError "untraced callback family"
    replaceMainGoal [← retarget (← getMainGoal) (mkAppN value op.getAppArgs).headBeta]
  else if op.isAppOf ``ElabRec.elabStmtsP then
    evalTactic (← `(tactic| exact ⟨_, .call (.stmts _) _ _ _⟩))
  else if op.isAppOf ``ElabRec.elabScope then
    evalTactic (← `(tactic| exact ⟨_, .call (.scope _ _) _ _ _⟩))
  else if op.isAppOf ``ElabRec.trySelfBody then
    evalTactic (← `(tactic| exact ⟨_, .call (.self _ _ _ _) _ _ _⟩))
  else if op.getAppFn.constName?.any (fun n => n.getString!.startsWith "try_production_family") then
    let some value ← unfoldDefinition? op (ignoreTransparency := true) | throwError "missing production family"
    replaceMainGoal [← withTransparency .default <| retarget (← getMainGoal) value]
  else if !op.containsFVar rc.fvarId! then
    replaceMainGoal [← retarget (← getMainGoal) op]
    evalTactic (← `(tactic| refine ⟨[], .primitive ?_⟩))
    evalTactic (← `(tactic| repeat (any_goals try_primitive_step)))
  else if op.isAppOf ``Bind.bind then
    let prior := op.getAppArgs[4]!
    if prior.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| apply try_pure_receipt))
    else if prior.getAppFn.constName?.any (fun n => n.toString.endsWith ".get") then
      evalTactic (← `(tactic| apply try_get_receipt))
    else if prior.getAppFn.constName?.any (fun n => n.toString.endsWith ".read") then
      evalTactic (← `(tactic| apply try_read_receipt))
    else
      evalTactic (← `(tactic| apply try_bind_receipt))
  else
    replaceMainGoal [← retarget (← getMainGoal) op]
    evalTactic (← `(tactic| split))

/-- The concrete trace follows the actual arm, including refusing paths and
captured return/decode decisions. It does not assume any recursive floor. -/
def tryCall_receipt [FreshNames] (C : Contract) (rc : ElabRec C)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    { sites // TryTrace C rc
      (elabStmt1With C rc (.tryCall e g args rets ok err code pnc other)) sc st memo sites } := by
  unfold elabStmt1With
  dsimp -zeta only
  with_reducible repeat' first | contradiction | try_floor_receipt_step | intro v

/-- Floor preservation through actual statement-1 try elaboration. The only
recursive premises concern sites in the concrete trace at the supplied reader,
locals/counter and memo; each preserves the complete successful output relation.
Whole-run callback discharge and recursive/memo composition belong to the parent. -/
theorem elabStmt1With_tryCall_above [FreshNames] (C : Contract) (rc : ElabRec C)
    (n : Nat) (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt)
    (code : Option String) (pnc other : List RawStmt)
    (floors : ∀ (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo), n ≤ st.2 → ∀ site,
      site ∈ (tryCall_receipt C rc e g args rets ok err code pnc other sc st memo).val →
      site.Floor n rc) :
    Above n (elabStmt1With C rc (.tryCall e g args rets ok err code pnc other)) := by
  intro sc st memo b st' memo' hn hr
  exact (tryCall_receipt C rc e g args rets ok err code pnc other sc st memo).property.floor n
    (floors sc st memo hn) b st' memo' hn hr

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
