import Solidity.Correctness.Elab.StmtClosureTry
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
/-! Fixed production receipts and conditional try/catch cutoff agreement. -/
namespace Solidity.ElabAgree.StmtTryConditional
open Semantics
/-- Extend the published trace with exception recovery. A failed computation
is recorded before its handler runs from the original state and memo. -/
inductive Trace (C : Contract) (k : DecodeKnot C) :
    {β : Type} → (DecodeKnot C → ElabM β) →
    ElabScope → (ECtx × Nat) → CallMemo → List DecodeSite → Prop
  | base {β F sc st memo sites} (h : @DecodeTrace C k β F sc st memo sites) :
      Trace C k F sc st memo sites
  | bindError {β γ} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → β → ElabM γ} {sc st memo es err}
      (prior : Trace C k F sc st memo es)
      (failed : F k sc st memo = .error err) :
      Trace C k (fun K => F K >>= G K) sc st memo es
  | bindOk {β γ} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → β → ElabM γ} {sc st memo es v next nextMemo fs}
      (prior : Trace C k F sc st memo es)
      (returned : F k sc st memo = .ok ((v, next), nextMemo))
      (suffix : Trace C k (fun K => G K v) sc next nextMemo fs) :
      Trace C k (fun K => F K >>= G K) sc st memo (es ++ fs)
  | reader {β} {F : DecodeKnot C → ElabM β} {sc st memo es}
      (f : ElabScope → ElabScope) (inner : Trace C k F (f sc) st memo es) :
      Trace C k (fun K => withReader f (F K)) sc st memo es
  | catchOk {β} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → String → ElabM β} {sc st memo es v next nextMemo}
      (prior : Trace C k F sc st memo es)
      (returned : F k sc st memo = .ok ((v, next), nextMemo)) :
      Trace C k (fun K => tryCatch (F K) (G K)) sc st memo es
  | catchError {β} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → String → ElabM β} {sc st memo es err fs}
      (prior : Trace C k F sc st memo es)
      (failed : F k sc st memo = .error err)
      (handler : Trace C k (fun K => G K err) sc st memo fs) :
      Trace C k (fun K => tryCatch (F K) (G K)) sc st memo (es ++ fs)
/-- Bind construction covers both failure and successful continuation. -/
def bind_receipt {C : Contract} {k : DecodeKnot C}
    {β γ : Type} {F : DecodeKnot C → ElabM β}
    {G : DecodeKnot C → β → ElabM γ} {sc st memo}
    (prior : { es // Trace C k F sc st memo es })
    (suffix : ∀ v next nextMemo, F k sc st memo = .ok ((v, next), nextMemo) →
      { fs // Trace C k (fun K => G K v) sc next nextMemo fs }) :
    { sites // Trace C k (fun K => F K >>= G K) sc st memo sites } := by
  obtain ⟨es, hp⟩ := prior
  cases h : F k sc st memo with
  | error err => exact ⟨es, .bindError hp h⟩
  | ok result =>
    rcases result with ⟨⟨v, next⟩, nextMemo⟩
    obtain ⟨fs, hq⟩ := suffix v next nextMemo h
    exact ⟨es ++ fs, .bindOk hp h hq⟩
/-- Recovery is traced only when the production attempt actually fails. -/
def catch_receipt {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β}
    {G : DecodeKnot C → String → ElabM β} {sc st memo}
    (prior : { es // Trace C k F sc st memo es })
    (handler : ∀ err, F k sc st memo = .error err →
      { fs // Trace C k (fun K => G K err) sc st memo fs }) :
    { sites // Trace C k (fun K => tryCatch (F K) (G K)) sc st memo sites } := by
  obtain ⟨es, hp⟩ := prior
  cases h : F k sc st memo with
  | error err =>
    obtain ⟨fs, hq⟩ := handler err h
    exact ⟨es ++ fs, .catchError hp h hq⟩
  | ok result =>
    rcases result with ⟨⟨v, next⟩, nextMemo⟩
    exact ⟨es, .catchOk hp h⟩
/-- Cut agreement for the extended trace retains exact errors and both states. -/
theorem Trace.cut_run {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : Trace C k F sc st memo sites)
    {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (site_lt : ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) a) :
    F k sc st memo = F (ElabV2.cut μ a k) sc st memo := by
  revert site_lt
  induction trace with
  | base h => exact h.cut_run μ a
  | @bindError β γ F G sc st memo es err prior failed ih =>
    intro site_lt
    change (do let ((v, next), nextMemo) ← F k sc st memo; G k v sc next nextMemo) =
      (do let ((v, next), nextMemo) ← F (ElabV2.cut μ a k) sc st memo
          G (ElabV2.cut μ a k) v sc next nextMemo)
    rw [← ih site_lt, failed]
    rfl
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihp ihs =>
    intro site_lt
    change (do let ((v, next), nextMemo) ← F k sc st memo; G k v sc next nextMemo) =
      (do let ((v, next), nextMemo) ← F (ElabV2.cut μ a k) sc st memo
          G (ElabV2.cut μ a k) v sc next nextMemo)
    rw [← ihp (fun s hs => site_lt s (List.mem_append_left _ hs)), returned]
    exact ihs (fun s hs => site_lt s (List.mem_append_right _ hs))
  | reader f inner ih => exact ih
  | catchOk prior returned ih =>
    intro site_lt
    change (Except.tryCatch _ _) = (Except.tryCatch _ _)
    rw [← ih site_lt, returned]
    rfl
  | catchError prior failed handler ihp ihh =>
    intro site_lt
    change (Except.tryCatch _ _) = (Except.tryCatch _ _)
    rw [← ihp (fun s hs => site_lt s (List.mem_append_left _ hs)), failed]
    exact ihh (fun s hs => site_lt s (List.mem_append_right _ hs))

variable (C : Contract) [FreshNames]

private def stmts_receipt (k : DecodeKnot C) (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    { sites // Trace C k (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo sites } := by
  cases ss with
  | nil => exact ⟨[], .base (.constant (pure []) sc st memo)⟩
  | cons s ss =>
    apply bind_receipt ⟨_, .base (.call (.stmt s) sc st memo)⟩
    intro P next nextMemo _
    apply bind_receipt (stmts_receipt k ss sc next nextMemo)
    intro Q last lastMemo _
    exact ⟨[], .base (.constant (pure (P ++ Q)) sc last lastMemo)⟩

omit [FreshNames] in
private def reader_receipt {β : Type} (k : DecodeKnot C)
    (F : DecodeKnot C → ElabM β) (f : ElabScope → ElabScope)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : { sites // Trace C k F (f sc) st memo sites }) :
    { sites // Trace C k (fun K => withReader f (F K)) sc st memo sites } := by
  obtain ⟨sites, h⟩ := h
  exact ⟨sites, .reader f h⟩

omit [FreshNames] in
private def pure_receipt {β γ : Type} (k : DecodeKnot C)
    (v : β) (G : DecodeKnot C → β → ElabM γ) (sc st memo)
    (h : { sites // Trace C k (fun K => G K v) sc st memo sites }) :
    { sites // Trace C k (fun K => pure v >>= G K) sc st memo sites } := by
  exact ⟨h.val, by simpa only [pure_bind] using h.property⟩

/- H6168: walk production syntax to construct one transparent data receipt.
Trace is only its soundness proof; no existential choice supplies site data. -/
syntax (name := tryArmReceiptStep) "try_arm_receipt_step" : tactic
open Lean Meta Elab Tactic in
@[tactic tryArmReceiptStep] def evalTryArmReceiptStep : Tactic := fun _ => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.isAppOf ``Subtype do throwError "expected production receipt"
  let body := t.appArg!.bindingBody!
  unless body.isAppOf ``Trace do throwError "expected Trace"
  lambdaTelescope body.getAppArgs[3]! fun args op => do
    unless args.size == 1 do throwError "expected one knot parameter"
    let retarget (g : MVarId) (op : Expr) : MetaM MVarId := do
      let family ← mkLambdaFVars args op
      let normalized := mkAppN body.getAppFn (body.getAppArgs.set! 3 family)
      let predicate := mkLambda t.appArg!.bindingName! .default t.appArg!.bindingDomain! normalized
      g.change (mkAppN t.getAppFn (t.getAppArgs.set! 1 predicate))
    let mut op := op.consumeMData.headBeta
    while op.isLet do
      let value := op.letValue!
      if value.isLambda && value.containsFVar args[0]!.fvarId! && op.letBody!.hasLooseBVar 0 then
        -- Name each production continuation transparently, then prove its receipt
        -- before installing it locally. Invocations still use actual run states.
        let closed ← mkLambdaFVars args value
        let family ← mkAuxDefinition (← Term.mkAuxName `production_family) (← inferType closed) closed
        let (v, g) ← (← (← getMainGoal).define op.letName! (← inferType closed) family).intro1
        let g ← withTransparency .default <| retarget g (op.letBody!.instantiate1 (mkApp (mkFVar v) args[0]!))
        g.withContext do
          let sideType ← lambdaTelescope closed fun all _ => do
            let knot := all[0]!
            let params := all.extract 1 all.size
            withLocalDeclD `scope (← inferType body.getAppArgs[4]!) fun sc => do
            withLocalDeclD `state (← inferType body.getAppArgs[5]!) fun st => do
            withLocalDeclD `memo (← inferType body.getAppArgs[6]!) fun memo => do
              let family ← mkLambdaFVars #[knot] (mkAppN (mkApp (mkFVar v) knot) params)
              let prop ← withLocalDeclD `sites (mkApp (mkConst ``List [0]) (mkConst ``DecodeSite)) fun sites => do
                let tr ← mkAppM ``Trace #[body.getAppArgs[0]!, body.getAppArgs[1]!, family, sc, st, memo, sites]
                mkAppM ``Subtype #[← mkLambdaFVars #[sites] tr]
              mkForallFVars (params ++ #[sc, st, memo]) prop
          let side ← mkFreshExprSyntheticOpaqueMVar sideType
          let (_, proof) ← side.mvarId!.intros
          let saved ← getGoals
          setGoals [proof]
          evalTactic (← `(tactic| with_reducible repeat' first | try_arm_receipt_step | intro v))
          unless (← getGoals).isEmpty do throwTacticEx `try_arm_receipt_step (← getMainGoal) "unfinished production continuation"
          setGoals saved
          let receipt ← mkAuxDefinition (← Term.mkAuxName `production_receipt)
            sideType (← instantiateMVars side)
          let (_, main) ← (← g.assert `production_trace sideType receipt).intro1
          replaceMainGoal [main]
        return
      op := (op.letBody!.instantiate1 value).consumeMData.headBeta
    if !op.containsFVar args[0]!.fvarId! then
      evalTactic (← `(tactic| exact ⟨[], .base (.constant _ _ _ _)⟩))
    else if op.getAppFn == args[0]! || op.isAppOf ``PanicProducerRec.elabCallRet then
      evalTactic (← `(tactic| exact ⟨_, .base (.call _ _ _ _)⟩))
    else if op.getAppFn.isFVar then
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
    else if op.isAppOf ``ElabRec.elabStmtsP || op.isAppOf ``elabStmtsPWith then
      let h := mkIdent `h_stmts
      evalTactic (← `(tactic| first | exact $h _ _ _ _ | exact stmts_receipt _ _ _ _ _ _))
    else if op.isAppOf ``ElabRec.elabScope then
      let helper := mkIdent `Solidity.ElabAgree.StmtTryConditional.scope_receipt
      let h := mkIdent `h_scope
      evalTactic (← `(tactic| first | exact $h _ _ _ _ _ | exact $helper _ _ _ _ _ _ _))
    else if op.isAppOf ``ElabRec.trySelfBody then
      let helper := mkIdent `Solidity.ElabAgree.StmtTryConditional.self_receipt
      let h := mkIdent `h_self
      evalTactic (← `(tactic| first | exact $h _ _ _ _ _ _ _ | exact $helper _ _ _ _ _ _ _ _))
    else if op.getAppFn.constName?.any (fun n => n.getString!.startsWith "production_family") then
      let some value ← unfoldDefinition? op (ignoreTransparency := true) | throwError "missing production family"
      replaceMainGoal [← withTransparency .default <| retarget (← getMainGoal) value]
    else if op.isAppOf ``tryCatch then
      evalTactic (← `(tactic| apply catch_receipt))
    else if op.isAppOf ``MonadWithReader.withReader then
      evalTactic (← `(tactic| apply reader_receipt))
    else if op.isAppOf ``Bind.bind then
      let prior := op.getAppArgs[4]!
      if prior.isAppOf ``Pure.pure then
        evalTactic (← `(tactic| apply pure_receipt))
      else if prior.getAppFn.constName?.any (fun n => n.toString.endsWith ".throw") then
        evalTactic (← `(tactic| exact ⟨[], .bindError (.base (.constant _ _ _ _)) rfl⟩))
      else
        let F ← mkLambdaFVars args prior
        let G ← mkLambdaFVars args op.getAppArgs[5]!
        let app ← mkAppOptM ``bind_receipt #[some body.getAppArgs[0]!, some body.getAppArgs[1]!,
          none, none, some F, some G, some body.getAppArgs[4]!,
          some body.getAppArgs[5]!, some body.getAppArgs[6]!]
        replaceMainGoal (← (← getMainGoal).apply app)
    else
      let family ← mkLambdaFVars args op
      let normalized := mkAppN body.getAppFn (body.getAppArgs.set! 3 family)
      let predicate := mkLambda t.appArg!.bindingName! .default t.appArg!.bindingDomain! normalized
      let target := mkAppN t.getAppFn (t.getAppArgs.set! 1 predicate)
      replaceMainGoal [← (← getMainGoal).change target]
      evalTactic (← `(tactic| split))

/-- Scoped catches trace the changed reader and the production local restoration. -/
def scope_receipt (k : DecodeKnot C) (Γ : NCtx) (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    { sites // Trace C k (fun K => (callBodyRec C K).elabScope Γ ss) sc st memo sites } := by
  change { sites // Trace C k
    (fun K => elabScopeWith C (elabBranchWith C (fun s => K (.stmt s))) Γ ss) sc st memo sites }
  unfold elabScopeWith elabBranchWith
  with_reducible repeat' first | try_arm_receipt_step | intro v

/-- Resolved self-call selection records even a failing call-return attempt,
then follows the production recovery and shape checks. -/
def self_receipt (k : DecodeKnot C) (g : String) (Γ : NCtx)
    (args : List (ExtArg C Γ.ctx)) (ρ : Ctx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    { sites // Trace C k
      (fun K => (callBodyRec C K).trySelfBody g (Γ := Γ) args ρ) sc st memo sites } := by
  dsimp only [callBodyRec, elabRecWithProducers, elabRecWithCallbacks]
  unfold trySelfBodyWith
  try_arm_receipt_step
  with_reducible repeat' first | try_arm_receipt_step | intro v

private def arm_generic_receipt (R : DecodeKnot C → ElabRec C) (k : DecodeKnot C)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_self : ∀ g (Γ : NCtx) as ρ sc st memo,
      { sites // Trace C k (fun K => (R K).trySelfBody g (Γ := Γ) as ρ) sc st memo sites })
    (h_scope : ∀ Γ ss sc st memo,
      { sites // Trace C k (fun K => (R K).elabScope Γ ss) sc st memo sites })
    (h_stmts : ∀ ss sc st memo,
      { sites // Trace C k (fun K => (R K).elabStmtsP ss) sc st memo sites }) :
    { sites // Trace C k (fun K => elabStmt1With C (R K)
      (.tryCall e g args rets ok err code pnc other)) sc st memo sites } := by
  unfold elabStmt1With
  dsimp -zeta only
  with_reducible repeat' first | try_arm_receipt_step | intro v

/-- The actual arm constructs a finite trace for every outcome. The success
block includes precisely the generated decode checks; catches keep their
binder alternatives, local restoration, fresh counter and memo transitions. -/
def arm_receipt (k : DecodeKnot C)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    { sites // Trace C k (fun K => elabStmt1With C (callBodyRec C K)
      (.tryCall e g args rets ok err code pnc other)) sc st memo sites } := by
  exact arm_generic_receipt C (callBodyRec C) k e g args rets ok err code pnc other sc st memo
    (self_receipt C k) (scope_receipt C k) (stmts_receipt C k)

/-- Membership in the one transparent production receipt, never in an
arbitrary existential trace. This predicate is specific to the try arm. -/
def Reached (k : DecodeKnot C) (s : RawStmt) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite) : Prop :=
  match s with
  | .tryCall e g args rets ok err code pnc other =>
    site ∈ (arm_receipt C k e g args rets ok err code pnc other sc st memo).val
  | _ => False

/-- Reusable conditional agreement for the try arm of the complete callback
record used by `knotF`. The parent supplies concrete rank decreases and composes
this result with preprocessing and the other statement arms. This theorem
asserts neither whole-entry stability nor the public kernel totality goal. -/
theorem tryCall_cut_run
    {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (level : α) (k : DecodeKnot C)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : ∀ site, Reached C k (.tryCall e g args rets ok err code pnc other)
      sc st memo site → WellFoundedRelation.rel (μ site.entry site.scope) level) :
    elabStmt1With C (callBodyRec C k) (.tryCall e g args rets ok err code pnc other) sc st memo =
      elabStmt1With C (callBodyRec C (ElabV2.cut μ level k))
        (.tryCall e g args rets ok err code pnc other) sc st memo := by
  exact (arm_receipt C k e g args rets ok err code pnc other sc st memo).property.cut_run
    μ level decreases

end Solidity.ElabAgree.StmtTryConditional
