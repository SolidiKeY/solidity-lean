import Solidity.Correctness.Elab.KnotStable.StmtConditional

/-! A necessary condition on witnesses for the frozen statement trace interface.
This exposes the caught-callback obstruction without changing the relation. -/
namespace Solidity.ElabAgree.StmtTraceExistence
open Semantics ElabV2

/-- A successful trace under an everywhere-refusing knot cannot have observed
a callback: its result must agree with every replacement knot, at the exact
initial reader, state and memo. Caught failures require an additional trace rule. -/
theorem trace_error_success_agree {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : DecodeTrace C k F sc st memo sites)
    (bad : ∀ i scope state store, k i scope state store = .error "bottom")
    (other : DecodeKnot C) :
    ∀ out, F k sc st memo = .ok out → F k sc st memo = F other sc st memo := by
  induction trace with
  | constant => intro _ _; rfl
  | call i sc st memo =>
      intro out h
      have contra := (bad i sc st memo).symm.trans h
      cases contra
  | @bindError β γ F G sc st memo es err prior failed ih =>
      intro out h
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) = .ok out at h
      simp only [failed, bind, Except.bind] at h
      cases h
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
      intro out h
      have hp := ihPrefix _ returned
      have hq : G k v sc next nextMemo = .ok out := by
        change (do let ((v, next), nextMemo) ← F k sc st memo
                   G k v sc next nextMemo) = .ok out at h
        simpa only [returned, bind, Except.bind] using h
      have hg := ihSuffix out hq
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) =
        (do let ((v, next), nextMemo) ← F other sc st memo
            G other v sc next nextMemo)
      simpa only [← hp, returned, bind, Except.bind] using hg
  | reader f inner ih => exact ih

/-- Additive trace interface: retain every v1 witness and additionally record
caught refusals. An error handler starts in the original reader, state and memo. -/
inductive DecodeTraceV2 (C : Contract) (k : DecodeKnot C) :
    {β : Type} → (DecodeKnot C → ElabM β) →
    ElabScope → (ECtx × Nat) → CallMemo → List DecodeSite → Prop
  | ofV1 {β F sc st memo sites} (trace : @DecodeTrace C k β F sc st memo sites) :
      DecodeTraceV2 C k F sc st memo sites
  | bindError {β γ} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → β → ElabM γ} {sc st memo es err}
      (prior : DecodeTraceV2 C k F sc st memo es)
      (failed : F k sc st memo = .error err) :
      DecodeTraceV2 C k (fun K => F K >>= G K) sc st memo es
  | bindOk {β γ} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → β → ElabM γ} {sc st memo es v next nextMemo fs}
      (prior : DecodeTraceV2 C k F sc st memo es)
      (returned : F k sc st memo = .ok ((v, next), nextMemo))
      (suffix : DecodeTraceV2 C k (fun K => G K v) sc next nextMemo fs) :
      DecodeTraceV2 C k (fun K => F K >>= G K) sc st memo (es ++ fs)
  | reader {β} {F : DecodeKnot C → ElabM β} {sc st memo es}
      (f : ElabScope → ElabScope)
      (inner : DecodeTraceV2 C k F (f sc) st memo es) :
      DecodeTraceV2 C k (fun K => withReader f (F K)) sc st memo es
  | catchOk {β} {F : DecodeKnot C → ElabM β}
      {H : DecodeKnot C → String → ElabM β} {sc st memo es out}
      (prior : DecodeTraceV2 C k F sc st memo es)
      (returned : F k sc st memo = .ok out) :
      DecodeTraceV2 C k (fun K => tryCatch (F K) (H K)) sc st memo es
  | catchError {β} {F : DecodeKnot C → ElabM β}
      {H : DecodeKnot C → String → ElabM β} {sc st memo es err fs}
      (prior : DecodeTraceV2 C k F sc st memo es)
      (failed : F k sc st memo = .error err)
      (handler : DecodeTraceV2 C k (fun K => H K err) sc st memo fs) :
      DecodeTraceV2 C k (fun K => tryCatch (F K) (H K)) sc st memo (es ++ fs)

namespace DecodeTraceV2
/-- The extension preserves the existing reached-site cut contract, including
full successful outputs and refused prefixes. No condition is imposed on an
unreached handler; a reached handler contributes its sites after the failed arm. -/
theorem cut_run {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (trace : DecodeTraceV2 C k F sc st memo sites)
    (μ : Call → ElabScope → α) (a : α)
    (site_lt : ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) a) :
    F k sc st memo = F (cut μ a k) sc st memo := by
  revert site_lt
  induction trace with
  | ofV1 trace => exact trace.cut_run μ a
  | @bindError β γ F G sc st memo es err prior failed ih =>
      intro site_lt
      have hp := ih site_lt
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) =
        (do let ((v, next), nextMemo) ← F (cut μ a k) sc st memo
            G (cut μ a k) v sc next nextMemo)
      simp only [← hp, failed, bind, Except.bind]
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
      intro site_lt
      have hp := ihPrefix (fun site hs => site_lt site (List.mem_append.mpr (Or.inl hs)))
      have hq := ihSuffix (fun site hs => site_lt site (List.mem_append.mpr (Or.inr hs)))
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) =
        (do let ((v, next), nextMemo) ← F (cut μ a k) sc st memo
            G (cut μ a k) v sc next nextMemo)
      simpa only [← hp, returned, bind, Except.bind] using hq
  | reader f inner ih => exact ih
  | @catchOk β F H sc st memo es out prior returned ih =>
      intro site_lt
      have hp := ih site_lt
      change Except.tryCatch (F k sc st memo) (fun err => H k err sc st memo) =
        Except.tryCatch (F (cut μ a k) sc st memo) (fun err => H (cut μ a k) err sc st memo)
      simp only [← hp, returned, Except.tryCatch]
  | @catchError β F H sc st memo es err fs prior failed handler ihPrior ihHandler =>
      intro site_lt
      have hp := ihPrior (fun site hs => site_lt site (List.mem_append.mpr (Or.inl hs)))
      have hh := ihHandler (fun site hs => site_lt site (List.mem_append.mpr (Or.inr hs)))
      change Except.tryCatch (F k sc st memo) (fun err => H k err sc st memo) =
        Except.tryCatch (F (cut μ a k) sc st memo) (fun err => H (cut μ a k) err sc st memo)
      simpa only [← hp, failed, Except.tryCatch] using hh

/-- Bind construction asks for a continuation only at an actual successful
return, preserving its value, local state and memo without approximation. -/
theorem bind_exists {C : Contract} {k : DecodeKnot C}
    {β γ : Type} {F : DecodeKnot C → ElabM β}
    {G : DecodeKnot C → β → ElabM γ} {sc st memo}
    (prior : ∃ es, DecodeTraceV2 C k F sc st memo es)
    (suffix : ∀ v next nextMemo, F k sc st memo = .ok ((v, next), nextMemo) →
      ∃ fs, DecodeTraceV2 C k (fun K => G K v) sc next nextMemo fs) :
    ∃ sites, DecodeTraceV2 C k (fun K => F K >>= G K) sc st memo sites := by
  obtain ⟨es, hp⟩ := prior
  cases h : F k sc st memo with
  | error err => exact ⟨es, .bindError hp h⟩
  | ok result =>
      rcases result with ⟨⟨v, next⟩, nextMemo⟩
      obtain ⟨fs, hq⟩ := suffix v next nextMemo h
      exact ⟨es ++ fs, .bindOk hp h hq⟩

/-- Catch construction records the failed arm before its handler, which runs
at the original state and memo, not at a state discarded by the exception. -/
theorem catch_exists {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β}
    {H : DecodeKnot C → String → ElabM β} {sc st memo}
    (prior : ∃ es, DecodeTraceV2 C k F sc st memo es)
    (handler : ∀ err, F k sc st memo = .error err →
      ∃ fs, DecodeTraceV2 C k (fun K => H K err) sc st memo fs) :
    ∃ sites, DecodeTraceV2 C k (fun K => tryCatch (F K) (H K)) sc st memo sites := by
  obtain ⟨es, hp⟩ := prior
  cases h : F k sc st memo with
  | ok out => exact ⟨es, .catchOk hp h⟩
  | error err =>
      obtain ⟨fs, hh⟩ := handler err h
      exact ⟨es ++ fs, .catchError hp h hh⟩
end DecodeTraceV2

/-- Reachability for the additive interface includes callbacks in caught
refusals and in the handlers actually selected by those refusals. -/
def DecodeReachedV2 {C : Contract} {β : Type} (k : DecodeKnot C)
    (F : DecodeKnot C → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (site : DecodeSite) : Prop := ∃ sites, DecodeTraceV2 C k F sc st memo sites ∧ site ∈ sites

namespace TraceToolsV2
open Lean Meta Elab Tactic
/-- Close syntactically constant stages without normalizing an entire producer. -/
elab "trace2_constant" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    if producer.hasLooseBVars then throwError "producer depends on knot"
    evalTactic (← `(tactic| exact ⟨[], .ofV1 (.constant _ _ _ _)⟩))
end TraceToolsV2
open TraceToolsV2

/-- Reader changes are recorded at each actual callback input. -/
theorem reader_trace_v2 {C : Contract} {k : DecodeKnot C} {β : Type}
    {F : DecodeKnot C → ElabM β} {sc st memo} (f : ElabScope → ElabScope)
    (inner : ∃ sites, DecodeTraceV2 C k F (f sc) st memo sites) :
    ∃ sites, DecodeTraceV2 C k (fun K => withReader f (F K)) sc st memo sites := by
  obtain ⟨sites, traced⟩ := inner
  exact ⟨sites, .reader f traced⟩

namespace TraceToolsV2
open Lean Meta Elab Tactic
/-- Apply a rule only at its visible production form, avoiding speculative
normalization of exception handlers and dependent receiver programs. -/
elab "trace2_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    let head := producer.consumeMData.getAppFn
    let name := if head.isConst then head.constName!.toString else ""
    if head.isConstOf ``Bind.bind then
      evalTactic (← `(tactic| apply DecodeTraceV2.bind_exists))
    else if name.endsWith "tryCatch" || name.endsWith "tryCatchThe" then
      evalTactic (← `(tactic| apply DecodeTraceV2.catch_exists))
    else if name.endsWith "withReader" || name.endsWith "withTheReader" then
      evalTactic (← `(tactic| apply reader_trace_v2))
    else if head.isBVar || name.endsWith ".elabCallRet" then
      evalTactic (← `(tactic| exact ⟨_, .ofV1 (.call _ _ _ _)⟩))
    else throwError "not a bind, catch, reader or callback"
end TraceToolsV2

/-- The production try-self helper records its attempted callback even when
that callback refuses and the unchanged helper recovers with none. -/
theorem trySelfBody_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (f : String) (Γ : NCtx) (args : List (ExtArg C Γ.ctx)) (ρ : Ctx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).trySelfBody f (Γ := Γ) args ρ) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => trySelfBodyWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) f args ρ) sc st memo sites
  unfold trySelfBodyWith
  repeat' first
    | trace2_constant
    | trace2_step
    | (intro v)
    | (dsimp only)
    | split

/-- Receive-self callbacks use the rewritten callee reader, while caught
refusals restore the original state and memo before the none result. -/
theorem receiveSelfBody_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (Γ : NCtx) (v : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => receiveSelfBodyWith C
      (panicProducerWithCallbacks C (fun s => K (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          K (.callRet f args res w targets ctor resNew selfFrame))) (Γ := Γ) v) sc st memo sites := by
  unfold receiveSelfBodyWith
  repeat' first
    | trace2_constant
    | trace2_step
    | (intro v)
    | (dsimp only)
    | split

/-- Ordinary production calls retain the callback's exact return state and
memo, including the refusal path before result projection. -/
theorem call_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (width : Nat) (resNew : Bool) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabCall f args res width resNew) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabCallWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) f args res width resNew)
    sc st memo sites
  unfold elabCallWith
  repeat' first | trace2_constant | trace2_step | (intro v) | (dsimp only) | split

/-- Storage-call validation and binding happen after the actual callback;
all returned reference shapes, mismatches and callback refusals are covered. -/
theorem storageCall_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (f : String) (args : List RawExpr) (R : RefTy)
    (bind : (Γ : NCtx) → Var → Except String (SStmt C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabStorageCall f args R bind) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabStorageCallWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) f args R bind)
    sc st memo sites
  unfold elabStorageCallWith
  repeat' first | trace2_constant | trace2_step | (intro v) | (dsimp only) | split

/-- Constructor traces retain the top-level refusal and, when reached, the
production callback with its constructor and target flags. -/
theorem ctor_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabCtor args) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabCtorWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) args) sc st memo sites
  unfold elabCtorWith
  repeat' first | trace2_constant | trace2_step | (intro v) | (dsimp only) | split

/-- Statement lists reuse the existing ordered production trace. -/
theorem stmts_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo sites := by
  obtain ⟨sites, traced⟩ := decodeStmts_trace C k sc ss st memo
  exact ⟨sites, .ofV1 traced⟩

/-- Branch callbacks observe top=false; successful restoration retains the
returned counter and memo while restoring the original local context. -/
theorem branch_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => elabBranchWith C (fun s => K (.stmt s)) ss) sc st memo sites := by
  unfold elabBranchWith
  repeat' first
    | trace2_constant
    | apply stmts_trace_v2
    | trace2_step
    | (intro v)
    | (dsimp only)
    | split

/-- Scope chaining consumes the actual branch output without another callback. -/
theorem scope_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (Γ : NCtx) (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => elabScopeWith C (elabBranchWith C (fun s => K (.stmt s))) Γ ss)
      sc st memo sites := by
  unfold elabScopeWith
  apply DecodeTraceV2.bind_exists (branch_trace_v2 C k ss sc st memo)
  intros
  exact ⟨[], .ofV1 (.constant _ _ _ _)⟩

/-- The complete production value-call helper traces the caught self-receive
attempt and all subsequently selected success, error, panic and other branches. -/
theorem valueCall_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (Γ : NCtx) (ix : Idx Γ.ctx (.val .bool)) (okName e a : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabValueCall Γ ix okName e a) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabValueCallWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) Γ ix okName e a)
    sc st memo sites
  unfold elabValueCallWith
  repeat' first
    | trace2_constant
    | apply receiveSelfBody_trace_v2
    | apply stmts_trace_v2
    | apply scope_trace_v2
    | trace2_step
    | (intro v)
    | (dsimp only [panicProducerWithCallbacks])
    | split

/-- Receiver operations are the original knot-independent operand elaborator;
only the actually reached call-return callback contributes recursive sites. -/
theorem receiver_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (f : String) (args : List RawExpr)
    (op : (Γ : NCtx) → (E : Ty) → ElabM (ReceiverOp C Γ.ctx E))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabCallReceiver f args op) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabCallReceiverWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) f args op)
    sc st memo sites
  unfold elabCallReceiverWith
  repeat' first | trace2_constant | trace2_step | (intro v) | (dsimp only) | split

/-- Iteration records actual returns, stops at done or refusal, and threads
successful state and memo into the next iteration without losing caught sites. -/
theorem forIn_trace_v2 {C : Contract} {δ β : Type} (k : DecodeKnot C)
    (xs : List δ) (initial : β) (F : DecodeKnot C → δ → β → ElabM (ForInStep β))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (body : ∀ x ∈ xs, ∀ b st memo,
      ∃ sites, DecodeTraceV2 C k (fun K => F K x b) sc st memo sites) :
    ∃ sites, DecodeTraceV2 C k (fun K => forIn xs initial (F K)) sc st memo sites := by
  induction xs generalizing initial st memo with
  | nil => exact ⟨[], .ofV1 (.constant (pure initial) sc st memo)⟩
  | cons x xs ih =>
    simp only [List.forIn_cons]
    apply DecodeTraceV2.bind_exists (body x (by simp) initial st memo)
    intro step next nextMemo returned
    cases step with
    | done b => exact ⟨[], .ofV1 (.constant (pure b) sc next nextMemo)⟩
    | yield b => exact ih b next nextMemo (fun y hy => body y (List.mem_cons.mpr (Or.inr hy)))
/-- Loop expressions trace the actual hoister before restoring local state;
refused hoists and effectful-prefix rejection retain their reached sites. -/
theorem loopExpr_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (Γ : NCtx) (p : PrimTy) (e : RawExpr) (what : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => loopExprWith C (callBodyRec C K).hoist Γ p e what) sc st memo sites := by
  unfold loopExprWith
  apply DecodeTraceV2.bind_exists ⟨[], .ofV1 (.constant _ _ _ _)⟩
  intro saved next nextMemo returned
  obtain ⟨sites, traced⟩ := decodeActualHoist_trace C k e sc next nextMemo
  apply DecodeTraceV2.bind_exists ⟨sites, .ofV1 traced⟩
  intros
  exact ⟨[], .ofV1 (.constant _ _ _ _)⟩

/-- Quantified loop invariants retain each actual hoist in order, including
nested bound-local scopes and the state restoration after a successful body. -/
theorem loopQ_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (Γ : NCtx) (inv : RawInv) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => loopQWith C (loopExprWith C (callBodyRec C K).hoist) Γ inv)
      sc st memo sites := by
  induction inv generalizing Γ st memo with
  | expr e =>
    unfold loopQWith
    apply DecodeTraceV2.bind_exists (loopExpr_trace_v2 C k Γ .bool e "invariant" sc st memo)
    intros
    exact ⟨[], .ofV1 (.constant _ _ _ _)⟩
  | imp a b =>
    unfold loopQWith
    repeat' first
      | trace2_constant
      | apply loopExpr_trace_v2
      | trace2_step
      | (intro v)
      | (dsimp only)
  | all p x b ih =>
    unfold loopQWith
    repeat' first
      | trace2_constant
      | apply ih
      | trace2_step
      | (intro v)
      | (dsimp only)
private theorem traceIfV2 {C : Contract} {β : Type} (k : DecodeKnot C)
    (p : Prop) [Decidable p] (F G : DecodeKnot C → ElabM β) (sc st memo)
    (yes : p → ∃ sites, DecodeTraceV2 C k F sc st memo sites)
    (no : ¬p → ∃ sites, DecodeTraceV2 C k G sc st memo sites) :
    ∃ sites, DecodeTraceV2 C k (fun K => if p then F K else G K) sc st memo sites := by
  by_cases hp : p
  · simpa only [if_pos hp] using yes hp
  · simpa only [if_neg hp] using no hp

namespace TraceToolsV2
open Lean Meta Elab Tactic
/-- Inspect the visible helper before applying its trace theorem, so candidate
loops are not normalized by speculative unification with a statement list. -/
elab "trace2_stmts" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    let head := producer.consumeMData.getAppFn
    if head.isConstOf ``ite then evalTactic (← `(tactic| apply traceIfV2))
    else if head.isConstOf ``elabStmtsPWith then evalTactic (← `(tactic| apply stmts_trace_v2))
    else throwError "not a guard or statement-list stage"
end TraceToolsV2

/-- Memory dispatch traces the actual declaration/capture block before its
selected dispatch block; candidate discovery and validation are constant stages. -/
theorem memoryDispatch_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (h : RawExpr) (ty : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => fnMemoryDispatchWith C
      (panicProducerWithCallbacks C (fun s => K (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          K (.callRet f args res w targets ctor resNew selfFrame))) h ty args) sc st memo sites := by
  unfold fnMemoryDispatchWith
  repeat' first
    | trace2_constant
    | trace2_stmts
    | trace2_step
    | (intro v)
    | (dsimp only [panicProducerWithCallbacks])
    | split
namespace TraceToolsV2
open Lean Meta Elab Tactic
elab "trace2_memory" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    unless producer.consumeMData.getAppFn.isConstOf ``fnMemoryDispatchWith do
      throwError "not a memory dispatch"
    evalTactic (← `(tactic| apply memoryDispatch_trace_v2))
end TraceToolsV2

/-- Actual memory calls include both dynamic dispatch and direct call-return
paths, preserving validation refusals before any later reference binding. -/
theorem memCall_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (f : String) (args : List RawExpr) (R : RefTy)
    (bind : (Γ : NCtx) → Var → (Ty.ref R).mapFree = true → Except String (SStmt C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabMemCall f args R bind) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabMemCallWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) f args R bind)
    sc st memo sites
  unfold elabMemCallWith
  repeat' first
    | trace2_constant
    | trace2_stmts
    | trace2_memory
    | trace2_step
    | (intro v)
    | (dsimp only [panicProducerWithCallbacks])
    | split

/-- Tuple dispatch constructs its candidate program without callbacks, then
records the actual generated statement block in production order. -/
theorem tupleDispatch_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => fnTupleDispatchWith C
      (panicProducerWithCallbacks C (fun s => K (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          K (.callRet f args res w targets ctor resNew selfFrame))) ts h ty args) sc st memo sites := by
  unfold fnTupleDispatchWith
  repeat' first
    | trace2_constant
    | trace2_stmts
    | trace2_step
    | (intro v)
    | (dsimp only [panicProducerWithCallbacks])
    | split
/-- Argument-list hoisting reuses the actual hoister at each reached element. -/
theorem hoistArgs_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => hoistArgsWith C (callBodyRec C K).hoist args) sc st memo sites := by
  obtain ⟨sites, traced⟩ := decodeHoistArgs_trace C k (fun K => (callBodyRec C K).hoist)
    args sc st memo (fun e _ state store => decodeActualHoist_trace C k e sc state store)
  exact ⟨sites, .ofV1 traced⟩

private theorem actualHoistV2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => (callBodyRec C K).hoist e) sc st memo sites := by
  obtain ⟨sites, traced⟩ := decodeActualHoist_trace C k e sc st memo
  exact ⟨sites, .ofV1 traced⟩

namespace TraceToolsV2
open Lean Meta Elab Tactic
/-- Dispatch hoist and traversal facts only at their visible production heads. -/
elab "trace2_arguments" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    let head := producer.consumeMData.getAppFn
    if head.isConstOf ``hoistArgsWith then evalTactic (← `(tactic| apply hoistArgs_trace_v2))
    else if head.isConstOf ``ForIn.forIn then evalTactic (← `(tactic| apply forIn_trace_v2))
    else if head.isProj || head.isConstOf ``ElabRec.hoist then
      evalTactic (← `(tactic| apply actualHoistV2))
    else throwError "not an argument stage"
end TraceToolsV2

/-- Actual call-argument preparation traces each hoist before its captures,
then each deferred memory-copy block in order, preserving all early refusals. -/
theorem hoistCallArgs_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => hoistCallArgsWith C
    (callBodyRec C K).hoist (fun s => K (.stmt s)) f args) sc st memo sites
  unfold hoistCallArgsWith
  repeat' first
    | trace2_constant
    | trace2_stmts
    | trace2_arguments
    | trace2_step
    | (intro v)
    | (dsimp only)
    | split
namespace TraceToolsV2
open Lean Meta Elab Tactic
elab "trace2_tuple" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    let head := producer.consumeMData.getAppFn
    if head.isConstOf ``fnTupleDispatchWith then evalTactic (← `(tactic| apply tupleDispatch_trace_v2))
    else if head.isProj || head.isConstOf ``ElabRec.hoistCallArgs then
      evalTactic (← `(tactic| apply hoistCallArgs_trace_v2))
    else throwError "not a tuple callback stage"
end TraceToolsV2

/-- Actual tuple elaboration traces argument preparation, call return and
assignment blocks in production order, including dynamic and ternary paths. -/
theorem tuple_trace_v2 (C : Contract) [FreshNames] (k : DecodeKnot C)
    (ts : List (Option RawExpr)) (rhs : RawExpr) (direct : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo sites := by
  change ∃ sites, DecodeTraceV2 C k (fun K => elabTupleWith C (callBodyRec C K)
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) ts rhs direct) sc st memo sites
  unfold elabTupleWith
  repeat' first
    | trace2_constant
    | trace2_stmts
    | trace2_tuple
    | trace2_step
    | (intro v)
    | (dsimp only [panicProducerWithCallbacks])
    | split
/-- List traversal retains the actual output and state of each reached element. -/
theorem mapM_trace_v2 {C : Contract} {δ β : Type} (k : DecodeKnot C)
    (xs : List δ) (F : DecodeKnot C → δ → ElabM β) (sc st memo)
    (body : ∀ x ∈ xs, ∀ st memo,
      ∃ sites, DecodeTraceV2 C k (fun K => F K x) sc st memo sites) :
    ∃ sites, DecodeTraceV2 C k (fun K => xs.mapM (F K)) sc st memo sites := by
  induction xs generalizing st memo with
  | nil => exact ⟨[], .ofV1 (.constant (pure []) sc st memo)⟩
  | cons x xs ih =>
    simp only [List.mapM_cons]
    apply DecodeTraceV2.bind_exists (body x (by simp) st memo)
    intro value next store returned
    apply DecodeTraceV2.bind_exists (ih next store (fun y hy => body y (by simp [hy])))
    intros
    exact ⟨[], .ofV1 (.constant _ _ _ _)⟩

/-- Optional traversal observes no callback for none and one actual computation
for some, including its refusal and its full returned state and memo. -/
theorem optionMapM_trace_v2 {C : Contract} {δ β : Type} (k : DecodeKnot C)
    (x : Option δ) (F : DecodeKnot C → δ → ElabM β) (sc st memo)
    (body : ∀ v, x = some v → ∃ sites, DecodeTraceV2 C k (fun K => F K v) sc st memo sites) :
    ∃ sites, DecodeTraceV2 C k (fun K => x.mapM (F K)) sc st memo sites := by
  cases x with
  | none => exact ⟨[], .ofV1 (.constant (pure none) sc st memo)⟩
  | some v =>
    change ∃ sites, DecodeTraceV2 C k
      (fun K => F K v >>= fun a => pure (some a)) sc st memo sites
    apply DecodeTraceV2.bind_exists (body v rfl)
    intros
    exact ⟨[], .ofV1 (.constant _ _ _ _)⟩
end Solidity.ElabAgree.StmtTraceExistence
