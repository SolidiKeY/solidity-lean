import Solidity.Correctness.Lowering.Total.Pipeline.Allocation
import Solidity.Syntax.Elab.CallFrameProducerV2
import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Occurrence
import Solidity.Syntax.Elab.CallFrameIntegrationV2

/-! State and provenance laws for `Solidity.Goals.loweringBySimulation`.
The generic computation laws are independent of caller integration and kernel
totality. Supplied snapshots alone are not execution certificates. The later
caller laws compose the published traced integration to derive frame-input links,
the actual lowering equation and declaration/index selection from computations.
The returned-call laws retain the actual checked thunk and panic instrumentation.
Public partial-elaborator identification remains a separate obligation. Logical body caching is
inert; the finite compiled controls do not establish universal cache correctness
or final P3 assembly and acceptance. -/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Provenance

open Solidity.ElabCallTrace
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation

/-- Compose the existing memo protocol with any body computation. This equation
retains errors (which expose neither state layer), and both successful states. -/
theorem memo_run {α : Type} (shared : Bool) (f : String) (selfFrame : Bool)
    (body : ElabM α) (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo)
    (entry : Option Nat × Nat) (inside : ECtx × Nat) (entered : CallMemo)
    (h : CallMemo.enter shared f selfFrame sc locals memo =
      .ok ((entry, inside), entered)) :
    (do
      let token ← CallMemo.enter shared f selfFrame
      let result ← body
      CallMemo.leave token
      pure result : ElabM α) sc locals memo =
    (body sc inside entered).map (fun result =>
      ((result.1.1, (result.1.2.1,
        if entry.1.isSome then max result.1.2.2 entry.2 else result.1.2.2)), result.2)) := by
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Pure.pure, ReaderT.pure, StateT.pure]
  rw [h]
  dsimp only [Except.bind]
  cases hb : body sc inside entered with
  | error e => rfl
  | ok result =>
    rcases result with ⟨⟨value, Γ, k⟩, m⟩
    dsimp only [Except.bind]
    have hl := leave_run entry sc Γ k m
    change CallMemo.leave entry sc (Γ, k) m = _ at hl
    rw [hl]
    rfl

/-- First entry records the exact key; repeated entry reuses the first stored
index. Both preserve caller locals; repeated entry preserves both memo lists. -/
theorem enter_first_then_repeat (f : String) (selfFrame : Bool)
    (sc : ElabScope) (Γ : ECtx) (first caller : Nat) (memo : CallMemo)
    (h : Semantics.lookupBy (calleeKey f selfFrame sc) memo.starts = none) :
    CallMemo.enter true f selfFrame sc (Γ, first) memo =
      .ok (((none, first), (Γ, first)),
        { memo with starts := (calleeKey f selfFrame sc, first) :: memo.starts }) ∧
    CallMemo.enter true f selfFrame sc (Γ, caller)
        { memo with starts := (calleeKey f selfFrame sc, first) :: memo.starts } =
      .ok (((some first, caller), (Γ, first)),
        { memo with starts := (calleeKey f selfFrame sc, first) :: memo.starts }) := by
  constructor
  · simpa only [Bool.not_true, Bool.false_eq_true, if_false, h] using
      enter_run true f selfFrame sc Γ first memo
  · simpa only [Bool.not_true, Bool.false_eq_true, if_false, Semantics.lookupBy,
      ↓reduceIte] using enter_run true f selfFrame sc Γ caller
        { memo with starts := (calleeKey f selfFrame sc, first) :: memo.starts }

/-- The logical cache equations preserve all state. They say nothing about the
unsafe compiled implementations selected by implemented_by. -/
theorem logical_cache (C : Contract) (key : String) (start finish : Nat) (P : SProg C)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    CallMemo.body? C key start sc locals memo = .ok ((none, locals), memo) ∧
    CallMemo.setBody C key start P finish sc locals memo = .ok (((), locals), memo) :=
  ⟨rfl, rfl⟩

/-- An eager fresh-frame failure is exactly a frame-run failure; caller state is
not returned on error. No lazy later-frame success is inferred. -/
theorem fresh_failure [FreshNames] {C : Contract} {F : Ctx}
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    checkFirstRecursiveFrame stmt input sc locals memo = .error err ↔
      runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .error err := by
  unfold checkFirstRecursiveFrame
  cases h : runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) <;>
    simp only [ElabM.lift, StateT.lift, Bind.bind, StateT.bind, ReaderT.bind,
      Except.bind, Pure.pure, ReaderT.pure, StateT.pure, Except.pure]
  all_goals simp only [modify, modifyGet, MonadStateOf.modifyGet, monadLift,
    MonadLift.monadLift, StateT.modifyGet, Pure.pure, StateT.pure,
    Except.pure, Except.error.injEq, reduceCtorEq]

/-- A fresh event certifies the actual frame callback (with empty local memo)
and placement, and preserves caller locals and memo. Its lowering and lookup
fields are merely recorded by the helper and are deliberately absent here. -/
theorem fresh_event [FreshNames] {C : Contract} {F : Ctx}
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (lowerScope sc : ElabScope) (before after : MutableState)
    (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C)
    (h : checkFirstFrameEvent stmt input d i j ρ lowerScope before after sc locals memo =
      .ok (((thunk, event), final), finalMemo)) :
    stmt event.frameInput.raw event.frameInput.scope
        (event.frameInput.locals, event.frameInput.afterLowerCounter) {} =
      .ok ((event.frameOutput.elaborated, event.frameOutput.afterLocals),
        event.frameOutput.afterMemo) ∧
    SProg.chain event.frameInput.placementNames event.frameContext
      event.frameOutput.elaborated = .ok event.frameOutput.placed ∧
    final = (locals.1, event.frameOutput.afterLocals.2) ∧ finalMemo = memo ∧
    thunk = recursiveFrameThunk stmt input := by
  obtain ⟨output, hr, hl, hm, ht, he⟩ := checkFirstFrameEvent_success
    stmt input d i j ρ lowerScope before after sc locals memo thunk event final finalMemo h
  subst event
  obtain ⟨hs, hp⟩ := (runRecursiveFrame_eq_ok_iff stmt _ output).mp hr
  exact ⟨hs, hp, hl, hm, ht⟩

/-- Certify the recorded lowering snapshots only from an observed computation.
The explicit event-field equalities connect this observation to that event. -/
theorem lowering_event {C : Contract} (action : ElabM (List RawStmt))
    (event : FirstFrameEvent C) (sc : ElabScope) (locals final : ECtx × Nat)
    (memo finalMemo : CallMemo)
    (h : observeCallLowering action sc locals memo =
      .ok (((event.loweredRaw, event.loweringScope, event.beforeLower, event.afterLower),
        final), finalMemo)) :
    event.loweringScope = sc ∧ event.beforeLower = (locals, memo) ∧
    event.afterLower = (final, finalMemo) ∧
    action event.loweringScope event.beforeLower.1 event.beforeLower.2 =
      .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨hs, hb, ha, hr⟩ := observeCallLowering_success action sc event.loweringScope
    locals final memo finalMemo event.loweredRaw event.beforeLower event.afterLower h
  exact ⟨hs, hb, ha, by simpa only [hs, hb, ha] using hr⟩

/-- Reusing a frame checks its context and returns precisely the existing get
operation. It neither checks a fresh frame nor changes locals, counter or memo. -/
theorem reuse_run (C : Contract) (F : Ctx) (f : String) (rf : RecFrame)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (if rf.below.frame == F then pure (rf.below.get C F)
      else throw s!"internal: {f}'s recursive frame has another context" :
        ElabM (Unit → Prog C F F)) sc locals memo =
    if rf.below.frame == F then .ok ((rf.below.get C F, locals), memo)
      else .error s!"internal: {f}'s recursive frame has another context" := by
  split <;> rfl

/-- Reused parameter/return names are exact indexed frame names, including the
out-of-range error. There is no fresh counter allocation on this path. -/
theorem reuse_name_run (f : String) (rf : RecFrame) (names : RecFrame → List Var)
    (j : Nat) (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (match (names rf)[j]? with
      | some x => pure x
      | none => throw s!"internal: {f}'s recursive frame has no name {j}" :
        ElabM Var) sc locals memo =
    match (names rf)[j]? with
    | some x => .ok ((x, locals), memo)
    | none => .error s!"internal: {f}'s recursive frame has no name {j}" := by
  cases (names rf)[j]? <;> rfl

/-- Frame reuse selects the innermost matching alias, not an arbitrary supplied
frame. The prefix contains no earlier match, even with duplicate aliases. -/
theorem reuse_selection (sc : ElabScope) (f : String) (rf : RecFrame)
    (h : sc.recs.find? (·.name == f) = some rf) :
    rf.name = f ∧ ∃ before after, sc.recs = before ++ rf :: after ∧
      ∀ frame ∈ before, frame.name ≠ f := by
  obtain ⟨hn, before, after, he, hp⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨by simpa only [beq_iff_eq] using hn, before, after, he,
    fun frame hm => by simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using hp frame hm⟩


/-- Frame failure comes from the actual callback or its actual placement;
a supplied output snapshot cannot replace either equation. -/
theorem frame_failure [FreshNames] {C : Contract} {F : Ctx}
    (stmt : List RawStmt → ElabM (SProg C)) (input : RecursiveFrameInput C F)
    (err : String) :
    runRecursiveFrame stmt input = .error err ↔
      stmt input.raw input.scope (input.locals, input.afterLowerCounter) {} = .error err ∨
      ∃ parts locals memo,
        stmt input.raw input.scope (input.locals, input.afterLowerCounter) {} =
          .ok ((parts, locals), memo) ∧
        SProg.chain input.placementNames F parts = .error err := by
  unfold runRecursiveFrame
  cases hs : stmt input.raw input.scope (input.locals, input.afterLowerCounter) {} with
  | error e => simp only [ReaderT.run, StateT.run, hs, Bind.bind, Except.bind,
      Except.error.injEq, reduceCtorEq, false_and, exists_false, or_false]
  | ok result =>
    rcases result with ⟨⟨parts, locals⟩, memo⟩
    simp only [ReaderT.run, StateT.run, hs, Bind.bind, Except.bind, reduceCtorEq,
      Except.ok.injEq, Prod.mk.injEq, false_or]
    cases hp : SProg.chain input.placementNames F parts <;>
      simp only [Pure.pure, Except.pure,
        reduceCtorEq, Except.error.injEq]
    all_goals grind only

/-- A caller declaration index comes from the actual first-index equation;
all preceding entries have different aliases. The contract lookup is a separate
index and is never equated to this one. -/
theorem declaration_selection (sc : ElabScope) (f : String) (i : Nat)
    (h : sc.funs.findIdx? (·.1 == f) = some i) :
    ∃ hi : i < sc.funs.length, (sc.funs[i]).1 = f ∧
      ∀ j (hj : j < i), (sc.funs[j]'(Nat.lt_trans hj hi)).1 ≠ f := by
  obtain ⟨hi, hn, hp⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hi, by simpa only [beq_iff_eq] using hn,
    fun j hj => by simpa only [beq_iff_eq] using hp j hj⟩

/-- Decompose the actual successful state/error computation. No success or
state-preservation property of the arbitrary prefix is assumed. -/
private theorem bind_success_iff {α β : Type} (x : ElabM α) (next : α → ElabM β)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : β) :
    (x >>= next) sc locals memo = .ok ((result, final), finalMemo) ↔
      ∃ value middle middleMemo,
        x sc locals memo = .ok ((value, middle), middleMemo) ∧
        next value sc middle middleMemo = .ok ((result, final), finalMemo) := by
  change Except.bind (x sc locals memo) _ = _ ↔ _
  cases hx : x sc locals memo with
  | error err => simp only [Except.bind, reduceCtorEq, false_and, exists_false]
  | ok output =>
    rcases output with ⟨⟨value, middle⟩, middleMemo⟩
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨value, middle, middleMemo, ⟨⟨rfl, rfl⟩, rfl⟩, h⟩
    · rintro ⟨v, st, m, ⟨⟨hv, hs⟩, hm⟩, h⟩
      subst v st m
      exact h

/-- Links come from an actual lowering observation and the actual frame check
with the producer's input construction. The frame check may start from different
caller locals and memo (assembly preparation may have changed them). -/
theorem observed_maker_links {C : Contract} {F : Ctx} [FreshNames]
    (lower : ElabM (List RawStmt)) (stmt : List RawStmt → ElabM (SProg C))
    (template : RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (sc loweringScope : ElabScope) (before after : MutableState)
    (locals loweredLocals callerLocals final : ECtx × Nat)
    (memo loweredMemo callerMemo finalMemo : CallMemo) (raw : List RawStmt)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C)
    (hlower : observeCallLowering lower sc locals memo =
      .ok (((raw, loweringScope, before, after), loweredLocals), loweredMemo))
    (hframe : checkFirstFrameEvent stmt
        (fun n bt => { template with
          raw := raw, outer := sc, afterLowerCounter := loweredLocals.2, depth := n, below := bt })
        d i j ρ loweringScope before after sc callerLocals callerMemo =
      .ok (((thunk, event), final), finalMemo)) :
    event.loweringScope = sc ∧
    event.frameInput.outer = event.loweringScope ∧
    event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
    lower event.loweringScope event.beforeLower.1 event.beforeLower.2 =
      .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨hs, hb, ha, hr⟩ := observeCallLowering_success lower sc loweringScope
    locals loweredLocals memo loweredMemo raw before after hlower
  obtain ⟨output, _, _, _, _, he⟩ := checkFirstFrameEvent_success stmt
    (fun n bt => { template with
      raw := raw, outer := sc, afterLowerCounter := loweredLocals.2, depth := n, below := bt })
    d i j ρ loweringScope before after sc callerLocals callerMemo
    thunk event final finalMemo hframe
  subst event
  change loweringScope = sc ∧ sc = loweringScope ∧
    loweredLocals.2 = after.1.2 ∧
    lower loweringScope before.1 before.2 = .ok ((raw, after.1), after.2)
  exact ⟨hs, hs.symm, by rw [ha], by simpa only [hs, hb, ha] using hr⟩

/-- Actual observed-lowering/fresh-frame segment, allowing an arbitrary
intervening computation that may change both mutable state layers. The captured
lowering counter and reader links are derived, not supplied as premises.
This segment theorem alone does not establish occurrence in the whole core. -/
theorem observed_fresh_segment_links {C : Contract} {F : Ctx} [FreshNames]
    (lower : ElabM (List RawStmt)) (between : ElabM Unit)
    (stmt : List RawStmt → ElabM (SProg C)) (template : RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C)
    (h : (do
      let (raw, loweringScope, before, after) ← observeCallLowering lower
      let k₁ := (← get).2
      between
      let frameScope ← read
      checkFirstFrameEvent stmt
        (fun n bt => { template with
          raw := raw, outer := frameScope, afterLowerCounter := k₁, depth := n, below := bt })
        d i j ρ loweringScope before after :
      ElabM ((Unit → Prog C F F) × FirstFrameEvent C)) sc locals memo =
        .ok (((thunk, event), final), finalMemo)) :
    event.loweringScope = sc ∧
    event.frameInput.outer = event.loweringScope ∧
    event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
    lower event.loweringScope event.beforeLower.1 event.beforeLower.2 =
      .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨⟨raw, loweringScope, before, after⟩, loweredLocals, loweredMemo,
    hlower, hrest⟩ := (bind_success_iff _ _ sc locals final memo finalMemo
      (thunk, event)).mp h
  change (between >>= fun _ =>
      checkFirstFrameEvent stmt
        (fun n bt => { template with
          raw := raw, outer := sc, afterLowerCounter := loweredLocals.2, depth := n, below := bt })
        d i j ρ loweringScope before after) sc loweredLocals loweredMemo =
      .ok (((thunk, event), final), finalMemo) at hrest
  obtain ⟨ignored, callerLocals, callerMemo, _, hframe⟩ :=
    (bind_success_iff _ _ sc loweredLocals final loweredMemo finalMemo
      (thunk, event)).mp hrest
  exact observed_maker_links lower stmt template d i j ρ sc loweringScope
    before after locals loweredLocals callerLocals final memo loweredMemo
    callerMemo finalMemo raw thunk event hlower hframe

/-! Caller composition over the published traced integration. -/

open Solidity.Correctness.Lowering.Sim.AssociationV2.Occurrence

private def EventPost {C : Contract} {α : Type} (sc : ElabScope)
    (Q : FirstFrameEvent C → Prop)
    (action : ElabM (α × Option (FirstFrameEvent C))) : Prop :=
  ∀ locals memo value event final finalMemo,
    action sc locals memo = .ok (((value, some event), final), finalMemo) → Q event

/-- Actual eager-frame computation, its placement names, and the same lazy thunk.
This certifies the first frame only; later lazy failures retain their fallback. -/
def CheckedFrameThunk {C : Contract} {F : Ctx} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C)) (names : List Var)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C) : Prop :=
  ∃ (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (output : RecursiveFrameOutput C F),
    runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
    (input (recDepth - 1) (fun _ => Prog.recBase)).placementNames = names ∧
    event = FirstFrameEvent.ofFrame event.declaration event.callerIndex event.contractIndex
      event.«renaming» event.loweringScope event.beforeLower event.afterLower
      (input (recDepth - 1) (fun _ => Prog.recBase)) output ∧
    thunk = recursiveFrameThunk stmt input

/-- The actual assembled recursive call contains the certified lazy thunk. -/
def AssembledFrame {C : Contract} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C)) (f : String)
    (Γ : NCtx) {ps : Ctx} (args : Args C Γ.ctx ps)
    (call : SStmt C) (event : FirstFrameEvent C) : Prop :=
  ∃ (slots out : Ctx) (ret : CallRet Γ.ctx slots out) (thunk : Unit → Prog C (slots ++ ps) (slots ++ ps)),
    CheckedFrameThunk stmt (ret.names ++ args.names) thunk event ∧
    call = .of Γ (.callRec f recDepth args ret thunk)

/-- Returned code preserves the actual assembly and conditional panic instrumentation. -/
def ReturnedFrame {C : Contract} [FreshNames] (sc : ElabScope)
    (stmt : List RawStmt → ElabM (SProg C)) (f : String)
    (result : CallResult C) (event : FirstFrameEvent C) : Prop :=
  ∃ (Γ : NCtx) (ps : Ctx) (args : Args C Γ.ctx ps)
    (mret : Option (RefTy × Var × Bool)) (mrets : List (Var × LocalTy)) (call : SStmt C),
    AssembledFrame stmt f Γ args call event ∧ args.separated Γ.names = true ∧
    result = ([if sc.retainFailureData && sc.top then
      { call with s := call.s.withPanics } else call],
      mret.map (fun (R, r, storage) => (Γ, R, r, storage)), mrets)

/-- `CheckedFrameThunk` together with the exact frame input family that was used:
every unrolled level is the checked base input with only depth and below replaced. -/
def RecordedFrameThunk {C : Contract} {F : Ctx} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C)) (names : List Var)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C) : Prop :=
  ∃ (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (output : RecursiveFrameOutput C F),
    runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
    (input (recDepth - 1) (fun _ => Prog.recBase)).placementNames = names ∧
    event = FirstFrameEvent.ofFrame event.declaration event.callerIndex event.contractIndex
      event.«renaming» event.loweringScope event.beforeLower event.afterLower
      (input (recDepth - 1) (fun _ => Prog.recBase)) output ∧
    thunk = recursiveFrameThunk stmt input ∧
    ∀ n below, input n below =
      { input (recDepth - 1) (fun _ => Prog.recBase) with depth := n, below := below }

/-- The actual assembled recursive call contains the recorded lazy thunk. -/
def RecordedAssembledFrame {C : Contract} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C)) (f : String)
    (Γ : NCtx) {ps : Ctx} (args : Args C Γ.ctx ps)
    (call : SStmt C) (event : FirstFrameEvent C) : Prop :=
  ∃ (slots out : Ctx) (ret : CallRet Γ.ctx slots out) (thunk : Unit → Prog C (slots ++ ps) (slots ++ ps)),
    RecordedFrameThunk stmt (ret.names ++ args.names) thunk event ∧
    call = .of Γ (.callRec f recDepth args ret thunk)

/-- `ReturnedFrame` with the recorded frame input family. -/
def RecordedReturnedFrame {C : Contract} [FreshNames] (sc : ElabScope)
    (stmt : List RawStmt → ElabM (SProg C)) (f : String)
    (result : CallResult C) (event : FirstFrameEvent C) : Prop :=
  ∃ (Γ : NCtx) (ps : Ctx) (args : Args C Γ.ctx ps)
    (mret : Option (RefTy × Var × Bool)) (mrets : List (Var × LocalTy)) (call : SStmt C),
    RecordedAssembledFrame stmt f Γ args call event ∧ args.separated Γ.names = true ∧
    result = ([if sc.retainFailureData && sc.top then
      { call with s := call.s.withPanics } else call],
      mret.map (fun (R, r, storage) => (Γ, R, r, storage)), mrets)

/-- Forgetting the family law recovers the published checked thunk. -/
theorem RecordedFrameThunk.checked {C : Contract} {F : Ctx} [FreshNames]
    {stmt : List RawStmt → ElabM (SProg C)} {names : List Var}
    {thunk : Unit → Prog C F F} {event : FirstFrameEvent C}
    (h : RecordedFrameThunk stmt names thunk event) :
    CheckedFrameThunk stmt names thunk event := by
  obtain ⟨input, output, hr, hn, he, ht, _⟩ := h
  exact ⟨input, output, hr, hn, he, ht⟩

/-- Forgetting the family law recovers the published returned frame. -/
theorem RecordedReturnedFrame.returned {C : Contract} [FreshNames] {sc : ElabScope}
    {stmt : List RawStmt → ElabM (SProg C)} {f : String}
    {result : CallResult C} {event : FirstFrameEvent C}
    (h : RecordedReturnedFrame sc stmt f result event) :
    ReturnedFrame sc stmt f result event := by
  obtain ⟨Γ, ps, args, mret, mrets, call, ⟨slots, out, ret, thunk, ht, hc⟩, hs, hr⟩ := h
  exact ⟨Γ, ps, args, mret, mrets, call, ⟨slots, out, ret, thunk, ht.checked, hc⟩, hs, hr⟩

/-- The recorded input is the family's unrolled base; only then are its depth
and below read off as `recDepth - 1` and `Prog.recBase`. -/
theorem RecordedFrameThunk.base {C : Contract} {F : Ctx} [FreshNames]
    {stmt : List RawStmt → ElabM (SProg C)} {names : List Var}
    {thunk : Unit → Prog C F F} {event : FirstFrameEvent C}
    (h : RecordedFrameThunk stmt names thunk event) :
    event.frameInput.depth = recDepth - 1 ∧
    event.frameInput.below = fun _ => Prog.recBase := by
  obtain ⟨input, output, _, _, he, _, hfamily⟩ := h
  rw [he]
  change (input (recDepth - 1) (fun _ => Prog.recBase)).depth = recDepth - 1 ∧
    (input (recDepth - 1) (fun _ => Prog.recBase)).below = fun _ => Prog.recBase
  rw [hfamily]
  exact ⟨rfl, rfl⟩

/-- Every present returned event has the recorded base depth and below. -/
theorem RecordedReturnedFrame.base {C : Contract} [FreshNames] {sc : ElabScope}
    {stmt : List RawStmt → ElabM (SProg C)} {f : String}
    {result : CallResult C} {event : FirstFrameEvent C}
    (h : RecordedReturnedFrame sc stmt f result event) :
    event.frameInput.depth = recDepth - 1 ∧
    event.frameInput.below = fun _ => Prog.recBase := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, ht, _⟩, _, _⟩ := h
  exact ht.base

private def ResultPost {C : Contract} {α : Type} (sc : ElabScope)
    (Q : α → FirstFrameEvent C → Prop)
    (action : ElabM (α × Option (FirstFrameEvent C))) : Prop :=
  ∀ locals memo value event final finalMemo,
    action sc locals memo = .ok (((value, some event), final), finalMemo) → Q value event

private def InputLinks {C : Contract} [FreshNames] (ctor selfFrame : Bool)
    (sc : ElabScope) (event : FirstFrameEvent C) : Prop :=
  event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
    event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
    calleeBody C event.declaration event.«renaming» ctor (selfFrame || sc.selfFrame)
      event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
        .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2)

private theorem eventPost_bind {C : Contract} {α β : Type}
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (prior : ElabM α) (next : α → ElabM (β × Option (FirstFrameEvent C)))
    (hn : ∀ value, EventPost sc Q (next value)) : EventPost sc Q (prior >>= next) := by
  intro locals memo value event final finalMemo h
  change Except.bind (prior sc locals memo) _ = _ at h
  cases hp : prior sc locals memo with
  | error err => simp only [hp, Except.bind, reduceCtorEq] at h
  | ok output =>
    rcases output with ⟨⟨a, middle⟩, middleMemo⟩
    simp only [hp, Except.bind] at h
    exact hn a middle middleMemo value event final finalMemo h

private theorem eventPost_read {C : Contract} {α : Type}
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (next : ElabScope → ElabM (α × Option (FirstFrameEvent C)))
    (hn : EventPost sc Q (next sc)) : EventPost sc Q (read >>= next) := by
  intro locals memo value event final finalMemo h
  change next sc sc locals memo = _ at h
  exact hn locals memo value event final finalMemo h

private theorem eventPost_pure {C : Contract} {α : Type}
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop) (value : α)
    (ev : Option (FirstFrameEvent C)) (hq : ∀ e, ev = some e → Q e) :
    EventPost sc Q (pure (value, ev)) := by
  intro locals memo answer event final finalMemo h
  change Except.ok (((value, ev), locals), memo) = _ at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact hq event h.1.1.2

private theorem eventPost_throw {C : Contract} {α : Type}
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop) (err : String) :
    EventPost (α := α) sc Q (throw err) := by
  intro locals memo answer event final finalMemo h
  cases h

/-- The actual observation equation is retained for the continuation. Its reader
and captured counter are fixed before arbitrary later state changes. -/
private theorem eventPost_observe_get {C : Contract} {α : Type}
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop) (lower : ElabM (List RawStmt))
    (next : (List RawStmt × ElabScope × MutableState × MutableState) →
      (ECtx × Nat) → ElabM (α × Option (FirstFrameEvent C)))
    (hn : ∀ raw before beforeMemo after afterMemo,
      lower sc before beforeMemo = .ok ((raw, after), afterMemo) →
      EventPost sc Q (next (raw, sc, (before, beforeMemo), (after, afterMemo)) after)) :
    EventPost sc Q (do
      let observed ← observeCallLowering lower
      let captured ← get
      next observed captured) := by
  intro locals memo value event final finalMemo h
  change Except.bind (observeCallLowering lower sc locals memo) _ = _ at h
  cases hl : lower sc locals memo with
  | error err =>
    simp only [observeCallLowering, hl, Except.map, Except.bind, reduceCtorEq] at h
  | ok output =>
    rcases output with ⟨⟨raw, after⟩, afterMemo⟩
    simp only [observeCallLowering, hl, Except.map, Except.bind] at h
    change next (raw, sc, (locals, memo), (after, afterMemo)) after
      sc after afterMemo = .ok (((value, some event), final), finalMemo) at h
    exact hn raw locals memo after afterMemo hl after afterMemo value event final finalMemo h

private theorem eventPost_checked {C : Contract} {F : Ctx} [FreshNames]
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (lowerScope : ElabScope) (before after : MutableState)
    (hq : ∀ output, Q (FirstFrameEvent.ofFrame d i j ρ lowerScope before after
      (input (recDepth - 1) (fun _ => Prog.recBase)) output)) :
    EventPost sc Q ((fun checked => (checked.1, some checked.2)) <$>
      checkFirstFrameEvent stmt input d i j ρ lowerScope before after) := by
  intro locals memo value event final finalMemo h
  change Except.map (fun v => (((v.1.1.1, some v.1.1.2), v.1.2), v.2))
    (checkFirstFrameEvent stmt input d i j ρ lowerScope before after sc locals memo) = _ at h
  cases hc : checkFirstFrameEvent stmt input d i j ρ lowerScope before after sc locals memo with
  | error err => simp only [hc, Except.map, reduceCtorEq] at h
  | ok output =>
    rcases output with ⟨⟨⟨thunk, ev⟩, ls⟩, ms⟩
    simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨⟨_, he⟩, _⟩, _⟩
    subst ev
    obtain ⟨out, _, _, _, _, hev⟩ := checkFirstFrameEvent_success stmt input d i j ρ
      lowerScope before after sc locals memo thunk event ls ms hc
    rw [hev]
    exact hq out

private theorem eventPost_assemble {C : Contract} [FreshNames]
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) (recursive : Option (Nat × Maker C))
    (makers : ∀ n mk, recursive = some (n, mk) → ∀ F ns, EventPost sc Q (mk F ns)) :
    EventPost sc Q (assembleCallTrace f ps Γ args kind res Γp mrets P recursive) := by
  intro locals memo call event final finalMemo h
  obtain ⟨p, ls, ms, _, hd⟩ := (assemble_success f ps Γ args kind res Γp mrets P
    recursive sc locals final memo finalMemo call (some event)).mp h
  cases recursive with
  | none =>
    obtain ⟨_, _, _, he, _, _⟩ := (nonrecursive_success f ps Γ args p sc ls final
      ms finalMemo call (some event)).mp hd
    cases he
  | some pair =>
    rcases pair with ⟨n, mk⟩
    obtain ⟨thunk, hm, _⟩ := (recursive_success f ps Γ args p n mk sc ls final
      ms finalMemo call (some event)).mp hd
    exact makers n mk rfl (p.slots ++ ps) (p.ret.names ++ args.names)
      ls ms thunk event final finalMemo hm

private theorem eventPost_finish {C : Contract} {α β : Type}
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (action : ElabM (α × Option (FirstFrameEvent C))) (finish : α → ElabM β)
    (source : EventPost sc Q action) :
    EventPost sc Q (do
      let checked ← action
      (fun result => (result, checked.2)) <$> finish checked.1) := by
  intro locals memo result event final finalMemo h
  change Except.bind (action sc locals memo) _ = _ at h
  cases ha : action sc locals memo with
  | error err => simp only [ha, Except.bind, reduceCtorEq] at h
  | ok checked =>
    rcases checked with ⟨⟨⟨value, ev⟩, ls⟩, ms⟩
    simp only [ha, Except.bind] at h
    change Except.map (fun v => (((v.1.1, ev), v.1.2), v.2))
      (finish value sc ls ms) = .ok (((result, some event), final), finalMemo) at h
    cases hf : finish value sc ls ms with
    | error err => simp only [hf, Except.map, reduceCtorEq] at h
    | ok finished =>
      rcases finished with ⟨⟨answer, endLocals⟩, endMemo⟩
      simp only [hf, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨_, he⟩, _⟩, _⟩
      subst ev
      exact source locals memo value event ls ms ha

private theorem resultPost_bind {C : Contract} {α β : Type}
    (sc : ElabScope) (Q : β → FirstFrameEvent C → Prop)
    (prior : ElabM α) (next : α → ElabM (β × Option (FirstFrameEvent C)))
    (hn : ∀ value, ResultPost sc Q (next value)) : ResultPost sc Q (prior >>= next) := by
  intro locals memo value event final finalMemo h
  change Except.bind (prior sc locals memo) _ = _ at h
  cases hp : prior sc locals memo with
  | error err => simp only [hp, Except.bind, reduceCtorEq] at h
  | ok output =>
    rcases output with ⟨⟨a, middle⟩, middleMemo⟩
    simp only [hp, Except.bind] at h
    exact hn a middle middleMemo value event final finalMemo h

private theorem resultPost_read {C : Contract} {α : Type}
    (sc : ElabScope) (Q : α → FirstFrameEvent C → Prop)
    (next : ElabScope → ElabM (α × Option (FirstFrameEvent C)))
    (hn : ResultPost sc Q (next sc)) : ResultPost sc Q (read >>= next) := by
  intro locals memo value event final finalMemo h
  change next sc sc locals memo = _ at h
  exact hn locals memo value event final finalMemo h

private theorem resultPost_pure {C : Contract} {α : Type}
    (sc : ElabScope) (Q : α → FirstFrameEvent C → Prop) (value : α)
    (ev : Option (FirstFrameEvent C)) (hq : ∀ e, ev = some e → Q value e) :
    ResultPost sc Q (pure (value, ev)) := by
  intro locals memo answer event final finalMemo h
  change Except.ok (((value, ev), locals), memo) = _ at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨hv, he⟩, _⟩, _⟩
  subst answer
  exact hq event he

private theorem resultPost_throw {C : Contract} {α : Type}
    (sc : ElabScope) (Q : α → FirstFrameEvent C → Prop) (err : String) :
    ResultPost (α := α) sc Q (throw err) := by
  intro locals memo answer event final finalMemo h
  cases h

private theorem resultPost_checked {C : Contract} {F : Ctx} [FreshNames]
    (sc : ElabScope) (Q : (Unit → Prog C F F) → FirstFrameEvent C → Prop)
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (lowerScope : ElabScope) (before after : MutableState)
    (hq : ∀ output, runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output →
      Q (recursiveFrameThunk stmt input) (FirstFrameEvent.ofFrame d i j ρ lowerScope before after
      (input (recDepth - 1) (fun _ => Prog.recBase)) output)) :
    ResultPost sc Q ((fun checked => (checked.1, some checked.2)) <$>
      checkFirstFrameEvent stmt input d i j ρ lowerScope before after) := by
  intro locals memo value event final finalMemo h
  change Except.map (fun v => (((v.1.1.1, some v.1.1.2), v.1.2), v.2))
    (checkFirstFrameEvent stmt input d i j ρ lowerScope before after sc locals memo) = _ at h
  cases hc : checkFirstFrameEvent stmt input d i j ρ lowerScope before after sc locals memo with
  | error err => simp only [hc, Except.map, reduceCtorEq] at h
  | ok output =>
    rcases output with ⟨⟨⟨thunk, ev⟩, ls⟩, ms⟩
    simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨⟨hv, he⟩, _⟩, _⟩
    subst ev
    obtain ⟨out, hr, _, _, ht, hev⟩ := checkFirstFrameEvent_success stmt input d i j ρ
      lowerScope before after sc locals memo thunk event ls ms hc
    subst value
    rw [ht, hev]
    exact hq out hr

private theorem resultPost_assemble {C : Contract} [FreshNames]
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (stmt : List RawStmt → ElabM (SProg C))
    (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) (recursive : Option (Nat × Maker C))
    (makers : ∀ n mk, recursive = some (n, mk) → ∀ F ns,
      ResultPost sc (fun thunk event => Q event ∧ n = recDepth ∧
        RecordedFrameThunk stmt ns thunk event) (mk F ns)) :
    ResultPost sc (fun call event => Q event ∧ RecordedAssembledFrame stmt f Γ args call event)
      (assembleCallTrace f ps Γ args kind res Γp mrets P recursive) := by
  intro locals memo call event final finalMemo h
  obtain ⟨p, ls, ms, _, hd⟩ := (assemble_success f ps Γ args kind res Γp mrets P
    recursive sc locals final memo finalMemo call (some event)).mp h
  cases recursive with
  | none =>
    obtain ⟨_, _, _, he, _, _⟩ := (nonrecursive_success f ps Γ args p sc ls final
      ms finalMemo call (some event)).mp hd
    cases he
  | some pair =>
    rcases pair with ⟨n, mk⟩
    obtain ⟨thunk, hm, hc⟩ := (recursive_success f ps Γ args p n mk sc ls final
      ms finalMemo call (some event)).mp hd
    obtain ⟨hq, hn, checked⟩ := makers n mk rfl (p.slots ++ ps)
      (p.ret.names ++ args.names) ls ms thunk event final finalMemo hm
    exact ⟨hq, p.slots, p.out, p.ret, thunk, checked, by simpa only [hn] using hc.symm⟩

/-- Finishing preserves exactly the conditional instrumentation in returned code. -/
private theorem finish_result_code {C : Contract} [FreshNames]
    (f : String) (Γ : NCtx) {ps : Ctx} (args : Args C Γ.ctx ps)
    (mret : Option (RefTy × Var × Bool)) (mrets : List (Var × LocalTy))
    (call : SStmt C) (sc : ElabScope) (locals final : ECtx × Nat)
    (memo finalMemo : CallMemo) (result : CallResult C)
    (h : finishCallResultV2 C f Γ args mret mrets call sc locals memo =
      .ok ((result, final), finalMemo)) :
    args.separated Γ.names = true ∧
    result = ([if sc.retainFailureData && sc.top then
      { call with s := call.s.withPanics } else call],
      mret.map (fun (R, r, storage) => (Γ, R, r, storage)), mrets) := by
  cases hs : args.separated Γ.names with
  | false =>
    simp only [finishCallResultV2, hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  | true =>
    simp only [finishCallResultV2, hs, ↓reduceIte,
      pure_bind] at h
    change Except.ok ((_, locals), memo) = .ok ((result, final), finalMemo) at h
    exact ⟨rfl, (congrArg (fun x => x.1.1) (Except.ok.inj h)).symm⟩

private theorem resultPost_finish {C : Contract} [FreshNames]
    (sc : ElabScope) (Q : FirstFrameEvent C → Prop)
    (stmt : List RawStmt → ElabM (SProg C))
    (f : String) (Γ : NCtx) {ps : Ctx} (args : Args C Γ.ctx ps)
    (mret : Option (RefTy × Var × Bool)) (mrets : List (Var × LocalTy))
    (action : ElabM (SStmt C × Option (FirstFrameEvent C)))
    (source : ResultPost sc (fun call event => Q event ∧ RecordedAssembledFrame stmt f Γ args call event) action) :
    ResultPost sc (fun result event => Q event ∧ RecordedReturnedFrame sc stmt f result event) (do
      let checked ← action
      (fun result => (result, checked.2)) <$> finishCallResultV2 C f Γ args mret mrets checked.1) := by
  intro locals memo result event final finalMemo h
  change Except.bind (action sc locals memo) _ = _ at h
  cases ha : action sc locals memo with
  | error err => simp only [ha, Except.bind, reduceCtorEq] at h
  | ok checked =>
    rcases checked with ⟨⟨⟨call, ev⟩, ls⟩, ms⟩
    simp only [ha, Except.bind] at h
    change Except.map (fun v => (((v.1.1, ev), v.1.2), v.2))
      (finishCallResultV2 C f Γ args mret mrets call sc ls ms) =
        .ok (((result, some event), final), finalMemo) at h
    cases hf : finishCallResultV2 C f Γ args mret mrets call sc ls ms with
    | error err => simp only [hf, Except.map, reduceCtorEq] at h
    | ok finished =>
      rcases finished with ⟨⟨answer, endLocals⟩, endMemo⟩
      simp only [hf, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨hv, he⟩, _⟩, _⟩
      subst ev answer
      obtain ⟨hq, assembled⟩ := source locals memo call event ls ms ha
      exact ⟨hq, Γ, ps, args, mret, mrets, call, assembled, finish_result_code f Γ args mret mrets call sc ls
        endLocals ms endMemo result hf⟩

-- Restrict automation to a syntactically exposed bind. In particular it must
-- not solve higher-order unification by treating an opaque whole action as a
-- reader continuation, nor unfold a forIn body looking for a prior.
open Lean Meta Elab Tactic in
elab "provenance_post_let" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``EventPost do
    throwError "expected EventPost"
  let args := target.getAppArgs
  let action := args.back!.headBeta.consumeMData
  let .letE _ _ value body _ := action | throwError "no outer let"
  let normalized := mkAppN target.getAppFn (args.set! (args.size - 1) (body.instantiate1 value))
  replaceMainGoal [← (← getMainGoal).change normalized]

open Lean Meta Elab Tactic in
elab "provenance_post_prefix" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``EventPost do
    throwError "expected EventPost"
  let action := target.getAppArgs.back!.headBeta.consumeMData
  unless action.isAppOf ``Bind.bind do
    throwError "no exposed bind; preserve callback body"
  let args := action.getAppArgs
  let prior := args[args.size - 2]!
  let next := args.back!
  let params := target.getAppArgs
  let sc := params[params.size - 3]!
  let q := params[params.size - 2]!
  if prior.isAppOf ``MonadReader.read then
    let rule ← mkAppM ``eventPost_read #[sc, q, next]
    replaceMainGoal (← (← getMainGoal).apply rule)
  else
    let rule ← mkAppM ``eventPost_bind #[sc, q, prior, next]
    replaceMainGoal (← (← getMainGoal).apply rule)
    evalTactic (← `(tactic| intro x))

open Lean Meta Elab Tactic in
elab "provenance_post_split" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``EventPost do
    throwError "expected EventPost"
  let action := target.getAppArgs.back!.headBeta.consumeMData
  let isMatch := (← matchMatcherApp? action).isSome
  unless action.isAppOf ``ite || action.isAppOf ``dite || isMatch do
    throwError "no outer conditional/matcher; preserve callback body"
  evalTactic (← `(tactic| split))

-- Share the same guarded traversal across parameter, return and dispatch paths.
macro "provenance_post_walk" rule:ident : tactic =>
  `(tactic| repeat' first
    | apply $rule
    | provenance_post_let
    | provenance_post_prefix
    | apply eventPost_throw
    | (apply eventPost_pure; intro ev he; cases he)
    | provenance_post_split)

open Lean Meta Elab Tactic in
elab "provenance_result_let" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``ResultPost do
    throwError "expected ResultPost"
  let args := target.getAppArgs
  let action := args.back!.headBeta.consumeMData
  let .letE _ _ value body _ := action | throwError "no outer let"
  let normalized := mkAppN target.getAppFn (args.set! (args.size - 1) (body.instantiate1 value))
  replaceMainGoal [← (← getMainGoal).change normalized]

open Lean Meta Elab Tactic in
elab "provenance_result_prefix" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``ResultPost do
    throwError "expected ResultPost"
  let action := target.getAppArgs.back!.headBeta.consumeMData
  unless action.isAppOf ``Bind.bind do
    throwError "no exposed bind; preserve callback body"
  let args := action.getAppArgs
  let prior := args[args.size - 2]!
  let next := args.back!
  let params := target.getAppArgs
  let sc := params[params.size - 3]!
  let q := params[params.size - 2]!
  if prior.isAppOf ``MonadReader.read then
    let rule ← mkAppM ``resultPost_read #[sc, q, next]
    replaceMainGoal (← (← getMainGoal).apply rule)
  else
    let rule ← mkAppM ``resultPost_bind #[sc, q, prior, next]
    replaceMainGoal (← (← getMainGoal).apply rule)
    evalTactic (← `(tactic| intro x))

open Lean Meta Elab Tactic in
elab "provenance_result_split" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOf ``ResultPost do
    throwError "expected ResultPost"
  let action := target.getAppArgs.back!.headBeta.consumeMData
  let isMatch := (← matchMatcherApp? action).isSome
  unless action.isAppOf ``ite || action.isAppOf ``dite || isMatch do
    throwError "no outer conditional/matcher; preserve callback body"
  evalTactic (← `(tactic| split))

-- Share the same guarded traversal across parameter, return and dispatch paths.
macro "provenance_result_walk" rule:ident : tactic =>
  `(tactic| repeat' first
    | apply $rule
    | provenance_result_let
    | provenance_result_prefix
    | apply resultPost_throw
    | (apply resultPost_pure; intro ev he; cases he)
    | provenance_result_split)

/-- Actual header facts for a present freshly checked event. Contract lookup
retains its own defaulted index; it is not identified with the caller index. -/
private def HeaderProvenance (C : Contract) (f : String) (ctor : Bool)
    (sc : ElabScope) (event : FirstFrameEvent C) : Prop :=
  ctor = false ∧ sc.recs.find? (·.name == f) = none ∧
    isRecursiveC C f = true ∧ event.alias = f ∧
    sc.funs.findIdx? (·.1 == f) = some event.callerIndex ∧
    (sc.funs[event.callerIndex]?.map Prod.snd) = some event.declaration ∧
    event.contractIndex = (C.funs.findIdx? (·.1 == f)).getD 0

/-- The actual first-frame input fields used at the selected frame push: its
alias, names, raw body, locals, outer reader, the recursive function scope at the
event's contract index and the combined self-frame flag. Depth and below come
separately from the recorded family's unrolled base (`RecordedFrameThunk.base`). -/
def FirstFramePush (C : Contract) (f : String) (selfFrame : Bool)
    (sc : ElabScope) (event : FirstFrameEvent C) : Prop :=
  event.frameInput.alias = f ∧ event.frameInput.params = event.parameterNames ∧
    event.frameInput.rets = event.returnNames ∧ event.frameInput.raw = event.loweredRaw ∧
    event.frameInput.locals = event.calleeLocals ∧ event.frameInput.outer = sc ∧
    event.frameInput.funs = C.funs.take event.contractIndex ++
      (C.funs.drop event.contractIndex).filter (fun entry => (recPartnersC C f).contains entry.1) ∧
    event.frameInput.selfFrame = (selfFrame || sc.selfFrame)

/-- A recursive selection returns the actual recursive function scope. -/
private def SelectedScope (C : Contract) (f : String) (recursive : Bool)
    (scope : List (Name × FunDecl)) : Prop :=
  recursive = true → scope = C.funs.take ((C.funs.findIdx? (·.1 == f)).getD 0) ++
    (C.funs.drop ((C.funs.findIdx? (·.1 == f)).getD 0)).filter
      (fun entry => (recPartnersC C f).contains entry.1)

/-- The nonconstructor continuation retains the actual first-index lookup and
its selected declaration. Constructor handling does not assume this lookup. -/
private def SelectedHeader (funs : List (Name × FunDecl)) (f : String)
    (ctor : Bool) (d : FunDecl) : Prop :=
  ctor = false → ∃ index, funs.findIdx? (·.1 == f) = some index ∧
    (funs[index]?.map Prod.snd) = some d

private theorem selected_header_lookup (funs : List (Name × FunDecl))
    (f : String) (index : Nat)
    (h : funs.findIdx? (·.1 == f) = some index) :
    (funs[index]?.map Prod.snd) = some ((funs[index]?.map Prod.snd).getD default) := by
  obtain ⟨hi, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

/-- The fresh recursive branch excludes constructors and records recursion. -/
private theorem fresh_recursive_branch (ctor recursive : Bool)
    (h : (!ctor && recursive) = true) : ctor = false ∧ recursive = true := by
  cases hc : ctor with
  | false =>
    exact ⟨rfl, by simpa only [hc, Bool.not_false, Bool.true_and] using h⟩
  | true => simp only [hc, Bool.not_true, Bool.false_and, Bool.false_eq_true] at h

/-- One traversal retains lowering computation and actual header selection.
The public input-link theorem below remains its unchanged first projection. -/
private theorem core_event_provenance
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetCoreTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    InputLinks ctor selfFrame sc event ∧ HeaderProvenance C f ctor sc event ∧
      FirstFramePush C f selfFrame sc event := by
  suffices hp : EventPost sc (fun ev => InputLinks ctor selfFrame sc ev ∧
      HeaderProvenance C f ctor sc ev ∧ FirstFramePush C f selfFrame sc ev)
      (elabCallRetCoreTraceV2 C rc f args res resW targets ctor resNew selfFrame) from
    hp locals memo result event final finalMemo h
  generalize hQ : (fun ev => InputLinks ctor selfFrame sc ev ∧
    HeaderProvenance C f ctor sc ev ∧ FirstFramePush C f selfFrame sc ev) = Q
  unfold elabCallRetCoreTraceV2
  -- Share continuations before splitting cases, as in the published erasure proof.
  extract_lets dispatch value stmts rho0 gp0 pj0 pnames0 mret0 mrets0 P0 rb j partners
  apply eventPost_read
  extract_lets funs named dispatchCont
  have hn : ∀ u, EventPost sc Q (named u) := by as_aux_lemma =>
    intro u
    simp -zeta only [named]
    clear_value named dispatchCont
    apply eventPost_read
    extract_lets self
    apply eventPost_read
    extract_lets recs site recursive pick selected
    have hs : ∀ ds, SelectedHeader funs f ctor ds.1 →
        SelectedScope C f recursive ds.2 →
        EventPost sc Q (selected ds) := by as_aux_lemma =>
      intro ds hSelected hScope
      simp -zeta only [selected]
      clear_value selected
      extract_lets values params arity
      have hp : ∀ u, EventPost sc Q (params u) := by as_aux_lemma =>
        intro u
        simp -zeta only [params]
        clear_value params arity
        apply eventPost_bind
        intro Γ
        apply eventPost_bind
        intro Γn
        apply eventPost_bind
        intro initial
        extract_lets k0 targs0 iter Γs
        apply eventPost_bind
        intro parameters
        extract_lets finish
        have hf : ∀ mr mrs gr rho kind,
            EventPost sc Q (finish mr mrs gr rho kind) := by as_aux_lemma =>
          intro mr mrs gr rho kind
          simp -zeta only [finish]
          clear_value finish
          extract_lets Γf rnames assemble
          have hj : ∀ P rb u,
              (∀ n mk, rb = some (n, mk) → ∀ F ns,
                EventPost sc Q (mk F ns)) →
              EventPost sc Q (assemble P rb u) := by as_aux_lemma =>
            intro P rb u hmk
            simp -zeta only [assemble]
            apply eventPost_bind
            intro wk
            extract_lets as
            apply eventPost_finish
            exact eventPost_assemble sc Q _ _ _ _ _ _ _ _ _ _ hmk
          clear_value assemble
          cases hsite : site with
          | none =>
            simp only [pure_bind]
            split
            · -- A fresh event is impossible for a constructor or reused frame.
              rename_i hrec
              have hrec' : (!ctor && isRecursiveC C f) = true := by
                simpa only [recursive, hsite, Option.isSome, Bool.false_or] using hrec
              obtain ⟨hctor, hRecursive⟩ := fresh_recursive_branch ctor (isRecursiveC C f) hrec'
              have hNoFrame : sc.recs.find? (·.name == f) = none := by
                simpa only [site, hctor, Bool.false_eq_true, ↓reduceIte, recs] using hsite
              obtain ⟨index, hlookup, hdecl⟩ := hSelected hctor
              apply eventPost_observe_get
              intro raw before beforeMemo after afterMemo hlower
              apply hj
              intro n mk hm
              cases hm
              intro F ns
              apply eventPost_read
              apply eventPost_checked
              intro output
              rw [← hQ]
              refine ⟨⟨rfl, rfl, rfl, hlower⟩, ?_,
                rfl, rfl, rfl, rfl, rfl, rfl, hScope hrec, rfl⟩
              refine ⟨hctor, hNoFrame, hRecursive, rfl, ?_, ?_, rfl⟩
              · change funs.findIdx? (·.1 == f) =
                  some ((funs.findIdx? (·.1 == f)).getD 0)
                rw [hlookup]
                rfl
              · change (funs[(funs.findIdx? (·.1 == f)).getD 0]?.map Prod.snd) =
                  some ds.1
                simpa only [hlookup, Option.getD_some] using hdecl
            · apply eventPost_bind
              intro inline
              apply hj
              intro n mk hm
              simp only [rb, reduceCtorEq] at hm
          | some rf =>
            simp only [pure_bind]
            apply hj
            intro n mk hm
            cases hm
            intro F ns
            dsimp -zeta only
            split
            · apply eventPost_pure
              intro ev he
              cases he
            · apply eventPost_throw
        clear_value finish
        -- No loop definitions are unfolded: prefixes return arbitrary values
        -- into the shared proven finish continuation.
        provenance_post_walk hf
      clear_value params
      have ha : ∀ u, EventPost sc Q (arity u) := by as_aux_lemma =>
        intro u
        simp -zeta only [arity]
        provenance_post_walk hp
      clear_value arity
      provenance_post_walk ha
    clear_value selected
    -- Preserve the actual selector equation rather than forgetting this pure
    -- prefix through the arbitrary-value bind rule.
    split
    · rename_i hctor
      simp only [pure_bind]
      apply hs
      · intro hfalse
        simp only [hfalse, Bool.false_eq_true] at hctor
      · intro hrec
        simp only [recursive, hctor, Bool.not_true, Bool.false_and,
          Bool.false_eq_true] at hrec
    · cases hlookup : funs.findIdx? (·.1 == f) with
      | none => apply eventPost_throw
      | some index =>
        simp only
        split <;> simp only [pure_bind] <;> apply hs
        all_goals try
          intro hfalse
          exact ⟨index, hlookup, selected_header_lookup funs f index hlookup⟩
        · intro _
          rfl
        · rename_i hnrec
          intro hrec
          exact absurd hrec hnrec
  clear_value named
  have hd : ∀ u, EventPost sc Q (dispatchCont u) := by as_aux_lemma =>
    intro u
    simp -zeta only [dispatchCont]
    provenance_post_walk hn
  clear_value dispatchCont
  provenance_post_walk hd


/-- Reuse the unchanged input/header proof and separately retain the returned value. -/
private theorem core_event_result_provenance
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetCoreTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    (InputLinks ctor selfFrame sc event ∧ HeaderProvenance C f ctor sc event ∧
      FirstFramePush C f selfFrame sc event) ∧
      RecordedReturnedFrame sc rc.elabStmtsP f result event := by
  refine ⟨core_event_provenance C rc f args res resW targets ctor resNew selfFrame
    sc locals final memo finalMemo result event h, ?_⟩
  let Q := fun (_ : FirstFrameEvent C) => True
  let R := fun r ev => Q ev ∧ RecordedReturnedFrame sc rc.elabStmtsP f r ev
  suffices hp : ResultPost sc R
      (elabCallRetCoreTraceV2 C rc f args res resW targets ctor resNew selfFrame) from
    (hp locals memo result event final finalMemo h).2
  unfold elabCallRetCoreTraceV2
  -- Share continuations before splitting cases, as in the published erasure proof.
  extract_lets dispatch value stmts rho0 gp0 pj0 pnames0 mret0 mrets0 P0 rb j partners
  apply resultPost_read
  extract_lets funs named dispatchCont
  have hn : ∀ u, ResultPost sc R (named u) := by as_aux_lemma =>
    intro u
    simp -zeta only [named]
    clear_value named dispatchCont
    apply resultPost_read
    extract_lets self
    apply resultPost_read
    extract_lets recs site recursive pick selected
    have hs : ∀ ds, ResultPost sc R (selected ds) := by as_aux_lemma =>
      intro ds
      simp -zeta only [selected]
      clear_value selected
      extract_lets values params arity
      have hp : ∀ u, ResultPost sc R (params u) := by as_aux_lemma =>
        intro u
        simp -zeta only [params]
        clear_value params arity
        apply resultPost_bind
        intro Γ
        apply resultPost_bind
        intro Γn
        apply resultPost_bind
        intro initial
        extract_lets k0 targs0 iter Γs
        apply resultPost_bind
        intro parameters
        extract_lets finish
        have hf : ∀ mr mrs gr rho kind,
            ResultPost sc R (finish mr mrs gr rho kind) := by as_aux_lemma =>
          intro mr mrs gr rho kind
          simp -zeta only [finish]
          clear_value finish
          extract_lets Γf rnames assemble
          have hj : ∀ P rb u,
              (∀ n mk, rb = some (n, mk) → ∀ F ns,
                ResultPost sc (fun thunk ev => Q ev ∧ n = recDepth ∧
                  RecordedFrameThunk stmts ns thunk ev) (mk F ns)) →
              ResultPost sc R (assemble P rb u) := by as_aux_lemma =>
            intro P rb u hmk
            simp -zeta only [assemble]
            apply resultPost_bind
            intro wk
            extract_lets as
            change ResultPost sc (fun r ev => Q ev ∧ RecordedReturnedFrame sc stmts f r ev) _
            apply resultPost_finish
            exact resultPost_assemble sc Q stmts _ _ _ _ _ _ _ _ _ _ hmk
          clear_value assemble
          cases hsite : site with
          | none =>
            simp only [pure_bind]
            split
            · apply resultPost_bind
              rintro ⟨raw, loweringScope, beforeLower, afterLower⟩
              apply resultPost_bind
              intro captured
              apply hj
              intro n mk hm
              cases hm
              intro F ns
              apply resultPost_read
              apply resultPost_checked
              intro output hr
              exact ⟨True.intro, rfl, _, output, hr, rfl, rfl, rfl, fun _ _ => rfl⟩
            · apply resultPost_bind
              intro inline
              apply hj
              intro n mk hm
              simp only [rb, reduceCtorEq] at hm
          | some rf =>
            simp only [pure_bind]
            apply hj
            intro n mk hm
            cases hm
            intro F ns
            dsimp -zeta only
            split
            · apply resultPost_pure
              intro ev he
              cases he
            · apply resultPost_throw
        clear_value finish
        -- No loop definitions are unfolded: prefixes return arbitrary values
        -- into the shared proven finish continuation.
        provenance_result_walk hf
      clear_value params
      have ha : ∀ u, ResultPost sc R (arity u) := by as_aux_lemma =>
        intro u
        simp -zeta only [arity]
        provenance_result_walk hp
      clear_value arity
      provenance_result_walk ha
    clear_value selected
    provenance_result_walk hs
  clear_value named
  have hd : ∀ u, ResultPost sc R (dispatchCont u) := by as_aux_lemma =>
    intro u
    simp -zeta only [dispatchCont]
    provenance_result_walk hn
  clear_value dispatchCont
  provenance_result_walk hd


/-- Every fresh event from the callback-parametric core retains its reader,
frame input and actual lowering computation. No linkage or totality premise
is assumed. -/
theorem core_event_input_links
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetCoreTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
    event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
    calleeBody C event.declaration event.«renaming» ctor (selfFrame || sc.selfFrame)
      event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
        .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  exact (core_event_provenance C rc f args res resW targets ctor resNew selfFrame
    sc locals final memo finalMemo result event h).1

/-- Present fresh events certify the actual caller declaration lookup and
absence of a reused frame. The contract index retains its original fallback. -/
theorem core_event_header_provenance
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetCoreTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    ctor = false ∧ sc.recs.find? (·.name == f) = none ∧
    isRecursiveC C f = true ∧ event.alias = f ∧
    sc.funs.findIdx? (·.1 == f) = some event.callerIndex ∧
    (sc.funs[event.callerIndex]?.map Prod.snd) = some event.declaration ∧
    event.contractIndex = (C.funs.findIdx? (·.1 == f)).getD 0 := by
  exact (core_event_provenance C rc f args res resW targets ctor resNew selfFrame
    sc locals final memo finalMemo result event h).2.1

/-- Transfer the proved input links and lowering computation through the memo wrapper.
The published success API preserves exact enter/core/leave computations;
no public partial-name equation or kernel-totality hypothesis is assumed. -/
theorem wrapper_event_input_links
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetWithTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
    event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
    calleeBody C event.declaration event.«renaming» ctor (selfFrame || sc.selfFrame)
      event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
        .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨entry, inside, entered, coreSt, coreMemo, _, hc, _⟩ :=
    (elabCallRetWithTraceV2_eq_ok_iff C rc f args res resW targets ctor resNew selfFrame
      sc locals final memo finalMemo (result, some event)).mp h
  exact core_event_input_links C rc f args res resW targets ctor resNew selfFrame
    sc inside coreSt entered coreMemo result event hc


/-- An original callback-parametric wrapper success has an actual trace witness.
Only a present fresh-frame event carries these links; reuse and other successful
branches may emit no event. This does not identify the public partial elaborator. -/
theorem caller_event_input_links
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C)
    (h : elabCallRetWith C rc f args res resW targets ctor resNew selfFrame sc locals memo =
      .ok ((result, final), finalMemo)) :
    ∃ observed, elabCallRetWithTraceV2 C rc f args res resW targets ctor resNew selfFrame
        sc locals memo = .ok (((result, observed), final), finalMemo) ∧
      ∀ event, observed = some event →
        event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
        event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
        calleeBody C event.declaration event.«renaming» ctor (selfFrame || sc.selfFrame)
          event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
            .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨observed, traced⟩ :=
    (elabCallRetWith_eq_ok_iff_traceV2 C rc f args res resW targets ctor resNew selfFrame
      sc locals final memo finalMemo result).mp h
  refine ⟨observed, traced, ?_⟩
  intro event he
  exact wrapper_event_input_links C rc f args res resW targets ctor resNew selfFrame
    sc locals final memo finalMemo result event (he ▸ traced)

/-- The wrapper preserves the actual first caller lookup and the separate
contract fallback; memo entry/exit supplies the core computation equation. -/
theorem wrapper_event_header_provenance
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetWithTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    ctor = false ∧ sc.recs.find? (·.name == f) = none ∧
    isRecursiveC C f = true ∧ event.alias = f ∧
    sc.funs.findIdx? (·.1 == f) = some event.callerIndex ∧
    (sc.funs[event.callerIndex]?.map Prod.snd) = some event.declaration ∧
    event.contractIndex = (C.funs.findIdx? (·.1 == f)).getD 0 := by
  obtain ⟨entry, inside, entered, coreSt, coreMemo, _, hc, _⟩ :=
    (elabCallRetWithTraceV2_eq_ok_iff C rc f args res resW targets ctor resNew selfFrame
      sc locals final memo finalMemo (result, some event)).mp h
  exact core_event_header_provenance C rc f args res resW targets ctor resNew selfFrame
    sc inside coreSt entered coreMemo result event hc

/-- Actual original-wrapper success supplies an optional event with both input
and header provenance. No event existence or lookup equation is assumed. -/
theorem caller_event_provenance
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C)
    (h : elabCallRetWith C rc f args res resW targets ctor resNew selfFrame sc locals memo =
      .ok ((result, final), finalMemo)) :
    ∃ observed, elabCallRetWithTraceV2 C rc f args res resW targets ctor resNew selfFrame
        sc locals memo = .ok (((result, observed), final), finalMemo) ∧
      ∀ event, observed = some event →
        (event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
          event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
          calleeBody C event.declaration event.«renaming» ctor (selfFrame || sc.selfFrame)
            event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
              .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2)) ∧
        (ctor = false ∧ sc.recs.find? (·.name == f) = none ∧
          isRecursiveC C f = true ∧ event.alias = f ∧
          sc.funs.findIdx? (·.1 == f) = some event.callerIndex ∧
          (sc.funs[event.callerIndex]?.map Prod.snd) = some event.declaration ∧
          event.contractIndex = (C.funs.findIdx? (·.1 == f)).getD 0) := by
  obtain ⟨observed, traced, links⟩ := caller_event_input_links C rc f args res resW
    targets ctor resNew selfFrame sc locals final memo finalMemo result h
  refine ⟨observed, traced, ?_⟩
  intro event he
  exact ⟨links event he, wrapper_event_header_provenance C rc f args res resW targets
    ctor resNew selfFrame sc locals final memo finalMemo result event (he ▸ traced)⟩

/-- Constructor or reused-frame successes cannot emit a newly checked frame.
This says nothing about whether a call succeeds or which error it returns. -/
theorem wrapper_reused_or_constructor_no_event
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (observed : Option (FirstFrameEvent C))
    (h : elabCallRetWithTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, observed), final), finalMemo))
    (branch : ctor = true ∨ sc.recs.find? (·.name == f) ≠ none) :
    observed = none := by
  cases observed with
  | none => rfl
  | some event =>
    obtain ⟨hctor, hframe, _⟩ := wrapper_event_header_provenance C rc f args res resW
      targets ctor resNew selfFrame sc locals final memo finalMemo result event h
    rcases branch with hc | hr
    · simp only [hctor, Bool.false_eq_true] at hc
    · exact False.elim (hr hframe)

/-- A present event occurs in the actual returned recursive call, including
its checked input/output, placement, lazy thunk and conditional instrumentation. -/
theorem core_event_occurrence
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetCoreTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    ReturnedFrame sc rc.elabStmtsP f result event :=
  (core_event_result_provenance C rc f args res resW targets ctor resNew selfFrame
    sc locals final memo finalMemo result event h).2.returned

/-- Memo entry/exit preserves occurrence in the same returned call result. -/
theorem wrapper_event_occurrence
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetWithTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    ReturnedFrame sc rc.elabStmtsP f result event := by
  obtain ⟨entry, inside, entered, coreSt, coreMemo, _, hc, _⟩ :=
    (elabCallRetWithTraceV2_eq_ok_iff C rc f args res resW targets ctor resNew selfFrame
      sc locals final memo finalMemo (result, some event)).mp h
  exact core_event_occurrence C rc f args res resW targets ctor resNew selfFrame
    sc inside coreSt entered coreMemo result event hc

/-- Original callback-parametric success supplies an actual optional trace;
present events certify occurrence in the returned result, without a totality premise. -/
theorem caller_event_occurrence
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C)
    (h : elabCallRetWith C rc f args res resW targets ctor resNew selfFrame sc locals memo =
      .ok ((result, final), finalMemo)) :
    ∃ observed, elabCallRetWithTraceV2 C rc f args res resW targets ctor resNew selfFrame
        sc locals memo = .ok (((result, observed), final), finalMemo) ∧
      ∀ event, observed = some event →
        ReturnedFrame sc rc.elabStmtsP f result event ∧
        (event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
          event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
          calleeBody C event.declaration event.«renaming» ctor (selfFrame || sc.selfFrame)
            event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
              .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2)) ∧
        (ctor = false ∧ sc.recs.find? (·.name == f) = none ∧
          isRecursiveC C f = true ∧ event.alias = f ∧
          sc.funs.findIdx? (·.1 == f) = some event.callerIndex ∧
          (sc.funs[event.callerIndex]?.map Prod.snd) = some event.declaration ∧
          event.contractIndex = (C.funs.findIdx? (·.1 == f)).getD 0) := by
  obtain ⟨observed, traced, provenance⟩ := caller_event_provenance C rc f args res resW
    targets ctor resNew selfFrame sc locals final memo finalMemo result h
  exact ⟨observed, traced, fun event he => ⟨wrapper_event_occurrence C rc f args res resW
    targets ctor resNew selfFrame sc locals final memo finalMemo result event (he ▸ traced),
    provenance event he⟩⟩

/-- The selected first-frame push, assembled from the recorded fields: the
pushed frame has the recorded base depth and below, and the pushed inlined entry
pairs the recorded start counter with the actual after-lowering counter. -/
theorem FirstFramePush.scope {C : Contract} {f : String} {selfFrame : Bool}
    {sc : ElabScope} {event : FirstFrameEvent C}
    (push : FirstFramePush C f selfFrame sc event)
    (base : event.frameInput.depth = recDepth - 1 ∧
      event.frameInput.below = fun _ => Prog.recBase)
    (counter : event.frameInput.afterLowerCounter = event.afterLower.1.2) :
    event.frameInput.scope =
      { sc with
        funs := event.frameInput.funs, top := false, selfFrame := (selfFrame || sc.selfFrame),
        unchecked := false,
        inlined := (event.frameInput.start, event.afterLower.1.2) :: sc.inlined,
        recs := RecFrame.mk f event.parameterNames event.returnNames (recDepth - 1)
          ⟨C, event.frameContext, fun _ => Prog.recBase⟩ ::
          sc.recs } := by
  obtain ⟨ha, hp, hr, _, _, ho, _, hs⟩ := push
  obtain ⟨hd, hb⟩ := base
  unfold RecursiveFrameInput.scope
  rw [ha, hp, hr, ho, hs, hd, hb, counter]

/-- A present fresh event of the callback-parametric core records the frame input
family that was used, its unrolled base, and the exact selected first-frame push. -/
theorem core_event_recorded_frame
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetCoreTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    RecordedReturnedFrame sc rc.elabStmtsP f result event ∧
      FirstFramePush C f selfFrame sc event := by
  obtain ⟨⟨_, _, push⟩, recorded⟩ := core_event_result_provenance C rc f args res resW
    targets ctor resNew selfFrame sc locals final memo finalMemo result event h
  exact ⟨recorded, push⟩

/-- Memo entry/exit preserves the recorded frame family and the selected push. -/
theorem wrapper_event_recorded_frame
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C) (event : FirstFrameEvent C)
    (h : elabCallRetWithTraceV2 C rc f args res resW targets ctor
        resNew selfFrame sc locals memo = .ok (((result, some event), final), finalMemo)) :
    RecordedReturnedFrame sc rc.elabStmtsP f result event ∧
      FirstFramePush C f selfFrame sc event := by
  obtain ⟨entry, inside, entered, coreSt, coreMemo, _, hc, _⟩ :=
    (elabCallRetWithTraceV2_eq_ok_iff C rc f args res resW targets ctor resNew selfFrame
      sc locals final memo finalMemo (result, some event)).mp h
  exact core_event_recorded_frame C rc f args res resW targets ctor resNew selfFrame
    sc inside coreSt entered coreMemo result event hc

/-- Original callback-parametric success supplies the actual optional trace. Each
present event records the frame input family used by the returned lazy thunk,
the depth and below of its unrolled base, and the exact selected first-frame push
(depth, below, function scope and self frame; its inlined entry pairs the recorded
start counter with the actual after-lowering counter). The recorded start counter
is not identified here with any caller counter. An absent event carries nothing. -/
theorem caller_event_recorded_frame
    (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (locals final : ECtx × Nat) (memo finalMemo : CallMemo)
    (result : CallResult C)
    (h : elabCallRetWith C rc f args res resW targets ctor resNew selfFrame sc locals memo =
      .ok ((result, final), finalMemo)) :
    ∃ observed, elabCallRetWithTraceV2 C rc f args res resW targets ctor resNew selfFrame
        sc locals memo = .ok (((result, observed), final), finalMemo) ∧
      ∀ event, observed = some event →
        RecordedReturnedFrame sc rc.elabStmtsP f result event ∧
        FirstFramePush C f selfFrame sc event ∧
        (event.frameInput.depth = recDepth - 1 ∧
          event.frameInput.below = fun _ => Prog.recBase) ∧
        event.frameInput.scope =
          { sc with
            funs := event.frameInput.funs, top := false, selfFrame := (selfFrame || sc.selfFrame),
            unchecked := false,
            inlined := (event.frameInput.start, event.afterLower.1.2) :: sc.inlined,
            recs := RecFrame.mk f event.parameterNames event.returnNames (recDepth - 1)
              ⟨C, event.frameContext, fun _ => Prog.recBase⟩ ::
              sc.recs } := by
  obtain ⟨observed, traced, links⟩ := caller_event_input_links C rc f args res resW
    targets ctor resNew selfFrame sc locals final memo finalMemo result h
  refine ⟨observed, traced, fun event he => ?_⟩
  obtain ⟨recorded, push⟩ := wrapper_event_recorded_frame C rc f args res resW targets
    ctor resNew selfFrame sc locals final memo finalMemo result event (he ▸ traced)
  exact ⟨recorded, push, recorded.base,
    push.scope recorded.base (links event he).2.2.1⟩

end Solidity.Correctness.Lowering.Sim.AssociationV2.Provenance
