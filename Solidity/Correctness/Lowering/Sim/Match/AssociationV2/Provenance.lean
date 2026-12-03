import Solidity.Correctness.Lowering.Total.Pipeline.Allocation
import Solidity.Syntax.Elab.CallFrameProducerV2

/-! State and provenance laws for `Solidity.Goals.loweringBySimulation`.
These are generic computation laws, independent of the traced caller integration
and kernel totality. Supplied event snapshots are not execution certificates.
Logical body caching is inert; compiled-cache validation and final assembly
remain obligations of the original P3 owner. In particular, caller occurrence
must supply the declaration/index lookup equations and the links
`event.frameInput.outer = event.loweringScope` and
`event.frameInput.afterLowerCounter = event.afterLower.1.2`.
The observed-segment laws below derive these links from computations, not record
fields alone; occurrence in the complete public producer remains separate. -/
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

end Solidity.Correctness.Lowering.Sim.AssociationV2.Provenance
