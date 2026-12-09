import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive
import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive

/-!
# Recorded recursive frames and the frames the elaborator pushes

`recordedFrame` selects a declaration by `Semantics.lookupBy rf.name` and reads
its raw body with constructor and self flags false. This module states what the
published producer trace (`AssociationV2.Provenance`, `AssociationV2.Recursive`)
yields about pushed frames, and what it does not.

Proved:
* Reader equations: `recordedFrame_lookup_none`, `recordedFrame_lookup_some`,
  `recordedFrame_refused` (guard only), `recordedFrame_none_iff`,
  `recordedFrames_kept`.
* `pushed_frame_correspondence` (public `elabCallRet`, under `elabKernelTotal`):
  a call that pushes a frame is not a constructor call, selected its declaration
  by `lookupBy` in the *caller's* function scope, lowered it by `calleeBody`, ran
  the frame on that lowered body, and pushed a frame with the call's name and
  the event's names on the caller's frames.
* `constructor_frame_never_pushed`, `self_frame_lowering`: the flags of pushes.
* `succeeds_with_any_frames`: `Request.Succeeds` does not constrain `recs`.

* `pushed_frame_recorded` (same hypotheses): the pushed base frame is exactly
  `⟨f, params, rets, recDepth - 1, recBase⟩` on the caller's frames with the
  combined self flag; inside the frame `f` looks up as in the contract; any
  request with that function scope and no callee reads a frame named `f` as the
  selected declaration's raw body when the caller and contract lookups agree.
* `recorded_thunk_levels`: the returned call installs the thunk of one input
  family whose base is the recorded run input and whose every member pushes
  `⟨f, params, rets, n, below⟩` with the recorded scope, self flag and body.
* `ScopeInvariant` (function scope a view of the contract's, every frame names a
  contract function): holds at the entry shape (`ScopeInvariant.initial`), is
  preserved by the first frame push of a public call (`pushed_frame_invariant`),
  and repackages into the reading `recordedFrame_of_invariant` (from the view
  half alone): each frame is unread (name not in scope) or read as the contract's
  declaration of its name, a reading that may still be `none`.
* `RecordedRequest`, `FullDomainV2`: the additive v2 input domain carrying the
  invariant (v1 untouched; `FullDomain.v2`, `RecordedRequest.entry`), with the
  request-level `RecordedRequest.frame` over `rf ∈ r.input.scope.recs`.

NOT proved (the goal's request-level correspondence is open):
* That every pipeline request is a `RecordedRequest` is proved only at the entry
  shape and per push; no theorem threads it through the whole elaboration. By `succeeds_with_any_frames`
  nothing about frames holds from `Succeeds` alone. The invariant does not
  cover params, rets, depth or the thunk's program (only its contract), nor
  levels below the base member or pushes nested inside a frame run.
* The unread disjunct is not excluded for member frames: a frame's name is in
  the contract, not necessarily in the filtered function scope (only the pushed
  head is shown to look up).
* `FullDomainV2` has no consumer: `Residual` and its laws still take v1, and a
  callee request reads its callee's scope, which the invariant does not bind.
  `pushed_frame_recorded` takes the request's function-scope equation as a
  premise, excludes `r.callee = some _`, and does not require `rf` to be in the
  request's frames.
* The frame's params and rets are the event's names; they are not related to
  the selected declaration's parameters and returns.
* The tail `sc.recs` (outer frames of a nested push) is not characterised.
* No concrete pushing call is exhibited (the kernel does not evaluate one).
* The declaration is selected in the caller's `sc.funs`; that this lookup of `f`
  agrees with the contract's is derived only under `ScopeInvariant`.
* The installed body is the `calleeBody` lowering under the call's renaming and
  locals; `recordedFrame` reads the raw `d.body` with none. No theorem equates
  the reading with the installed thunk, for any frame kind.
* The frame's `start` counter is not identified with a caller counter.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.RecordedThunk

open Solidity.ElabCallTrace
open Solidity.Correctness.Lowering.Sim.AssociationV2
open Solidity.Correctness.Lowering.Sim.AssociationV2.Provenance

/-! ### Selection and refusal boundary -/

/-- The elaborator's first-index selection is the decoder's lookup. -/
theorem lookup_of_selection (funs : List (Name × FunDecl)) (f : String) (i : Nat) (d : FunDecl)
    (hi : funs.findIdx? (·.1 == f) = some i) (hd : funs[i]?.map Prod.snd = some d) :
    Semantics.lookupBy f funs = some d := by
  induction funs generalizing i with
  | nil => cases hi
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rw [List.findIdx?_cons] at hi
    by_cases hk : k = f
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      simpa only [Semantics.lookupBy, ↓reduceIte, List.getElem?_cons_zero, Option.map_some]
        using hd
    · have hb : (k == f) = false := beq_eq_false_iff_ne.mpr hk
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simp only [Semantics.lookupBy, if_neg (Ne.symm hk)]
      exact ih j hj (by simpa only [List.getElem?_cons_succ] using hd)

variable (T : Tables) (R : CallSpellExt.Registry) (r : Request) (rf : RecFrame)

/-- A frame whose name the effective function scope does not declare is unread. -/
theorem recordedFrame_lookup_none
    (h : Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) = none) :
    recordedFrame T R r rf = none := by
  simp only [recordedFrame, h, Option.bind_eq_bind, Option.bind_none]

/-- A declared frame is read as its declaration's ordinary body: constructor and
self flags false, no renaming, locals or scope. -/
theorem recordedFrame_lookup_some {d : FunDecl}
    (h : Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) = some d) :
    recordedFrame T R r rf =
      callee T R { r with input.raw := d.body } ⟨d, [], false, false, [], [], 0⟩ := by
  simp only [recordedFrame, h, Option.bind_eq_bind, Option.bind_some]

/-- The callee reader's guard refuses modified declarations and overflow scopes. -/
theorem recordedFrame_refused {d : FunDecl}
    (h : Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) = some d)
    (hb : d.mods.isEmpty = false ∨ r.input.scope.overflow.isNone = false) :
    recordedFrame T R r rf = none := by
  rw [recordedFrame_lookup_some T R r rf h]
  apply callee_refused
  rcases hb with hb | hb <;> simp only [bare, hb, Bool.false_and, Bool.and_false]

/-- Unfolding: unread exactly when the lookup fails or the callee reader returns
`none` (its guard, frame or inference; not decomposed here). -/
theorem recordedFrame_none_iff :
    recordedFrame T R r rf = none ↔
      ∀ d, Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) =
        some d → callee T R { r with input.raw := d.body } ⟨d, [], false, false, [], [], 0⟩ =
          none := by
  cases h : Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs) with
  | none => simp only [recordedFrame_lookup_none T R r rf h, reduceCtorEq, false_imp_iff,
      implies_true]
  | some d => simp only [recordedFrame_lookup_some T R r rf h, Option.some.injEq, forall_eq']

/-- A refused frame is kept, unchanged, beside its absent reading. -/
theorem recordedFrames_kept {recs : List RecFrame} (hm : rf ∈ recs)
    (h : recordedFrame T R r rf = none) : (rf, none) ∈ recordedFrames T R r recs := by
  induction recs with
  | nil => cases hm
  | cons x rest ih =>
    rw [recordedFrames_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hm)

/-- The synthetic request's success is the ordinary lowering of the declaration. -/
theorem recorded_success_iff (d : FunDecl) (o : ProductionOutput) :
    ({ r with input.raw := d.body, callee := some ⟨d, [], false, false, [], [], 0⟩ } :
      Request).success o ↔
      SuccessfulCalleeBodyRun r.input.names r.contract d [] false false [] r.input.scope
        r.input.before o := by
  simp only [Request.success, true_and]

/-! ### The pushed frame -/

variable {C : Contract} {F : Ctx}

/-- The frame a recursive-frame run pushes, on the caller's frames. -/
theorem scope_recs (input : RecursiveFrameInput C F) :
    input.scope.recs = ⟨input.alias, input.params, input.rets, input.depth,
      ⟨C, F, input.below⟩⟩ :: input.outer.recs := rfl

/-- Depth and thunk in a family of the shape `{ t with depth := n, below := bt }`:
level `n + 1` of its lazy thunk is the frame run at depth `n`, whose pushed frame
holds the unrolling to `n`. Definitional; the producer's family has this
shape by `recorded_thunk_levels`. -/
theorem unrolled_frame [FreshNames] (stmt : List RawStmt → ElabM (SProg C))
    (t : RecursiveFrameInput C F) :
    let input := fun n bt => ({ t with depth := n, below := bt } : RecursiveFrameInput C F)
    let step := fun n bt =>
      match (runRecursiveFrame stmt (input n bt)).map RecursiveFrameOutput.erase with
      | .ok (Q, _) => Q
      | .error _ => .cons (.assert (.simple (.bool false))) .nil
    recursiveFrameThunk stmt input () = recUnroll Prog.recBase step recDepth ∧
    ∀ n, recUnroll Prog.recBase step (n + 1) =
        step n (fun _ => recUnroll Prog.recBase step n) ∧
      (input n (fun _ => recUnroll Prog.recBase step n)).scope.recs =
        ⟨t.alias, t.params, t.rets, n, ⟨C, F, fun _ => recUnroll Prog.recBase step n⟩⟩ ::
          t.outer.recs ∧
      (input n (fun _ => recUnroll Prog.recBase step n)).raw = t.raw :=
  ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem ofFrame_links [FreshNames] (stmt : List RawStmt → ElabM (SProg C))
    (event : FirstFrameEvent C) (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (ls : ElabScope) (b a : MutableState) (input : RecursiveFrameInput C F)
    (output : RecursiveFrameOutput C F)
    (he : event = FirstFrameEvent.ofFrame d i j ρ ls b a input output)
    (hr : runRecursiveFrame stmt input = .ok output) :
    runRecursiveFrame stmt event.frameInput = .ok event.frameOutput ∧
    event.frameInput.raw = event.loweredRaw ∧ event.frameInput.locals = event.calleeLocals ∧
    event.frameInput.alias = event.alias ∧ event.frameInput.params = event.parameterNames ∧
    event.frameInput.rets = event.returnNames := by
  subst he
  exact ⟨hr, rfl, rfl, rfl, rfl, rfl⟩

/-- **At the push.** A successful public call that pushes a frame is not a
constructor call, selected its declaration by `lookupBy` in the caller's function
scope `sc.funs`, lowered that declaration by the actual `calleeBody` (self flag as
called), ran the frame on that lowered body, and pushed the call's name and the
event's names on the caller's frames. Depth and thunk are the input's own
fields here; the lookup is not the one a request inside the frame performs. -/
theorem pushed_frame_correspondence (hk : Solidity.Goals.elabKernelTotal) (C : Contract)
    [FreshNames] (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C)
    (h : elabCallRet C f args res w targets ctor fresh self sc st memo =
      .ok ((out, finalSt), finalMemo)) :
    ∃ observed, elabCallRetWithTraceV2 C (elabRec C ()) f args res w targets ctor fresh self
        sc st memo = .ok (((out, observed), finalSt), finalMemo) ∧
      ∀ event, observed = some event →
        ctor = false ∧ sc.recs.find? (·.name == f) = none ∧ isRecursiveC C f = true ∧
        Semantics.lookupBy f sc.funs = some event.declaration ∧
        calleeBody C event.declaration event.«renaming» false (self || sc.selfFrame)
          event.calleeLocals sc event.beforeLower.1 event.beforeLower.2 =
            .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) ∧
        runRecursiveFrame (elabRec C ()).elabStmtsP event.frameInput = .ok event.frameOutput ∧
        event.frameInput.raw = event.loweredRaw ∧
        event.frameInput.locals = event.calleeLocals ∧
        event.frameInput.scope.recs = ⟨f, event.parameterNames, event.returnNames,
          event.frameInput.depth, ⟨C, event.frameContext, event.frameInput.below⟩⟩ :: sc.recs ∧
        ReturnedFrame sc (elabRec C ()).elabStmtsP f out event := by
  rw [Recursive.public_call_eq hk] at h
  obtain ⟨observed, traced, facts⟩ := caller_event_occurrence C (elabRec C ()) f args res w
    targets ctor fresh self sc st finalSt memo finalMemo out h
  refine ⟨observed, traced, fun event he => ?_⟩
  obtain ⟨returned, ⟨hs, ho, _, hl⟩, hc, hn, hrec, ha, hi, hd, _⟩ := facts event he
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, ⟨input, output, hr, _, hev, _⟩, _⟩, _, _⟩ := id returned
  obtain ⟨run, raw, locals, alias, params, rets⟩ :=
    ofFrame_links _ event _ _ _ _ _ _ _ _ output hev hr
  subst hc
  refine ⟨rfl, hn, hrec, lookup_of_selection _ _ _ _ hi hd, ?_, run, raw, locals, ?_, returned⟩
  · simpa only [hs] using hl
  · rw [scope_recs, alias, params, rets, ha, ho, hs]

/-! ### Frame kinds and obstructions -/

/-- **Constructor frames.** A constructor call emits no pushed-frame event. -/
theorem constructor_frame_never_pushed (C : Contract) [FreshNames] (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (targets fresh self : Bool)
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo) (out : CallResult C)
    (observed : Option (FirstFrameEvent C))
    (h : elabCallRetWithTraceV2 C rc f args res w targets true fresh self sc st memo =
      .ok (((out, observed), finalSt), finalMemo)) : observed = none :=
  wrapper_reused_or_constructor_no_event C rc f args res w targets true fresh self sc st finalSt
    memo finalMemo out observed h (.inl rfl)

/-- **Self frames.** A frame pushed by a self call, or inside a self frame, was
lowered by `calleeBody … (selfFrame := true)`; the recorded request
(`recorded_success_iff`) denotes the lowering at `false`. That the two lowerings
differ is not shown. -/
theorem self_frame_lowering (C : Contract) [FreshNames] (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C) (event : FirstFrameEvent C)
    (traced : elabCallRetWithTraceV2 C rc f args res w targets ctor fresh self
      sc st memo = .ok (((out, some event), finalSt), finalMemo))
    (hself : (self || sc.selfFrame) = true) :
    calleeBody C event.declaration event.«renaming» false true event.calleeLocals sc
      event.beforeLower.1 event.beforeLower.2 =
        .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨hs, _, _, hl⟩ := wrapper_event_input_links C rc f args res w targets ctor fresh self
    sc st finalSt memo finalMemo out event traced
  obtain ⟨hc, _⟩ := wrapper_event_header_provenance C rc f args res w targets ctor fresh self
    sc st finalSt memo finalMemo out event traced
  simpa only [hs, hc, hself] using hl

/-- **Obstruction.** The empty request succeeds under any recorded frames and
function scope, so no property of a frame follows from `Request.Succeeds` alone. -/
theorem succeeds_with_any_frames (C : Contract) (names : FreshNames) (recs : List RecFrame)
    (funs : List (Name × FunDecl)) :
    (⟨C, ⟨names, none, [], { funs := funs, recs := recs }, ⟨([], 0), {}⟩⟩, none⟩ :
      Request).Succeeds := by
  refine ⟨⟨[], ⟨([], 0), {}⟩⟩, ⟨([], 0), {}⟩, [], ⟨[], .nil⟩, ?_, ?_, rfl⟩
  · change (((lowerLoops none []).run _).run _).run _ = _
    unfold lowerLoops
    rw [lowerList.eq_def]
    rfl
  · change (((elabStmtsP _ []).run _).run _).run _ = _
    rw [elabStmtsP_nil]
    rfl

/-- A request inside the frame looks names up in the frame's own function scope,
a field separate from the caller scope in which the declaration was selected. -/
theorem frame_scope_funs (input : RecursiveFrameInput C F) :
    input.scope.funs = input.funs := rfl

/-! ### The recorded base frame and every unrolled level -/

private theorem lookup_filter (f : String) (P : String → Bool) (hP : P f = true)
    (l : List (Name × FunDecl)) :
    Semantics.lookupBy f (l.filter fun e => P e.1) = Semantics.lookupBy f l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : f = k
    · subst hk
      simp only [List.filter_cons, hP, ↓reduceIte, Semantics.lookupBy]
    · by_cases hq : P k = true
      · simp only [List.filter_cons, hq, ↓reduceIte, Semantics.lookupBy, if_neg hk, ih]
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Semantics.lookupBy,
          if_neg hk, ih]

/-- Keeping a prefix and filtering the rest by a predicate that holds of `f`
does not change the lookup of `f`. -/
theorem lookup_take_filter (f : String) (P : String → Bool) (hP : P f = true)
    (l : List (Name × FunDecl)) (i : Nat) :
    Semantics.lookupBy f (l.take i ++ (l.drop i).filter fun e => P e.1) =
      Semantics.lookupBy f l := by
  induction l generalizing i with
  | nil => simp only [List.take_nil, List.drop_nil, List.filter_nil, List.append_nil]
  | cons p rest ih =>
    cases i with
    | zero => simpa only [List.take_zero, List.drop_zero, List.nil_append] using
        lookup_filter f P hP (p :: rest)
    | succ i =>
      obtain ⟨k, v⟩ := p
      by_cases hk : f = k
      · simp only [List.take_succ_cons, List.cons_append, Semantics.lookupBy, if_pos hk]
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          Semantics.lookupBy, if_neg hk, ih i]

private theorem family_levels (event : FirstFrameEvent C) (d : FunDecl) (i j : Nat)
    (ρ : List (String × String)) (ls : ElabScope) (b a : MutableState)
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (base : RecursiveFrameInput C F) (output : RecursiveFrameOutput C F)
    (he : event = FirstFrameEvent.ofFrame d i j ρ ls b a base output)
    (hf : ∀ n below, input n below = { base with depth := n, below := below }) :
    ∀ n below, (input n below).scope.recs = ⟨event.frameInput.alias, event.frameInput.params,
        event.frameInput.rets, n, ⟨C, F, below⟩⟩ :: event.frameInput.outer.recs ∧
      (input n below).scope.funs = event.frameInput.funs ∧
      (input n below).scope.selfFrame = event.frameInput.selfFrame ∧
      (input n below).raw = event.frameInput.raw := by
  subst he
  intro n below
  rw [hf]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Every member of the installed family.** The returned call installs the
lazy thunk of one frame input family whose base member is the recorded, run
frame input; every member `input n below` pushes `⟨f, params, rets, n, below⟩`
on the caller's frames with the recorded function scope, self flag and lowered
body. The thunk's levels are members by `unrolled_frame` (not composed here). -/
theorem recorded_thunk_levels [FreshNames] {sc : ElabScope}
    {stmt : List RawStmt → ElabM (SProg C)} {f : String} {self : Bool}
    {out : CallResult C} {event : FirstFrameEvent C}
    (h : RecordedReturnedFrame sc stmt f out event) (push : FirstFramePush C f self sc event) :
    ∃ (Γ : NCtx) (ps slots o : Ctx) (args : Args C Γ.ctx ps) (ret : CallRet Γ.ctx slots o)
      (input : Nat → (Unit → Prog C (slots ++ ps) (slots ++ ps)) →
        RecursiveFrameInput C (slots ++ ps)) (output : RecursiveFrameOutput C (slots ++ ps))
      (mret : Option (RefTy × Var × Bool)) (mrets : List (Var × LocalTy)) (call : SStmt C),
      out = ([if sc.retainFailureData && sc.top then
          { call with s := call.s.withPanics } else call],
        mret.map (fun (R, r, storage) => (Γ, R, r, storage)), mrets) ∧
      call = .of Γ (.callRec f recDepth args ret (recursiveFrameThunk stmt input)) ∧
      runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
      event = FirstFrameEvent.ofFrame event.declaration event.callerIndex event.contractIndex
        event.«renaming» event.loweringScope event.beforeLower event.afterLower
        (input (recDepth - 1) (fun _ => Prog.recBase)) output ∧
      ∀ n below, (input n below).scope.recs = ⟨f, event.parameterNames, event.returnNames, n,
          ⟨C, slots ++ ps, below⟩⟩ :: sc.recs ∧
        (input n below).scope.funs = event.frameInput.funs ∧
        (input n below).scope.selfFrame = (self || sc.selfFrame) ∧
        (input n below).raw = event.loweredRaw := by
  obtain ⟨Γ, ps, args, mret, mrets, call, ⟨slots, o, ret, thunk, ⟨input, output, hrun, _, he, ht,
    hf⟩, hc⟩, _, hout⟩ := h
  obtain ⟨ha, hp, hr, hraw, _, ho, _, hs⟩ := push
  refine ⟨Γ, ps, slots, o, args, ret, input, output, mret, mrets, call, hout, ht ▸ hc, hrun, he,
    fun n below => ?_⟩
  have levels := family_levels event _ _ _ _ _ _ _ input _ output he hf n below
  rwa [ha, hp, hr, ho, hs, hraw] at levels

/-- **The recorded base frame.** A successful public call that pushes a frame
pushed exactly `⟨f, params, rets, recDepth - 1, recBase⟩` on the caller's frames,
with the combined self flag; the declaration was selected in the caller's
function scope, while inside the frame `f` looks up as in the contract. Last
clause, a name-only reader fact: any request with the frame's function scope and
no callee reads any frame named `f` as the selected declaration's raw body
(a reading that may still be `none`) when the caller and contract lookups of `f`
agree; no law here provides that agreement. -/
theorem pushed_frame_recorded (hk : Solidity.Goals.elabKernelTotal) (C : Contract)
    [FreshNames] (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C)
    (h : elabCallRet C f args res w targets ctor fresh self sc st memo =
      .ok ((out, finalSt), finalMemo)) :
    ∃ observed, elabCallRetWithTraceV2 C (elabRec C ()) f args res w targets ctor fresh self
        sc st memo = .ok (((out, observed), finalSt), finalMemo) ∧
      ∀ event, observed = some event →
        event.frameInput.scope.recs = ⟨f, event.parameterNames, event.returnNames,
          recDepth - 1, ⟨C, event.frameContext, fun _ => Prog.recBase⟩⟩ :: sc.recs ∧
        event.frameInput.scope.selfFrame = (self || sc.selfFrame) ∧
        Semantics.lookupBy f sc.funs = some event.declaration ∧
        Semantics.lookupBy f event.frameInput.scope.funs = Semantics.lookupBy f C.funs ∧
        RecordedReturnedFrame sc (elabRec C ()).elabStmtsP f out event ∧
        FirstFramePush C f self sc event ∧
        ∀ (T : Tables) (R : CallSpellExt.Registry) (r : Request) (rf : RecFrame),
          r.callee = none → r.input.scope.funs = event.frameInput.scope.funs → rf.name = f →
          Semantics.lookupBy f sc.funs = Semantics.lookupBy f C.funs →
          recordedFrame T R r rf = callee T R { r with input.raw := event.declaration.body }
            ⟨event.declaration, [], false, false, [], [], 0⟩ := by
  rw [Recursive.public_call_eq hk] at h
  obtain ⟨observed, traced, facts⟩ := caller_event_recorded_frame C (elabRec C ()) f args res w
    targets ctor fresh self sc st finalSt memo finalMemo out h
  refine ⟨observed, traced, fun event he => ?_⟩
  obtain ⟨recorded, push, _, hscope⟩ := facts event he
  obtain ⟨_, _, hrec, _, hi, hd, hj⟩ := wrapper_event_header_provenance C (elabRec C ()) f args
    res w targets ctor fresh self sc st finalSt memo finalMemo out event (he ▸ traced)
  have hsel := lookup_of_selection _ _ _ _ hi hd
  have hP : (recPartnersC C f).contains f = true := by
    simp only [isRecursiveC, List.contains_eq_mem, decide_eq_true_eq] at hrec
    simp only [recPartnersC, List.contains_eq_mem, List.mem_filter, decide_eq_true_eq, hrec,
      and_self]
  have hfuns : Semantics.lookupBy f event.frameInput.scope.funs = Semantics.lookupBy f C.funs := by
    rw [frame_scope_funs, push.2.2.2.2.2.2.1]
    exact lookup_take_filter f (fun g => (recPartnersC C f).contains g) hP _ _
  refine ⟨congrArg ElabScope.recs hscope, congrArg ElabScope.selfFrame hscope, hsel, hfuns,
    recorded, push, fun T R r rf hcal hrf hname hagree => ?_⟩
  apply recordedFrame_lookup_some
  rw [hcal, hname]
  change Semantics.lookupBy f r.input.scope.funs = _
  rw [hrf, hfuns, ← hagree, hsel]

/-! ### The scope invariant (candidate field of the enriched input domain)

`ScopeInvariant` is the recs well-formedness a request-level statement needs:
the function scope is a view of the contract's functions, and every frame names
a contract function. It holds initially, every push preserves it, and under it
every frame of a request is unread or read as the contract's declaration. -/

/-- `funs` only ever answers as the contract does. -/
def FunsView (C : Contract) (funs : List (Name × FunDecl)) : Prop :=
  ∀ g d, Semantics.lookupBy g funs = some d → Semantics.lookupBy g C.funs = some d

/-- The frame names a function of `C` and its thunk is over `C`. -/
def FrameDeclared (C : Contract) (rf : RecFrame) : Prop :=
  (∃ d, Semantics.lookupBy rf.name C.funs = some d) ∧ rf.below.ctr = C

/-- Recs well-formedness of an elaboration scope against its contract. -/
def ScopeInvariant (C : Contract) (sc : ElabScope) : Prop :=
  FunsView C sc.funs ∧ ∀ rf ∈ sc.recs, FrameDeclared C rf

private theorem lookup_filter_eq (g : String) (P : String → Bool) (l : List (Name × FunDecl)) :
    Semantics.lookupBy g (l.filter fun e => P e.1) =
      if P g = true then Semantics.lookupBy g l else none := by
  induction l with
  | nil => simp only [List.filter_nil, Semantics.lookupBy, ite_self]
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : g = k
    · subst hk
      by_cases hq : P g = true
      · simp only [List.filter_cons, hq, ↓reduceIte, Semantics.lookupBy]
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, ih]
    · by_cases hq : P k = true
      · simp only [List.filter_cons, hq, ↓reduceIte, Semantics.lookupBy, if_neg hk, ih]
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Semantics.lookupBy,
          if_neg hk, ih]

/-- A kept prefix followed by any name-filter of the rest is a view. -/
theorem view_take_filter (P : String → Bool) (l : List (Name × FunDecl)) (i : Nat) (g : String)
    (d : FunDecl)
    (h : Semantics.lookupBy g (l.take i ++ (l.drop i).filter fun e => P e.1) = some d) :
    Semantics.lookupBy g l = some d := by
  induction l generalizing i with
  | nil => simpa only [List.take_nil, List.drop_nil, List.filter_nil, List.append_nil] using h
  | cons p rest ih =>
    cases i with
    | zero =>
      rw [List.take_zero, List.drop_zero, List.nil_append, lookup_filter_eq] at h
      split at h
      · exact h
      · cases h
    | succ i =>
      obtain ⟨k, v⟩ := p
      by_cases hk : g = k
      · simpa only [List.take_succ_cons, List.cons_append, Semantics.lookupBy, if_pos hk] using h
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          Semantics.lookupBy, if_neg hk] at h ⊢
        exact ih i h

/-- The pipeline's entry scope shape satisfies the invariant. -/
theorem ScopeInvariant.initial (C : Contract) (sc : ElabScope) (hf : sc.funs = C.funs)
    (hr : sc.recs = []) : ScopeInvariant C sc := by
  refine ⟨fun g d h => hf ▸ h, fun rf hm => ?_⟩
  rw [hr] at hm
  cases hm

/-- **The first frame push preserves the invariant.** The frame scope of a pushing public
call satisfies it whenever the caller's scope does, and the selected declaration
is then the contract's declaration of `f`. -/
theorem pushed_frame_invariant (hk : Solidity.Goals.elabKernelTotal) (C : Contract)
    [FreshNames] (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C)
    (h : elabCallRet C f args res w targets ctor fresh self sc st memo =
      .ok ((out, finalSt), finalMemo)) (inv : ScopeInvariant C sc) :
    ∃ observed, elabCallRetWithTraceV2 C (elabRec C ()) f args res w targets ctor fresh self
        sc st memo = .ok (((out, observed), finalSt), finalMemo) ∧
      ∀ event, observed = some event →
        Semantics.lookupBy f C.funs = some event.declaration ∧
        Semantics.lookupBy f event.frameInput.scope.funs = some event.declaration ∧
        ScopeInvariant C event.frameInput.scope := by
  obtain ⟨observed, traced, facts⟩ := pushed_frame_recorded hk C f args res w targets ctor
    fresh self sc st finalSt memo finalMemo out h
  refine ⟨observed, traced, fun event he => ?_⟩
  obtain ⟨hrecs, _, hsel, hfuns, _, push, _⟩ := facts event he
  have hd := inv.1 f _ hsel
  refine ⟨hd, hfuns.trans hd, fun g d hg => ?_, fun rf hm => ?_⟩
  · rw [frame_scope_funs, push.2.2.2.2.2.2.1] at hg
    exact view_take_filter (fun n => (recPartnersC C f).contains n) _ _ g d hg
  · rw [hrecs] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨⟨_, hd⟩, rfl⟩
    · exact inv.2 rf hm

/-- **Request level, under the invariant.** In a request over `C` whose scope
satisfies the invariant and that has no callee, every frame is either unread
because its name is not in the function scope, or read as the raw body of the
contract's declaration of its name (a reading that may still be `none`). -/
theorem recordedFrame_of_invariant (hc : r.callee = none)
    (inv : ScopeInvariant r.contract r.input.scope) :
    Semantics.lookupBy rf.name r.input.scope.funs = none ∧ recordedFrame T R r rf = none ∨
      ∃ d, Semantics.lookupBy rf.name r.contract.funs = some d ∧
        recordedFrame T R r rf =
          callee T R { r with input.raw := d.body } ⟨d, [], false, false, [], [], 0⟩ := by
  have hs : (r.callee.map (·.scope) |>.getD r.input.scope.funs) = r.input.scope.funs := by
    rw [hc]; rfl
  cases hl : Semantics.lookupBy rf.name r.input.scope.funs with
  | none => exact .inl ⟨rfl, recordedFrame_lookup_none T R r rf (by rw [hs]; exact hl)⟩
  | some d => exact .inr ⟨d, inv.1 _ _ hl, recordedFrame_lookup_some T R r rf (by rw [hs]; exact hl)⟩

/-! ### The enriched input domain, version 2

Additive, next to the unchanged `Request.Succeeds` and `FullDomain`: the v2
domain carries `ScopeInvariant` as a field. -/

/-- A v2 input: the whole pipeline succeeds and the scope's frames are well
formed against the request's contract. -/
structure RecordedRequest (r : Request) : Prop where
  succeeds : r.Succeeds
  invariant : ScopeInvariant r.contract r.input.scope

/-- `FullDomain` restricted to v2 inputs. -/
def FullDomainV2 (b : SemanticBoundary) : Prop :=
  ∀ r, RecordedRequest r → b.reference.entry r

/-- The v1 domain statement gives the v2 one. -/
theorem FullDomain.v2 {b : SemanticBoundary} (h : FullDomain b) : FullDomainV2 b :=
  fun r v => h r v.succeeds

/-- A succeeding request at the entry scope shape is a v2 input. -/
theorem RecordedRequest.entry {r : Request} (h : r.Succeeds)
    (hf : r.input.scope.funs = r.contract.funs) (hr : r.input.scope.recs = []) :
    RecordedRequest r :=
  ⟨h, ScopeInvariant.initial _ _ hf hr⟩

/-- **Request level, v2.** Every recursive frame of a v2 input without a callee
names a contract function (the invariant's field), and is unread (name not in
the function scope) or read as the raw body of the contract's declaration of its
name, a reading that may still be `none`. -/
theorem RecordedRequest.frame {r : Request} (v : RecordedRequest r) (hc : r.callee = none)
    {rf : RecFrame} (hm : rf ∈ r.input.scope.recs) :
    FrameDeclared r.contract rf ∧
      (Semantics.lookupBy rf.name r.input.scope.funs = none ∧ recordedFrame T R r rf = none ∨
        ∃ d, Semantics.lookupBy rf.name r.contract.funs = some d ∧
          recordedFrame T R r rf =
            callee T R { r with input.raw := d.body } ⟨d, [], false, false, [], [], 0⟩) :=
  ⟨v.invariant.2 rf hm, recordedFrame_of_invariant T R r rf hc v.invariant⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.RecordedThunk
