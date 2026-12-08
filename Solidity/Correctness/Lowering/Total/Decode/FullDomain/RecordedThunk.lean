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

NOT proved (the goal's request-level correspondence is open):
* No statement quantifies over `rf ∈ r.input.scope.recs` of a succeeding
  request; by `succeeds_with_any_frames` none can hold from `Succeeds` alone.
* Depth and thunk of the traced frame are its input's own fields: that they are
  `recDepth - 1` and `recBase`, that the family in `CheckedFrameThunk` is one
  template indexed by depth and thunk (`unrolled_frame` assumes that shape), and
  the frame's `funs`, `selfFrame` and `start`, are not exported by the trace laws.
* A request inside the frame looks the name up in the frame's function scope
  (`frame_scope_funs`), not the caller's; no law relates the two lookups.
* The installed body is the `calleeBody` lowering under the call's renaming and
  locals; `recordedFrame` reads the raw `d.body` with none. No theorem equates
  the reading with the installed thunk, for any frame kind.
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
holds the unrolling to `n`. Definitional; that the producer's family has this
shape is not derived here. -/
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

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.RecordedThunk
