import Solidity.Correctness.Lowering.Total.Decode.Callee.Metadata

/-!
# Nested bodies, entered callees, and recorded-frame associations

The additive traversal keeps a lone declaration braced where Source typing
requires it; `decode_frozen` preserves every frozen successful reading.
`decode` reads caller inputs and bare entered bodies. Its ignored recursive
frames and unsupported modifiers, constructor/self entries and overflow scopes
are implementation gaps, not admission exclusions or impossibility results.
`decodeV2` additionally records declaration-derived Source program readings in
request order, retaining the original intrinsic frames and every failed reading.
It does not filter requests or claim thunk fidelity or `Request.Succeeds` coverage.
The parent still owns composition and the production/semantic correspondence.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive

open Source (Syn SCtx STy StmtD ItemsD)

/-- A body or branch from its items: as `unbrace`, but a lone declaration
keeps its block (the only form Solidity accepts there). -/
def brace {k : SCtx} (b : Syn (.list (.item k))) : Syn (.stmt k) :=
  if (unbrace b).isDecl then .blockStmt (.block b) else unbrace b

theorem brace_unbrace {k : SCtx} {b : Syn (.list (.item k))}
    (h : (unbrace b).isDecl = false) : brace b = unbrace b := by
  simp only [brace, h, Bool.false_eq_true, if_false]

section Traversal

variable (T : Tables) (spell : RawExpr → Option (Syn .expr))

mutual
/-- The landed statement traversal (`Tables.WithExpr.stmt`) with `brace`. -/
def stmt (k : SCtx) : RawStmt → Option (Syn (.stmt k))
  | .ite c thn els => do
      let c ← spell c
      let thn ← items k thn
      match els with
      | [] => pure (.ifStmt c (brace thn) .none)
      | e :: els => pure (.ifStmt c (brace thn) (.some (brace (← items k (e :: els)))))
  | .ret none => some (.returnStmt .none)
  | .ret (some e) => (spell e).map fun e => .returnStmt (.some e)
  | .block b => (items k b).map fun b => .blockStmt (.block b)
  | .whileLoop _ c b | .loop _ c b => do
      pure (.whileStmt (← spell c) (brace (← items ⟨true, k.unchecked⟩ b)))
  | .doWhile _ b c => do
      pure (.doWhile (brace (← items ⟨true, k.unchecked⟩ b)) (← spell c))
  | .forLoop _ init c upd b => do
      let init ← Tables.WithExpr.initializer T spell init
      let c ← match c with
        | none => pure .none
        | some c => (spell c).map Syn.some
      pure (.forStmt init c (← Tables.WithExpr.update spell upd)
        (brace (← items ⟨true, k.unchecked⟩ b)))
  | .brk => jump true k
  | .cont => jump false k
  | s => (Tables.WithExpr.simple T spell s).map .simpleStmt
/-- The landed item traversal over `stmt`. -/
def items (k : SCtx) : List RawStmt → Option (Syn (.list (.item k)))
  | [] => some .nil
  | .unchecked b :: rest => do
      pure (.cons (← uncheckedItem k (← items ⟨k.loop, true⟩ b)) (← items k rest))
  | s :: rest => do pure (.cons (.stmtItem (← stmt k s)) (← items k rest))
end

/-- A typed unbraced reading types its items. -/
theorem items_of_unbrace {C : Source.Ctx} {k : SCtx} {L L₁ : List (String × STy)}
    {b : Syn (.list (.item k))} (d : StmtD C L (unbrace b) L₁) :
    ∃ L₂, Nonempty (ItemsD C L b L₂) := by
  cases b with
  | nil => cases d with | block D => exact ⟨_, ⟨D⟩⟩
  | cons i rest =>
    cases i <;> cases rest <;> first
      | exact ⟨_, ⟨.stmt d .nil⟩⟩
      | (cases d with | block D => exact ⟨_, ⟨D⟩⟩)

/-- The body step shared by every loop and branch: a typed landed body is read
the same, given the same reading of its items. -/
theorem brace_frozen {C : Source.Ctx} {k : SCtx} {L L₁ : List (String × STy)}
    {raw : List RawStmt} {b : Syn (.list (.item k))}
    (ih : ∀ {L₂}, ItemsD C L b L₂ → items T spell k raw = some b)
    (hd : (unbrace b).isDecl = false) (d : StmtD C L (unbrace b) L₁) :
    items T spell k raw = some b ∧ brace b = unbrace b := by
  obtain ⟨_, ⟨D⟩⟩ := items_of_unbrace d
  exact ⟨ih D, brace_unbrace hd⟩

mutual
/-- **Agreement of the traversal**: a landed statement spelling that Source
types is the spelling given here. -/
theorem stmt_frozen {C : Source.Ctx} : (k : SCtx) → (s : RawStmt) → {out : Syn (.stmt k)} →
    {L L' : List (String × STy)} → Tables.WithExpr.stmt T spell k s = some out →
    StmtD C L out L' → stmt T spell k s = some out
  | k, .ite c thn [], out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c', hc, thn', ht, rfl⟩ := h
      cases d with
      | ifThen _ hd ds =>
        have hb := brace_frozen T spell (fun D => items_frozen k thn ht D) hd ds
        simp only [stmt, hc, hb.1, hb.2, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  | k, .ite c thn (e :: els), out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c', hc, thn', ht, els', he, rfl⟩ := h
      cases d with
      | ifElse _ hd hd' ds ds' =>
        have hb := brace_frozen T spell (fun D => items_frozen k thn ht D) hd ds
        have hb' := brace_frozen T spell (fun D => items_frozen k (e :: els) he D) hd' ds'
        simp only [stmt, hc, hb.1, hb.2, hb'.1, hb'.2, Option.bind_eq_bind, Option.pure_def,
          Option.bind_some]
  | _, .ret none, _, _, _, h, _ | _, .ret (some _), _, _, _, h, _
  | _, .brk, _, _, _, h, _ | _, .cont, _, _, _, h, _ => by
      simp only [Tables.WithExpr.stmt] at h
      simp only [stmt, h]
  | k, .block b, out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      cases d with
      | block D => simp only [stmt, items_frozen k b hb D, Option.map_some]
  | k, .whileLoop _ c b, out, L, L', h, d | k, .loop _ c b, out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c', hc, b', hb, rfl⟩ := h
      cases d with
      | whileLoop _ hd ds =>
        have hb := brace_frozen T spell (fun D => items_frozen _ b hb D) hd ds
        simp only [stmt, hc, hb.1, hb.2, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  | k, .doWhile _ b c, out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b', hb, c', hc, rfl⟩ := h
      cases d with
      | doWhile hd ds _ =>
        have hb := brace_frozen T spell (fun D => items_frozen _ b hb D) hd ds
        simp only [stmt, hc, hb.1, hb.2, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  | k, .forLoop _ init none upd b, out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨init', hi, c', rfl, upd', hu, b', hb, rfl⟩ := h
      cases d with
      | forLoop _ _ hd ds | forInit _ _ _ hd ds =>
        have hb := brace_frozen T spell (fun D => items_frozen _ b hb D) hd ds
        simp only [stmt, hi, hu, hb.1, hb.2, Option.bind_eq_bind, Option.pure_def,
          Option.bind_some]
  | k, .forLoop _ init (some c) upd b, out, L, L', h, d => by
      simp only [Tables.WithExpr.stmt, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨init', hi, _, ⟨c', hc, rfl⟩, upd', hu, b', hb, rfl⟩ := h
      cases d with
      | forLoop _ _ hd ds | forInit _ _ _ hd ds =>
        have hb := brace_frozen T spell (fun D => items_frozen _ b hb D) hd ds
        simp only [stmt, hi, hc, hu, hb.1, hb.2, Option.bind_eq_bind, Option.pure_def,
          Option.bind_some, Option.map_some]
  | _, (.assign ..), _, _, _, h, _ | _, (.decl ..), _, _, _, h, _
  | _, (.declStorage ..), _, _, _, h, _ | _, (.declMemory ..), _, _, _, h, _
  | _, (.delete ..), _, _, _, h, _ | _, (.opAssign ..), _, _, _, h, _
  | _, (.incDec ..), _, _, _, h, _ | _, (.pushOpAssign ..), _, _, _, h, _
  | _, (.pushIncDec ..), _, _, _, h, _ | _, (.call ..), _, _, _, h, _
  | _, (.assignIncDec ..), _, _, _, h, _ | _, (.assignPush ..), _, _, _, h, _
  | _, (.declStoragePush ..), _, _, _, h, _ | _, (.declPush ..), _, _, _, h, _
  | _, (.require ..), _, _, _, h, _ | _, (.assert ..), _, _, _, h, _
  | _, (.revertMsg ..), _, _, _, h, _ | _, (.requireMsg ..), _, _, _, h, _
  | _, (.revertReason ..), _, _, _, h, _ | _, (.requireReason ..), _, _, _, h, _
  | _, (.revertRaw ..), _, _, _, h, _ | _, (.revertErr ..), _, _, _, h, _
  | _, (.requireErr ..), _, _, _, h, _ | _, (.eval ..), _, _, _, h, _
  | _, (.unchecked ..), _, _, _, h, _ | _, (.checked ..), _, _, _, h, _
  | _, (.tryCall ..), _, _, _, h, _ | _, (.send ..), _, _, _, h, _
  | _, (.tupleDecl ..), _, _, _, h, _ | _, (.tupleAssign ..), _, _, _, h, _
  | _, .revert, _, _, _, h, _ | _, .assumeFalse, _, _, _, h, _ | _, .hole, _, _, _, h, _ => by
      simp only [Tables.WithExpr.stmt] at h
      simp only [stmt, h]
/-- **Agreement of the traversal**, items. -/
theorem items_frozen {C : Source.Ctx} : (k : SCtx) → (b : List RawStmt) →
    {out : Syn (.list (.item k))} → {L L' : List (String × STy)} →
    Tables.WithExpr.items T spell k b = some out → ItemsD C L out L' →
    items T spell k b = some out
  | _, [], _, _, _, h, _ => by
      simp only [Tables.WithExpr.items] at h
      simp only [items, h]
  | ⟨l, u⟩, .unchecked b :: rest, out, L, L', h, d => by
      simp only [Tables.WithExpr.items, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b', hb, it, hit, rest', hr, rfl⟩ := h
      cases u with
      | true => simp only [uncheckedItem, reduceCtorEq] at hit
      | false =>
        simp only [uncheckedItem, Option.some.injEq] at hit
        subst hit
        cases d with
        | unchecked Db Dr =>
          simp only [items, items_frozen _ b hb Db, items_frozen _ rest hr Dr, uncheckedItem,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  | k, (.assign ..) :: rest, out, L, L', h, d | k, (.decl ..) :: rest, out, L, L', h, d
  | k, (.declStorage ..) :: rest, out, L, L', h, d | k, (.declMemory ..) :: rest, out, L, L', h, d
  | k, (.delete ..) :: rest, out, L, L', h, d | k, (.opAssign ..) :: rest, out, L, L', h, d
  | k, (.incDec ..) :: rest, out, L, L', h, d | k, (.pushOpAssign ..) :: rest, out, L, L', h, d
  | k, (.pushIncDec ..) :: rest, out, L, L', h, d | k, (.call ..) :: rest, out, L, L', h, d
  | k, (.assignIncDec ..) :: rest, out, L, L', h, d | k, (.assignPush ..) :: rest, out, L, L', h, d
  | k, (.declStoragePush ..) :: rest, out, L, L', h, d | k, (.declPush ..) :: rest, out, L, L', h, d
  | k, (.require ..) :: rest, out, L, L', h, d | k, (.assert ..) :: rest, out, L, L', h, d
  | k, (.revertMsg ..) :: rest, out, L, L', h, d | k, (.requireMsg ..) :: rest, out, L, L', h, d
  | k, (.revertReason ..) :: rest, out, L, L', h, d | k, (.requireReason ..) :: rest, out, L, L', h, d
  | k, (.revertRaw ..) :: rest, out, L, L', h, d | k, (.revertErr ..) :: rest, out, L, L', h, d
  | k, (.requireErr ..) :: rest, out, L, L', h, d | k, (.eval ..) :: rest, out, L, L', h, d
  | k, (.checked ..) :: rest, out, L, L', h, d | k, (.tryCall ..) :: rest, out, L, L', h, d
  | k, (.send ..) :: rest, out, L, L', h, d | k, (.tupleDecl ..) :: rest, out, L, L', h, d
  | k, (.tupleAssign ..) :: rest, out, L, L', h, d | k, (.ite ..) :: rest, out, L, L', h, d
  | k, (.ret ..) :: rest, out, L, L', h, d | k, (.block ..) :: rest, out, L, L', h, d
  | k, (.whileLoop ..) :: rest, out, L, L', h, d | k, (.forLoop ..) :: rest, out, L, L', h, d
  | k, (.doWhile ..) :: rest, out, L, L', h, d | k, (.loop ..) :: rest, out, L, L', h, d
  | k, .revert :: rest, out, L, L', h, d | k, .assumeFalse :: rest, out, L, L', h, d
  | k, .hole :: rest, out, L, L', h, d | k, .brk :: rest, out, L, L', h, d
  | k, .cont :: rest, out, L, L', h, d => by
      simp only [Tables.WithExpr.items, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨s', hs, rest', hr, rfl⟩ := h
      cases d with
      | stmt ds Dr =>
        simp only [items, stmt_frozen k _ hs ds, items_frozen k rest hr Dr,
          Option.bind_eq_bind, Option.pure_def, Option.bind_some]
end

end Traversal

section Decoders

variable (T : Tables)

/-- `WithExpr.decode` over the brace-aware traversal; all else unchanged. -/
def caller (spell : RawExpr → Option (Syn .expr)) (r : Request) : Option SourceProgram :=
  if plain r then do
    let C ← T.context r
    let L ← T.locals r.input.before.locals.1
    let b ← items T spell .body r.input.raw
    let ⟨L', d⟩ ← Source.ItemsD.infer C L b
    pure ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩
  else none

/-- Current callee support guard. Refused forms remain coverage gaps;
this is not an admission restriction or a representability theorem. -/
def bare (r : Request) (c : CalleeRequest) : Bool :=
  c.declaration.mods.isEmpty && !c.constructor && !c.selfFrame &&
    r.input.scope.overflow.isNone

/-- Entered frame: versioned unit, retained declaration header/signature,
and the request's raw body. -/
def frame (R : CallSpellExt.Registry) (r : Request) (c : CalleeRequest) :
    Option (Source.Env × Source.Frame) := do
  let u ← T.unit r.contract
  let source ← c.declaration.sourceDecl
  let vis ← Callee.ordinaryVisibility source.callable
  let (ps, rs) ← Callee.signature c.declaration
  let b ← items T (Calls.expr T R) .body r.input.raw
  let f ← Source.Frame.mk? u.env (some contractName) ps rs b
    (Source.readsValue (some vis) (Callee.sourceMutability source.mutability)) false
  pure (u.env, f)

/-- The frame's body typed in its own context; unit membership is not shown. -/
def callee (R : CallSpellExt.Registry) (r : Request) (c : CalleeRequest) :
    Option SourceProgram :=
  if bare r c then do
    let (E, f) ← frame T R r c
    let ⟨L', d⟩ ← Source.ItemsD.infer (f.ctx E (some contractName)) f.locals f.body
    pure ⟨E, f.rs, f.inModifier, .body, Source.tysOf f.locals, Source.tysOf L', d.toR⟩
  else none

/-- **The component.** A caller input, or an entered callee body. -/
def decode (R : CallSpellExt.Registry) (r : Request) : Option SourceProgram :=
  match r.callee with
  | none => caller T (Calls.expr T R) r
  | some c => callee T R r c

variable {T}

theorem decode_caller {R : CallSpellExt.Registry} {r : Request} (h : r.callee = none) :
    decode T R r = caller T (Calls.expr T R) r := by
  simp only [decode, h]

/-- The current support guard refuses these inputs. No claim is made that
they cannot succeed or that Source cannot represent them. -/
theorem callee_refused {R : CallSpellExt.Registry} {r : Request} {c : CalleeRequest}
    (h : bare r c = false) : callee T R r c = none := by
  simp only [callee, h, Bool.false_eq_true, if_false]

/-- Recursive frames and inlined ranges are not read, at any unrolling depth. -/
theorem decode_frames (R : CallSpellExt.Registry) (r : Request) (recs : List RecFrame)
    (inlined : List (Nat × Nat)) :
    decode T R { r with input := { r.input with
      scope := { r.input.scope with recs := recs, inlined := inlined } } } = decode T R r := rfl

/-- The current callee reading ignores these call-site fields. Frame-context
agreement remains unproved; this equation is not semantic preservation. -/
theorem decode_site (R : CallSpellExt.Registry) (r : Request) (c : CalleeRequest)
    (names : List (String × String)) (locals : ECtx) (scope : List (Name × FunDecl))
    (start : Nat) (slots : Option (List String)) (u : Bool) :
    callee T R { r with input.returnSlots := slots, input.scope.unchecked := u }
      { c with names := names, locals := locals, scope := scope, start := start } =
      callee T R r c := rfl

/-- Declared names, slot types, raw body, and non-modifier frame flag. -/
theorem frame_faithful {R : CallSpellExt.Registry} {r : Request} {c : CalleeRequest}
    {E : Source.Env} {f : Source.Frame} (h : frame T R r c = some (E, f)) :
    f.names = c.declaration.params.map (fun p => some p.1) ∧
    f.rnames = c.declaration.rets.map (fun p => some p.1) ∧
    Callee.Slots c.declaration.widths c.declaration.params f.ps ∧
    Callee.Slots c.declaration.widths c.declaration.rets f.rs ∧
    items T (Calls.expr T R) .body r.input.raw = some f.body ∧ f.inModifier = false := by
  simp only [frame, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨u, _, source, _, vis, _, ⟨ps, rs⟩, hs, b, hb, f', hf, rfl, rfl⟩ := h
  obtain ⟨g, hg, pn, rn, pts, rts, fb, _, fm⟩ :=
    Callee.signature_frame hs u.env (some contractName) b
      (Source.readsValue (some vis) (Callee.sourceMutability source.mutability)) false
  cases hf.symm.trans hg
  exact ⟨pn, rn, pts, rts, fb ▸ hb, fm⟩

/-- A caller request the landed traversal decodes is decoded the same. -/
theorem caller_frozen {spell : RawExpr → Option (Syn .expr)} {r : Request} {s : SourceProgram}
    (h : WithExpr.decode T spell r = some s) : caller T spell r = some s := by
  unfold WithExpr.decode at h
  split at h
  · rename_i hp
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, hC, L, hL, b, hb, ⟨L', d⟩, hi, hs⟩ := h
    simp only [caller, if_pos hp, hC, hL, items_frozen T spell .body _ hb d, hi,
      Option.bind_eq_bind, Option.bind_some]
    exact hs
  · cases h

/-- **Agreement.** A request the registered-call decoder reads is read the same. -/
theorem decode_calls {R : CallSpellExt.Registry} {r : Request} {s : SourceProgram}
    (h : Calls.decode T R r = some s) : decode T R r = some s := by
  have none : r.callee = none := by
    have g := WithExpr.decode_guard T _ h
    simp only [plain, Bool.and_eq_true, Option.isNone_iff_eq_none] at g
    exact g.1.1.1
  rw [decode_caller none]
  exact caller_frozen h

/-- **Agreement with the frozen decoder.** Every request `Decode.decode`
already decodes is decoded to the same program. -/
theorem decode_frozen {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    decode tables1 [] r = some s :=
  decode_calls (by rw [Calls.decode_empty, decode_tables1]; exact h)

/-- An ordinary declaration-body candidate from the effective function scope.
Constructor/self flags are false; correspondence to the recorded thunk is unproved. -/
def recordedFrame (T : Tables) (R : CallSpellExt.Registry) (r : Request)
    (rf : RecFrame) : Option SourceProgram := do
  let d ← Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)
  callee T R { r with input.raw := d.body } ⟨d, [], false, false, [], [], 0⟩

/-- Structural traversal retains every frame, including unreadable ones.
The original frame retains parameter/return bindings, depth and intrinsic thunk. -/
def recordedFrames (T : Tables) (R : CallSpellExt.Registry) (r : Request) :
    List RecFrame → List (RecFrame × Option SourceProgram)
  | [] => []
  | rf :: rest => (rf, recordedFrame T R r rf) :: recordedFrames T R r rest

theorem recordedFrames_cons (T : Tables) (R : CallSpellExt.Registry) (r : Request)
    (rf : RecFrame) (rest : List RecFrame) :
    recordedFrames T R r (rf :: rest) =
      (rf, recordedFrame T R r rf) :: recordedFrames T R r rest := rfl

/-- No frame is dropped, reordered, rewritten, or made an admission guard. -/
theorem recordedFrames_original (T : Tables) (R : CallSpellExt.Registry) (r : Request)
    (recs : List RecFrame) : (recordedFrames T R r recs).map Prod.fst = recs := by
  induction recs with
  | nil => rfl
  | cons rf rest ih => simp only [recordedFrames, List.map_cons, ih]

/-- Versioned association output; optional readings expose all coverage gaps. -/
def decodeV2 (T : Tables) (R : CallSpellExt.Registry) (r : Request) :
    Option SourceProgram × List (RecFrame × Option SourceProgram) :=
  (decode T R r, recordedFrames T R r r.input.scope.recs)

theorem decodeV2_program (T : Tables) (R : CallSpellExt.Registry) (r : Request) :
    (decodeV2 T R r).1 = decode T R r := rfl

theorem decodeV2_frozen {r : Request} {s : SourceProgram}
    (h : Decode.decode r = some s) : (decodeV2 tables1 [] r).1 = some s :=
  decode_frozen h

end Decoders

/-! The composable version leaves environment, binding and checkedness interpretation
with the parent. Callbacks cannot replace bodies or programs. Declaration selection,
raw traversal, Source inference and preservation of the original frames remain here.
Completeness of the context adapters and semantic correspondence belong to composition. -/
namespace Contextual

abbrev Entry := Source.Ctx × SCtx × List (String × STy)

/-- Executable context readers, with the original call/frame data available. -/
structure Contexts where
  entered : Request → CalleeRequest → Option Entry
  recorded : Request → RecFrame → FunDecl → Option Entry

/-- Read the actual body at the supplied context, including its nested loops. -/
def body (T : Tables) (R : CallSpellExt.Registry) (entry : Entry)
    (raw : List RawStmt) : Option SourceProgram := do
  let (C, k, L) := entry
  let b ← items T (Calls.expr T R) k raw
  let ⟨L', d⟩ ← Source.ItemsD.infer C L b
  pure ⟨C.env, C.rets, C.inModifier, k, Source.tysOf L, Source.tysOf L', d.toR⟩

/-- Entered bodies have no recursion-specific guard on entry mode or metadata. -/
def entered (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (c : CalleeRequest) : Option SourceProgram := do
  body T R (← X.entered r c) r.input.raw

/-- Select the retained declaration in the effective scope, without synthetic flags. -/
def recorded (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (rf : RecFrame) : Option SourceProgram := do
  let d ← Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)
  body T R (← X.recorded r rf d) d.body

/-- Structural traversal preserves even frames whose reading fails. -/
def frames (T : Tables) (R : CallSpellExt.Registry) (X : Contexts) (r : Request) :
    List RecFrame → List (RecFrame × Option SourceProgram)
  | [] => []
  | rf :: rest => (rf, recorded T R X r rf) :: frames T R X r rest

def decode (T : Tables) (R : CallSpellExt.Registry) (X : Contexts) (r : Request) :
    Option SourceProgram × List (RecFrame × Option SourceProgram) :=
  (match r.callee with
   | none => caller T (Calls.expr T R) r
   | some c => entered T R X r c,
   frames T R X r r.input.scope.recs)

theorem entered_body (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (c : CalleeRequest) :
    entered T R X r c = (X.entered r c).bind (fun e => body T R e r.input.raw) := rfl

theorem recorded_body (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (rf : RecFrame) : recorded T R X r rf =
    (Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)).bind
      (fun d => (X.recorded r rf d).bind (fun e => body T R e d.body)) := rfl

theorem frames_cons (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (rf : RecFrame) (rest : List RecFrame) :
    frames T R X r (rf :: rest) = (rf, recorded T R X r rf) :: frames T R X r rest := rfl

theorem frames_original (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (recs : List RecFrame) : (frames T R X r recs).map Prod.fst = recs := by
  induction recs with
  | nil => rfl
  | cons rf rest ih => simp only [frames, List.map_cons, ih]

/-- Frozen successes are preserved independently of both context adapters. -/
theorem decode_frozen (X : Contexts) {r : Request} {s : SourceProgram}
    (h : Decode.decode r = some s) : (decode tables1 [] X r).1 = some s := by
  have hc : Calls.decode tables1 [] r = some s := by
    rw [Calls.decode_empty, decode_tables1]; exact h
  have hn : r.callee = none := by
    have g := WithExpr.decode_guard tables1 _ hc
    simp only [plain, Bool.and_eq_true, Option.isNone_iff_eq_none] at g
    exact g.1.1.1
  simp only [decode, hn]
  exact caller_frozen hc

end Contextual

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive
