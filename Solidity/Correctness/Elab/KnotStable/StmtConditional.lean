import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.StmtClosureCongruence
import Solidity.Correctness.Elab.KnotEdges
import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Correctness.Elab.AbiDecodeCongruence

/-! Cut transport for the actual outputs of statement preprocessing.
These lemmas do not assert stability or discharge a concrete ranking function.
In particular, no decrease is requested for the arbitrary statements admitted
by `StmtPSite.hoistStmt` or `StmtPSite.decode`. -/
namespace Solidity.ElabAgree.StmtConditional

open Semantics ElabV2

variable (C : Contract) [FreshNames]
/-- The four production target refusals, before any preprocessing callback. -/
inductive LiteralTarget : RawStmt → Prop where
  | assign (as : List RawExpr) (r : RawExpr) :
      LiteralTarget (.assign (.call "#array" as) r)
  | opAssign (op : BinOp) (as : List RawExpr) (r : RawExpr) :
      LiteralTarget (.opAssign op (.call "#array" as) r)
  | incDec (op : IncDec) (as : List RawExpr) :
      LiteralTarget (.incDec op (.call "#array" as))
  | delete (as : List RawExpr) : LiteralTarget (.delete (.call "#array" as))

/-- The actual statement entry refuses literal targets identically for every
knot and every complete initial state; no callback decrease is needed. -/
theorem literalTarget_refusal (k : Knot Call (Call.Res C)) (s : RawStmt)
    (target : LiteralTarget s) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.stmt s) sc st memo =
      .error "an inline array literal is not an assignment or delete target" := by
  cases target <;> rfl

omit [FreshNames] in
/-- Compose at the actual prefix's returned state, retaining its success equation.
Errors and both final state layers are included in the run equality. -/
theorem bind_agree_at {β γ : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x y : ElabM β) (f g : β → ElabM γ)
    (prefixRun : x sc st memo = y sc st memo)
    (continuation : ∀ a mid mm, x sc st memo = .ok ((a, mid), mm) →
      f a sc mid mm = g a sc mid mm) :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((a, mid), mm) ← x sc st memo; f a sc mid mm) =
    (do let ((a, mid), mm) ← y sc st memo; g a sc mid mm)
  rw [← prefixRun]
  cases run : x sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨a, mid⟩, mm⟩
    exact continuation a mid mm run

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [FreshNames] in
/-- A named strict decrease at a knot callback removes its cut, at every
complete initial elaboration state, including the call memo. -/
theorem callback_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (i : Call) (sc : ElabScope)
    (callbackDecrease : WellFoundedRelation.rel (μ i sc) a) :
    Agree sc (k i) (cut μ a k i) := by
  intro st memo
  simp only [cut, if_pos callbackDecrease]
  rfl

/-- A produced block uses the statement callback only at its members. The
existing traversal proof preserves ordering, refusals and both final states. -/
theorem block_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (ss : List RawStmt)
    (statementDecrease : ∀ t ∈ ss, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc ((callBodyRec C k).elabStmtsP ss)
      ((callBodyRec C (cut μ a k)).elabStmtsP ss) := by
  apply elabStmtsPWith_agree
  intro t ht
  exact callback_cut_agree C μ a k (.stmt t) sc (statementDecrease t ht)

/-- Slice-opening decreases refer to the prelude actually returned after
fresh-name allocation and opening, rather than an arbitrary list. An opening
failure requires no decrease and is preserved verbatim. -/
theorem slicePrefix_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (view : RawExpr)
    (slicePreludeDecrease : ∀ out, Out sc (sliceDecodeOpen view) out →
      ∀ t ∈ out.2, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc (sliceDecodePrefix C (callBodyRec C k) view)
      (sliceDecodePrefix C (callBodyRec C (cut μ a k)) view) := by
  apply sliceDecodePrefix_agree
  intro out opened
  exact block_cut_agree C μ a k sc out.2 (slicePreludeDecrease out opened)

/-- The selected unchecked-push arm uses only its successfully produced
payload. `uncheckedPushList_bind` identifies this bind with the production
arm, including the storage-array and numeric guards and fresh capture. -/
theorem uncheckedPush_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (op : BinOp) (b r : RawExpr)
    (pushPayloadDecrease : ∀ ss, Out sc (uncheckedPushList C op b r) ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc
      (uncheckedPushList C op b r >>= (callBodyRec C k).elabStmtsP)
      (uncheckedPushList C op b r >>= (callBodyRec C (cut μ a k)).elabStmtsP) := by
  apply agree_bind (agree_refl _ _)
  intro ss produced
  exact block_cut_agree C μ a k sc ss (pushPayloadDecrease ss produced)

/-- Lowering contributes the actual returned block, including its generated
control flow. A refusal of lowering is the same before consulting the knot. -/
theorem loweredLoop_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (s : RawStmt)
    (loweredStatementDecrease : ∀ ss, Out sc (lowerLoops none [s]) ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc
      (lowerLoops none [s] >>= (callBodyRec C k).elabStmtsP)
      (lowerLoops none [s] >>= (callBodyRec C (cut μ a k)).elabStmtsP) := by
  apply agree_bind (agree_refl _ _)
  intro ss lowered
  exact block_cut_agree C μ a k sc ss (loweredStatementDecrease ss lowered)

/-- Exact custom-error argument conversion, including the missing-error and
arity branches. This is output provenance, not another preprocessing evaluator. -/
def ErrorArgsOut (sc : ElabScope) (e : String) (args out : List RawExpr) : Prop :=
  match lookupBy e C.errors with
  | none => out = args
  | some d => d.params.length = args.length ∧ ∃ Γ, Out sc ctx Γ ∧
      Out sc ((d.params.zip args).mapM fun ((n, _), a) =>
        ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a)) out

omit [FreshNames] in
private theorem mapM_lift_eq {α β : Type} (f : α → Except String β) (xs : List α) :
    xs.mapM (fun a => ElabM.lift (f a)) = ElabM.lift (xs.mapM f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, ih]
    funext sc st memo
    cases ha : f a <;> cases hs : xs.mapM f <;> rfl

/-- Successful error conversion reads the initial context and preserves both states. -/
theorem errorArgs_at (sc : ElabScope) (e : String) (args out : List RawExpr)
    (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (run : (do
      let some d := lookupBy e C.errors | pure args
      unless d.params.length == args.length do
        throw s!"`{e}` takes {d.params.length} arguments, given {args.length}"
      let Γ ← ctx
      (d.params.zip args).mapM fun ((n, _), a) =>
        ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a) : ElabM (List RawExpr)) sc st memo =
          .ok ((out, st'), memo')) :
    st' = st ∧ memo' = memo ∧ match lookupBy e C.errors with
    | none => out = args
    | some d => d.params.length = args.length ∧ (d.params.zip args).mapM
        (fun ((n, _), a) => toBytesAt? C st.1 (lookupBy (n ++ "#bytes") d.widths) a a) = .ok out := by
  cases found : lookupBy e C.errors <;> simp only [found] at run ⊢
  · cases run; exact ⟨rfl, rfl, rfl⟩
  next d =>
    by_cases arity : d.params.length == args.length
    · simp only [arity, ↓reduceIte, pure_bind, mapM_lift_eq] at run
      simp only [ctx, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, MonadState.get, getThe, MonadStateOf.get, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure] at run
      cases converted : (d.params.zip args).mapM
          (fun ((n, _), a) => toBytesAt? C st.1 (lookupBy (n ++ "#bytes") d.widths) a a) <;>
        simp only [converted] at run
      · cases run
      · cases run; exact ⟨rfl, rfl, by simpa using arity, rfl⟩
    · simp only [arity, Bool.false_eq_true, ↓reduceIte] at run; cases run

/-- Read the successful result of the production custom-error conversion. -/
theorem errorArgs_out (sc : ElabScope) (e : String) (args out : List RawExpr)
    (produced : Out sc (do
      let some d := lookupBy e C.errors | pure args
      unless d.params.length == args.length do
        throw s!"`{e}` takes {d.params.length} arguments, given {args.length}"
      let Γ ← ctx
      (d.params.zip args).mapM fun ((n, _), a) =>
        ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a)) out) :
    ErrorArgsOut C sc e args out := by
  rcases produced with ⟨st, memo, st', memo', run⟩
  obtain ⟨rfl, rfl, result⟩ := errorArgs_at C sc e args out st st' memo memo' run
  cases found : lookupBy e C.errors <;> simp only [ErrorArgsOut, found] at result ⊢
  · exact result
  next d =>
    refine ⟨result.1, st'.1, ⟨st', memo', st', memo', rfl⟩, ?_⟩
    rw [mapM_lift_eq]
    exact ⟨st', memo', st', memo', by rw [result.2]; rfl⟩

/-- The first error stage preserves its constructor and uses only successfully
converted argument lists; all other statements pass through unchanged. -/
def ErrorConverted (sc : ElabScope) (s out : RawStmt) : Prop :=
  match s with
  | .revertErr e args => ∃ args', ErrorArgsOut C sc e args args' ∧ out = .revertErr e args'
  | .requireErr c e args => ∃ args', ErrorArgsOut C sc e args args' ∧ out = .requireErr c e args'
  | _ => out = s

theorem errorConverted_out (sc : ElabScope) (convert : String → List RawExpr → ElabM (List RawExpr))
    (conversion : ∀ e args out, Out sc (convert e args) out → ErrorArgsOut C sc e args out)
    (s out : RawStmt) (produced : Out sc (match s with
      | .revertErr e args => do pure (.revertErr e (← convert e args))
      | .requireErr c e args => do pure (.requireErr c e (← convert e args))
      | s => pure s) out) : ErrorConverted C sc s out := by
  cases s <;> first
    | exact produced.pure_value
    | (obtain ⟨args, hargs, h⟩ := produced.bind
       exact ⟨args, conversion _ _ _ hargs, h.pure_value⟩)

/-- The second error stage keeps the unknown-error fallback, discardability
result and the actual reader flags that select retained failure data. -/
def RequireOut (sc : ElabScope) (s out : RawStmt) : Prop :=
  match s with
  | .requireErr c e args =>
    if (lookupBy e C.errors).isNone then out = .requireReason c (.call e args)
    else ∃ total, Out sc (args.allM (canDiscardArg C)) total ∧
      out = if sc.selfFrame || sc.retainFailureData then
        .ite c (if total then [] else [.eval args]) [.revertErr e args]
      else if total then .require c else RawStmt.requireWith c args
  | _ => out = s

theorem require_out (sc : ElabScope) (s out : RawStmt)
    (produced : Out sc (match s with
      | .requireErr c e args => do
        if (lookupBy e C.errors).isNone then
          pure (RawStmt.requireReason c (.call e args))
        else do
          let total ← args.allM (canDiscardArg C)
          if sc.selfFrame || sc.retainFailureData then
            pure (.ite c (if total then [] else [.eval args]) [.revertErr e args])
          else pure (if total then .require c else RawStmt.requireWith c args)
      | s => pure s) out) : RequireOut C sc s out := by
  cases s <;> try exact produced.pure_value
  case requireErr c e args =>
    simp only [RequireOut]
    dsimp only at produced
    split at produced <;> rename_i selected <;> simp only [selected, ↓reduceIte]
    · exact produced.pure_value
    · obtain ⟨total, ht, h⟩ := produced.bind
      refine ⟨total, ht, ?_⟩
      split at h <;> rename_i retained <;> simp only [retained, ↓reduceIte]
      all_goals exact h.pure_value

/-- Function-value preprocessing retains the whole special call until
`fnPure` returns, including its non-call-result fallback to the original args. -/
def FnOut (sc : ElabScope) (s out : RawStmt) : Prop :=
  match s with
  | .call (.name f) args =>
    if f == callValueName then
      ∃ Γ, Out sc ctx Γ ∧ ∃ e, Out sc (ElabM.lift (fnPure C Γ (.call f args))) e ∧
        out = .call (.name f) (match e with | .call _ args' => args' | _ => args)
    else ∃ Γ, Out sc ctx Γ ∧ Out sc (ElabM.lift (s.mapExprsM (fnPure C Γ))) out
  | _ => ∃ Γ, Out sc ctx Γ ∧ Out sc (ElabM.lift (s.mapExprsM (fnPure C Γ))) out

theorem fn_out (sc : ElabScope) (s out : RawStmt)
    (produced : Out sc (match s with
      | .call (.name f) args =>
        if f == callValueName then do
          let args' ← match ← ElabM.lift (fnPure C (← ctx) (.call f args)) with
            | .call _ args' => pure args'
            | _ => pure args
          pure (.call (.name f) args')
        else do ElabM.lift (s.mapExprsM (fnPure C (← ctx)))
      | s => do ElabM.lift (s.mapExprsM (fnPure C (← ctx)))) out) : FnOut C sc s out := by
  cases s <;> first
    | (obtain ⟨Γ, hΓ, h⟩ := produced.bind; exact ⟨Γ, hΓ, h⟩)
    | skip
  case call e args =>
    cases e <;> first
      | (obtain ⟨Γ, hΓ, h⟩ := produced.bind; exact ⟨Γ, hΓ, h⟩)
      | skip
    case name f =>
      dsimp only at produced
      simp only [FnOut]
      split at produced <;> rename_i special <;> simp only [special, ↓reduceIte]
      · obtain ⟨Γ, hΓ, h⟩ := produced.bind
        obtain ⟨e, he, h⟩ := h.bind
        refine ⟨Γ, hΓ, e, he, ?_⟩
        cases e <;> exact h.pure_value
      · obtain ⟨Γ, hΓ, h⟩ := produced.bind
        exact ⟨Γ, hΓ, h⟩

/-- The selected tuple decoder's output list, not the unrestricted `rest`
parameter of `StmtPSite.decode`. Both target arities are retained. -/
def TupleDecodeRest (s : RawStmt) (ts : List RawExpr) (one : Nat → RawExpr)
    (rest : List RawStmt) : Prop :=
  match s with
  | .tupleDecl vs _ => vs.length = ts.length ∧ rest =
      vs.zipIdx.filterMap fun (v, i) => v.map fun (T, y) => match T with
        | .named t => if dynBytesTy t || (C.structName? t).isSome then
            .declMemory T y (some (one i)) else .decl T y (some (one i))
        | _ => .declMemory T y (some (one i))
  | .tupleAssign ls _ => ls.length = ts.length ∧ rest =
      ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (one i)
  | _ => False

omit [FreshNames] in
theorem tupleDecode_rest_out (sc : ElabScope) (s : RawStmt) (d : RawExpr)
    (ts : List RawExpr) (x : String) (rest : List RawStmt)
    (selected : (match s with
      | .tupleDecl _ (.call "abi.decode" [d, .tuple ts])
      | .tupleAssign _ (.call "abi.decode" [d, .tuple ts]) => some (d, ts)
      | _ => none) = some (d, ts))
    (produced : Out sc (let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
      match s with
      | .tupleDecl vs _ => do
        unless vs.length == ts.length do
          throw s!"abi.decode gives {ts.length} values, not {vs.length}"
        pure (vs.zipIdx.filterMap fun (v, i) => v.map fun (T, y) => match T with
          | .named t => if dynBytesTy t || (C.structName? t).isSome then
              .declMemory T y (some (one i)) else .decl T y (some (one i))
          | _ => .declMemory T y (some (one i)))
      | .tupleAssign ls _ => do
        unless ls.length == ts.length do
          throw s!"abi.decode gives {ts.length} values, not {ls.length}"
        pure (ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (one i))
      | _ => pure []) rest) :
    TupleDecodeRest C s ts
      (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 rest := by
  split at selected <;> try contradiction
  all_goals
    dsimp only at produced
    simp only [TupleDecodeRest]
    split at produced
    · rename_i arity
      exact ⟨by simpa using arity, produced.pure_value⟩
    · rcases produced with ⟨st, memo, st', memo', h⟩
      cases h

/-- The selected ABI tuple arm agrees after its actual fresh capture and
successful target construction. Arity refusals never require a decrease.
The optional bytes declaration is part of the callback payload. -/
theorem tupleDecode_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (s : RawStmt)
    (d : RawExpr) (ts : List RawExpr)
    (selected : (match s with
      | .tupleDecl _ (.call "abi.decode" [d, .tuple ts])
      | .tupleAssign _ (.call "abi.decode" [d, .tuple ts]) => some (d, ts)
      | _ => none) = some (d, ts))
    (builtin : sc.funs.all (·.1 != "abi.decode") = true) :
    let targets := fun x =>
      let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
      (match s with
      | .tupleDecl vs _ => do
        unless vs.length == ts.length do
          throw s!"abi.decode gives {ts.length} values, not {vs.length}"
        pure (vs.zipIdx.filterMap fun (v, i) => v.map fun (T, y) => match T with
          | .named t => if dynBytesTy t || (C.structName? t).isSome then
              .declMemory T y (some (one i)) else .decl T y (some (one i))
          | _ => .declMemory T y (some (one i)))
      | .tupleAssign ls _ => do
        unless ls.length == ts.length do
          throw s!"abi.decode gives {ts.length} values, not {ls.length}"
        pure (ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (one i))
      | _ => pure [] : ElabM (List RawStmt))
    let payload := fun x rest =>
      (if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]) ++ rest
    ∀ (tuplePayloadDecrease : ∀ v, Out sc (freshCapture "mv") v → ∀ rest,
      TupleDecodeRest C s ts
        (abiDecodeHeads C (toString v) ts (if d.isSliceView then d else .name (toString v))).2 rest →
      sc.funs.all (·.1 != "abi.decode") = true →
      ∀ t ∈ payload (toString v) rest, WellFoundedRelation.rel (μ (.stmt t) sc) a),
    Agree sc
      (do let v ← freshCapture "mv"
          let rest ← targets (toString v)
          (callBodyRec C k).elabStmtsP (payload (toString v) rest))
      (do let v ← freshCapture "mv"
          let rest ← targets (toString v)
          (callBodyRec C (cut μ a k)).elabStmtsP (payload (toString v) rest)) := by
  dsimp only
  intro tuplePayloadDecrease st memo
  apply bind_agree_at sc st memo _ _ _ _ rfl
  intro v mid mm captured
  apply bind_agree_at sc mid mm _ _ _ _ rfl
  intro rest final fm produced
  apply block_cut_agree C μ a k sc _ ?_ final fm
  apply tuplePayloadDecrease v ⟨st, memo, mid, mm, captured⟩ rest _ builtin
  apply tupleDecode_rest_out C sc s d ts (toString v) rest selected
  cases s <;> exact ⟨mid, mm, final, fm, produced⟩

/-- The discardability query used by custom-error preprocessing reads the
initial context without changing either state layer. This supports indexing
successive preprocessing facts by one initial context. -/
theorem canDiscardArg_preserves (e : RawExpr) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (b : Bool)
    (run : canDiscardArg C e sc st memo = .ok ((b, st'), memo')) :
    st' = st ∧ memo' = memo := by
  cases hp : e.isPure
  · simp [canDiscardArg, hp] at run
    cases run
    exact ⟨rfl, rfl⟩
  · simp only [canDiscardArg, hp, if_true, pure_bind] at run
    simp only [nctx, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind,
      ReaderT.pure, StateT.pure, MonadState.get, getThe, MonadStateOf.get, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, StateT.get,
      Except.bind, Except.pure] at run
    cases hs : synth C st.1.toNCtx e with
    | error err =>
      simp only [hs] at run
      cases run
      exact ⟨rfl, rfl⟩
    | ok expr =>
      simp only [hs] at run
      rcases hv : expr.toVal? with _ | ⟨p, v⟩ <;>
        simp only [hv] at run <;> cases run <;> exact ⟨rfl, rfl⟩

/-- The short-circuiting discardability scan preserves both state layers. -/
theorem allDiscardArgs_preserves (args : List RawExpr) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (b : Bool)
    (run : args.allM (canDiscardArg C) sc st memo = .ok ((b, st'), memo')) :
    st' = st ∧ memo' = memo := by
  induction args generalizing st st' memo memo' b with
  | nil => cases run; exact ⟨rfl, rfl⟩
  | cons e es ih =>
    simp only [List.allM, Bind.bind, ReaderT.bind, StateT.bind, Except.bind] at run
    cases h : canDiscardArg C e sc st memo with
    | error err => simp only [h] at run; cases run
    | ok v =>
      rcases v with ⟨⟨q, mid⟩, mm⟩
      obtain ⟨rfl, rfl⟩ := canDiscardArg_preserves C e sc st mid memo mm q h
      simp only [h] at run
      cases q with
      | false => cases run; exact ⟨rfl, rfl⟩
      | true => exact ih _ _ _ _ _ run

/-- A successful discardability bind reaches its continuation at the initial full state. -/
theorem allDiscardArgs_bind_out {β : Type} (args : List RawExpr) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (f : Bool → ElabM β) (out : β)
    (run : (args.allM (canDiscardArg C) >>= f) sc st memo = .ok ((out, st'), memo')) :
    ∃ b, args.allM (canDiscardArg C) sc st memo = .ok ((b, st), memo) ∧
      f b sc st memo = .ok ((out, st'), memo') := by
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind] at run
  cases h : args.allM (canDiscardArg C) sc st memo with
  | error err => simp only [h] at run; cases run
  | ok v =>
    rcases v with ⟨⟨b, mid⟩, mm⟩
    obtain ⟨rfl, rfl⟩ := allDiscardArgs_preserves C args sc st mid memo mm b h
    simp only [h] at run
    exact ⟨b, rfl, run⟩

end Solidity.ElabAgree.StmtConditional
