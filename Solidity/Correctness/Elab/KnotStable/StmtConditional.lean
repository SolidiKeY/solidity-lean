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

/-- Short-circuit cuts use only the guarded body reached through the actual states.
Left agreement is the internal structural induction input, not knot stability. -/
theorem shortCircuit_cut_agree (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (op : BinOp) (a b : RawExpr) (hshort : op.shortCircuits = true) :
    let rc := callBodyRec C k
    let rd := callBodyRec C (cut μ level k)
    ∀ (leftAgreement : rc.hoist a sc st memo = rd.hoist a sc st memo)
      (shortCircuitStatementDecrease : ∀ captured mid mm,
        rc.hoist a sc st memo = .ok ((captured, mid), mm) →
        (b.hasCall || b.hasIncDec || hasNarrow C mid.1 b || powerDataNeeded C sc mid.1 b) = true →
        ∀ fresh final fm, freshCapture "se" sc mid mm = .ok ((fresh, final), fm) →
        let x := toString fresh
        let test := if op == .and then RawExpr.name x else .unop .not (.name x)
        ∀ t ∈ [RawStmt.decl (.named "bool") x (some captured.2),
          .ite test [.assign (.name x) b] []], WellFoundedRelation.rel (μ (.stmt t) sc) level),
    hoistWith C rc (.binop op a b) sc st memo = hoistWith C rd (.binop op a b) sc st memo := by
  intro rc rd leftAgreement shortCircuitStatementDecrease
  have ops : op = .and ∨ op = .or := by cases op <;> simp_all [BinOp.shortCircuits]
  have npow : (op == .pow) = false := by rcases ops with rfl | rfl <;> rfl
  have fold : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) := by
    rcases ops with rfl | rfl <;> simp only [RawExpr.foldConst, RawExpr.constRat?] <;>
      cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop op a b).foldConst : ElabM RawExpr) =
      pure (.binop op a b) := by rw [fold]; rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind, npow, Bool.false_and, Bool.false_eq_true, if_false, hshort, if_true]
  simp only [ctx, MonadReader.read, readThe, MonadReaderOf.read, ReaderT.read,
    Bind.bind, ReaderT.bind, StateT.bind, Pure.pure, ReaderT.pure, StateT.pure,
    MonadState.get, getThe, MonadStateOf.get, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, StateT.get, Except.bind, Except.pure]
  rw [← leftAgreement]
  cases leftRun : rc.hoist a sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨captured, mid⟩, mm⟩
    dsimp only
    split <;> try rfl
    rename_i effects
    apply bind_agree_at sc mid mm _ _ _ _ rfl
    intro fresh final fm freshRun
    apply bind_agree_at sc final fm _ _ _ _ (block_cut_agree C μ level k sc _
      (shortCircuitStatementDecrease captured mid mm leftRun effects fresh final fm freshRun) final fm)
    intro Q next nm bodyRun
    rfl

/-- Error arguments converted at the exact initial context, in parameter order. -/
def ErrorArgsAt (Γ : ECtx) (e : String) (args out : List RawExpr) : Prop :=
  match lookupBy e C.errors with
  | none => out = args
  | some d => d.params.length = args.length ∧ (d.params.zip args).mapM
      (fun ((n, _), a) => toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a) = .ok out

omit [FreshNames] in
private theorem mapM_lift_eq {α β : Type} (f : α → Except String β) (xs : List α) :
    xs.mapM (fun a => ElabM.lift (f a)) = ElabM.lift (xs.mapM f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, ih]
    funext sc st memo
    cases ha : f a <;> cases hs : xs.mapM f <;> rfl

omit [FreshNames] in
private theorem ctx_lift_at {β : Type} (f : ECtx → Except String β) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (out : β)
    (run : (do ElabM.lift (f (← ctx)) : ElabM β) sc st memo = .ok ((out, st'), memo')) :
    st' = st ∧ memo' = memo ∧ f st.1 = .ok out := by
  simp only [ctx, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind, ReaderT.pure,
    StateT.pure, MonadState.get, getThe, MonadStateOf.get, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure] at run
  cases h : f st.1 <;> simp only [h] at run
  · cases run
  · cases run; exact ⟨rfl, rfl, rfl⟩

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
    st' = st ∧ memo' = memo ∧ ErrorArgsAt C st.1 e args out := by
  unfold ErrorArgsAt
  cases found : lookupBy e C.errors <;> simp only [found] at run ⊢
  · cases run; exact ⟨rfl, rfl, rfl⟩
  next d =>
    by_cases arity : d.params.length == args.length
    · simp only [arity, ↓reduceIte, pure_bind, mapM_lift_eq] at run
      obtain ⟨hs, hm, converted⟩ := ctx_lift_at _ sc st st' memo memo' out run
      exact ⟨hs, hm, by simpa using arity, converted⟩
    · simp only [arity, Bool.false_eq_true, ↓reduceIte] at run; cases run

/-- The actual error rewrite preserves constructor, condition, and both state layers. -/
theorem errorConverted_at (sc : ElabScope) (s out : RawStmt)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) :
    let convert := fun e args => (do
      let some d := lookupBy e C.errors | pure args
      unless d.params.length == args.length do
        throw s!"`{e}` takes {d.params.length} arguments, given {args.length}"
      let Γ ← ctx
      (d.params.zip args).mapM fun ((n, _), a) =>
        ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a) : ElabM (List RawExpr))
    ∀ (_ : (match s with
      | .revertErr e args => do pure (.revertErr e (← convert e args))
      | .requireErr c e args => do pure (.requireErr c e (← convert e args))
      | s => pure s : ElabM RawStmt) sc st memo = .ok ((out, st'), memo')),
    st' = st ∧ memo' = memo ∧ match s with
      | .revertErr e args => ∃ args', ErrorArgsAt C st.1 e args args' ∧ out = .revertErr e args'
      | .requireErr c e args => ∃ args', ErrorArgsAt C st.1 e args args' ∧ out = .requireErr c e args'
      | _ => out = s := by
  intro convert run
  cases s <;> try (cases run; exact ⟨rfl, rfl, rfl⟩)
  all_goals
    rename_i e args
    simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind] at run
    cases h : convert e args sc st memo with
    | error err => simp only [h] at run; cases run
    | ok v =>
      rcases v with ⟨⟨args', mid⟩, mm⟩
      obtain ⟨rfl, rfl, facts⟩ := errorArgs_at C sc e args args' st mid memo mm h
      simp only [h] at run
      cases run
      exact ⟨rfl, rfl, args', facts, rfl⟩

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

/-- The require rewrite retains its exact initial-state scan and reader flags. -/
def RequireAt (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (s out : RawStmt) : Prop :=
  match s with
  | .requireErr c e args =>
    if (lookupBy e C.errors).isNone then out = .requireReason c (.call e args)
    else ∃ total, args.allM (canDiscardArg C) sc st memo = .ok ((total, st), memo) ∧
      out = if sc.selfFrame || sc.retainFailureData then
        .ite c (if total then [] else [.eval args]) [.revertErr e args]
      else if total then .require c else RawStmt.requireWith c args
  | _ => out = s

/-- Actual require expansion preserves both states, including the unknown-error fallback. -/
theorem require_at (sc : ElabScope) (s out : RawStmt)
    (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (run : (match s with
      | .requireErr c e args => do
        if (lookupBy e C.errors).isNone then
          pure (RawStmt.requireReason c (.call e args))
        else do
          let total ← args.allM (canDiscardArg C)
          if sc.selfFrame || sc.retainFailureData then
            pure (.ite c (if total then [] else [.eval args]) [.revertErr e args])
          else pure (if total then .require c else RawStmt.requireWith c args)
      | s => pure s : ElabM RawStmt) sc st memo = .ok ((out, st'), memo')) :
    st' = st ∧ memo' = memo ∧ RequireAt C sc st memo s out := by
  cases s <;> try (cases run; exact ⟨rfl, rfl, rfl⟩)
  case requireErr c e args =>
    simp only [RequireAt]
    dsimp only at run
    split at run <;> rename_i selected <;> simp only [selected, ↓reduceIte]
    · cases run; exact ⟨rfl, rfl, rfl⟩
    · simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind] at run
      cases h : args.allM (canDiscardArg C) sc st memo with
      | error err => simp only [h] at run; cases run
      | ok v =>
        rcases v with ⟨⟨total, mid⟩, mm⟩
        obtain ⟨rfl, rfl⟩ := allDiscardArgs_preserves C args sc st mid memo mm total h
        simp only [h] at run
        split at run <;> rename_i retained <;> simp only [retained, ↓reduceIte]
        all_goals cases run; exact ⟨rfl, rfl, total, rfl, rfl⟩

end Solidity.ElabAgree.StmtConditional
