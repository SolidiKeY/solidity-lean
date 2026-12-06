import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.StmtClosureCongruence
import Solidity.Correctness.Elab.KnotEdges
import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
/-! Statement cut transport from actual reached callbacks, without stability or concrete ranks.
The general H7210 theorem is intermediate: trace existence for preparation and final
execution remains the separate statement-trace-existence obligation. -/
namespace Solidity.ElabAgree.StmtConditional
open Semantics ElabV2
variable (C : Contract) [FreshNames]
/-- The measured statement entry is exactly the production closed body. -/
theorem statementEntry_eq (k : Knot Call (Call.Res C)) (s : RawStmt) :
    knotF C k (.stmt s) = elabStmtPClosedWith C (callBodyRec C k) s := rfl
/-- The production final field satisfies its closed direct-recursion equation. -/
theorem statementFinal_eq (k : Knot Call (Call.Res C)) (s : RawStmt) :
    (callBodyRec C k).elabStmt1 s = elabStmt1With C (callBodyRec C k) s := by
  dsimp only [callBodyRec, elabRecWithCallbacks, elabRecWithProducers]
  conv => lhs; rw [elabStmt1ClosedWith_eq]
/-- The production preparation field uses the same hoisting body as the callback record. -/
theorem statementPrepare_eq (k : Knot Call (Call.Res C)) (s : RawStmt) :
    (callBodyRec C k).hoistStmt s = hoistStmtWith C (callBodyRec C k) s := by
  dsimp only [callBodyRec, elabRecWithProducers, elabRecWithCallbacks]
  unfold hoistStmtWith
  rfl
/-- Final non-call assignments execute independently of every callback record field. -/
theorem nonCall_assign_independent (rc rc' : ElabRec C) (lhs rhs : RawExpr)
    (notCall : (rhs matches .call ..) = false) :
    elabStmt1With C rc (.assign lhs rhs) = elabStmt1With C rc' (.assign lhs rhs) := by
  cases rhs <;> simp only [Bool.true_eq_false] at notCall
  all_goals rfl
/-- The four production target refusals, before any preprocessing callback. -/
inductive LiteralTarget : RawStmt → Prop where
  | assign (as : List RawExpr) (r : RawExpr) :
      LiteralTarget (.assign (.call "#array" as) r)
  | opAssign (op : BinOp) (as : List RawExpr) (r : RawExpr) :
      LiteralTarget (.opAssign op (.call "#array" as) r)
  | incDec (op : IncDec) (as : List RawExpr) :
      LiteralTarget (.incDec op (.call "#array" as))
  | delete (as : List RawExpr) : LiteralTarget (.delete (.call "#array" as))
/-- Literal targets refuse at every full initial state, without callback decreases. -/
theorem literalTarget_refusal (k : Knot Call (Call.Res C)) (s : RawStmt)
    (target : LiteralTarget s) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.stmt s) sc st memo =
      .error "an inline array literal is not an assignment or delete target" := by
  cases target <;> rfl
omit [FreshNames] in
/-- Compose at the actual returned states, retaining success equations and exact refusals. -/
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
  | ok v => rcases v with ⟨⟨a, mid⟩, mm⟩; exact continuation a mid mm run
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
/-- Actual literal-target refusals agree without admitting any callback. -/
theorem literalTarget_cut_agree (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (s : RawStmt) (target : LiteralTarget s)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.stmt s) sc st memo = knotF C (cut μ level k) (.stmt s) sc st memo := by
  rw [literalTarget_refusal C k s target sc st memo,
    literalTarget_refusal C (cut μ level k) s target sc st memo]
omit [FreshNames] in
/-- A strict callback decrease removes its cut at every complete initial state. -/
theorem callback_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (i : Call) (sc : ElabScope)
    (callbackDecrease : WellFoundedRelation.rel (μ i sc) a) :
    Agree sc (k i) (cut μ a k i) := by
  intro st memo
  simp only [cut, if_pos callbackDecrease]; rfl
/-- A block reaches its tail only after the actual full-knot head succeeds. -/
inductive BlockSite (k : Knot Call (Call.Res C)) (sc : ElabScope) :
    (ECtx × Nat) → CallMemo → List RawStmt → RawStmt → Prop where
  | head {st memo s ss} : BlockSite k sc st memo (s :: ss) s
  | tail {st memo s ss t P mid mm}
      (run : k (.stmt s) sc st memo = .ok ((P, mid), mm))
      (next : BlockSite k sc mid mm ss t) : BlockSite k sc st memo (s :: ss) t
/-- Cut transport requires decreases only for callbacks actually reached by the block. -/
theorem block_cut_agree_at (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ss : List RawStmt)
    (decrease : ∀ t, BlockSite C k sc st memo ss t → WellFoundedRelation.rel (μ (.stmt t) sc) level) :
    (callBodyRec C k).elabStmtsP ss sc st memo =
      (callBodyRec C (cut μ level k)).elabStmtsP ss sc st memo := by
  change elabStmtsPWith C (fun t => k (.stmt t)) ss sc st memo =
    elabStmtsPWith C (fun t => cut μ level k (.stmt t)) ss sc st memo
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    simp only [elabStmtsPWith]
    apply bind_agree_at sc st memo _ _ _ _ (callback_cut_agree C μ level k (.stmt s) sc (decrease s .head) st memo)
    intro P mid mm headRun
    apply bind_agree_at sc mid mm _ _ _ _ (ih mid mm (fun t reached => decrease t (.tail headRun reached)))
    intro Q final fm tailRun; rfl
/-- Actual block entry agreement includes reader, local restoration, counter, memo and refusals. -/
theorem knotF_block_cut_agree_at (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ss : List RawStmt)
    (decrease : ∀ t, BlockSite C k {sc with top := false} st memo ss t →
      WellFoundedRelation.rel (μ (.stmt t) {sc with top := false}) level) :
    knotF C k (.stmt (.block ss)) sc st memo =
      knotF C (cut μ level k) (.stmt (.block ss)) sc st memo := by
  rw [knotF_block C k ss sc st memo, knotF_block C (cut μ level k) ss sc st memo]
  exact congrArg (fun result : Except String ((SProg C × (ECtx × Nat)) × CallMemo) =>
    result.map fun ((P, state), store) => ((P, (st.1, state.2)), store))
    (block_cut_agree_at C μ level k {sc with top := false} st memo ss decrease)
/-- Slice preludes use only the opening output and the complete state it actually returns. -/
theorem sliceDecodePrefix_cut_agree_at (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (view : RawExpr)
    (slicePreludeDecrease : ∀ out mid mm,
      sliceDecodeOpen view sc st memo = .ok ((out, mid), mm) → ∀ t,
      BlockSite C k sc mid mm out.2 t → WellFoundedRelation.rel (μ (.stmt t) sc) level) :
    sliceDecodePrefix C (callBodyRec C k) view sc st memo =
      sliceDecodePrefix C (callBodyRec C (cut μ level k)) view sc st memo := by
  unfold sliceDecodePrefix
  apply bind_agree_at sc st memo _ _ _ _ rfl
  intro out mid mm opened
  rcases out with ⟨v, pre⟩
  apply bind_agree_at sc mid mm _ _ _ _
    (block_cut_agree_at C μ level k sc mid mm pre (slicePreludeDecrease (v, pre) mid mm opened))
  intro P final fm ran
  rfl
/-- A block run after `uncheckedPushList` reaches only the list and full state it returns. -/
theorem uncheckedPush_cut_agree_at (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (op : BinOp) (b r : RawExpr)
    (pushDecrease : ∀ ss mid mm, uncheckedPushList C op b r sc st memo = .ok ((ss, mid), mm) → ∀ t,
      BlockSite C k sc mid mm ss t → WellFoundedRelation.rel (μ (.stmt t) sc) level) :
    (uncheckedPushList C op b r >>= (callBodyRec C k).elabStmtsP) sc st memo =
      (uncheckedPushList C op b r >>= (callBodyRec C (cut μ level k)).elabStmtsP) sc st memo := by
  apply bind_agree_at sc st memo _ _ _ _ rfl
  intro ss mid mm produced
  exact block_cut_agree_at C μ level k sc mid mm ss (pushDecrease ss mid mm produced)
/-- Short-circuit cuts retain guarded states; left-operand agreement is a premise. -/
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
        ∀ t, BlockSite C k sc final fm [RawStmt.decl (.named "bool") x (some captured.2),
          .ite test [.assign (.name x) b] []] t → WellFoundedRelation.rel (μ (.stmt t) sc) level),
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
    apply bind_agree_at sc final fm _ _ _ _ (block_cut_agree_at C μ level k sc final fm _
      (shortCircuitStatementDecrease captured mid mm leftRun effects fresh final fm freshRun))
    intro Q next nm bodyRun; rfl
/-- A tuple-decode-shaped bind (not yet linked to the production arm) at one complete state. -/
theorem tupleDecode_cut_agree_at (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (s : RawStmt) (d : RawExpr) (ts : List RawExpr)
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
    ∀ (tuplePayloadDecrease : ∀ v mid mm,
      freshCapture "mv" sc st memo = .ok ((v, mid), mm) → ∀ rest final fm,
      targets (toString v) sc mid mm = .ok ((rest, final), fm) →
      sc.funs.all (·.1 != "abi.decode") = true →
      ∀ t, BlockSite C k sc final fm (payload (toString v) rest) t →
        WellFoundedRelation.rel (μ (.stmt t) sc) a),
    (do let v ← freshCapture "mv"
          let rest ← targets (toString v)
          (callBodyRec C k).elabStmtsP (payload (toString v) rest)) sc st memo =
      (do let v ← freshCapture "mv"
          let rest ← targets (toString v)
          (callBodyRec C (cut μ a k)).elabStmtsP (payload (toString v) rest)) sc st memo := by
  dsimp only
  intro tuplePayloadDecrease
  apply bind_agree_at sc st memo _ _ _ _ rfl
  intro v mid mm captured
  apply bind_agree_at sc mid mm _ _ _ _ rfl
  intro rest final fm produced
  exact block_cut_agree_at C μ a k sc final fm _ (tuplePayloadDecrease v mid mm captured rest final fm produced builtin)
local macro "scoped_prefix " c:term " at " s:term " using " h:term : tactic =>
  `(tactic| (have hmap {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
                RawStmt.mapExprsM f $s = pure $s := rfl
             have hbytes (Γ : ECtx) : bytesStmt $c Γ $s = pure $s := rfl
             have lift_pure {β : Type} (x : β) : ElabM.lift (pure x) = (pure x : ElabM β) := rfl
             intro st memo
             simp [hmap, hbytes, lift_pure, elabStmtPWith, RawStmt.exprs, ($h)]
             rfl))
private theorem unchecked_entry (rc : ElabRec C) (ss : List RawStmt) (sc : ElabScope)
    (hh : rc.hoistStmt (.unchecked ss) = pure ([], .unchecked ss)) :
    Agree sc (elabStmtPWith C rc (.unchecked ss)) (rc.elabStmt1 (.unchecked ss)) := by
  scoped_prefix C at (.unchecked ss) using hh
/-- The actual unchecked entry factors through successful lowering and its branch reader. -/
theorem knotF_unchecked (j : Knot Call (Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C j (.stmt (.unchecked ss)) sc st memo =
      (do let body ← uncheckStmts ss
          elabBranchWith C (fun t => j (.stmt t)) body {sc with unchecked := true} st memo) := by
  change elabStmtPWith C {callBodyRec C j with elabStmtP := elabStmtPWith C (callBodyRec C j)}
    (.unchecked ss) sc st memo = _
  rw [unchecked_entry C _ ss sc (by rfl)]
  change ((do let body ← ElabM.lift (uncheckStmts ss)
              withReader (fun sc : ElabScope => {sc with unchecked := true})
                (elabBranchWith C (fun t => j (.stmt t)) body)) sc st memo) = _
  cases uncheckStmts ss <;> rfl
/-- Unchecked entry reaches only successfully lowered bodies at its production reader. -/
theorem knotF_unchecked_cut_agree_at (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ss : List RawStmt)
    (uncheckedBodyDecrease : ∀ body, uncheckStmts ss = .ok body → ∀ t,
      BlockSite C k {sc with unchecked := true, top := false} st memo body t →
      WellFoundedRelation.rel (μ (.stmt t) {sc with unchecked := true, top := false}) level) :
    knotF C k (.stmt (.unchecked ss)) sc st memo =
      knotF C (cut μ level k) (.stmt (.unchecked ss)) sc st memo := by
  rw [knotF_unchecked C k, knotF_unchecked C (cut μ level k)]
  cases lowered : uncheckStmts ss with
  | error err => rfl
  | ok body =>
    have h := knotF_block_cut_agree_at C μ level k {sc with unchecked := true} st memo body (uncheckedBodyDecrease body lowered)
    rw [knotF_block C k, knotF_block C (cut μ level k)] at h; exact h
private theorem checked_entry (rc : ElabRec C) (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (hh : rc.hoistStmt (.checked o ss) = pure ([], .checked o ss)) :
    Agree sc (elabStmtPWith C rc (.checked o ss)) (rc.elabStmt1 (.checked o ss)) := by
  scoped_prefix C at (.checked o ss) using hh
/-- Checked entry preserves the production nesting refusal and outermost overflow wrapper. -/
theorem knotF_checked (j : Knot Call (Call.Res C)) (o : OFMode) (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C j (.stmt (.checked o ss)) sc st memo =
      (match sc.overflow with
      | some o' => if o' == o then elabBranchWith C (fun t => j (.stmt t)) ss sc st memo
        else .error "`checked { … }` and `ignoringOverflow { … }` do not nest in each other"
      | none => do
        let ((P, final), fm) ← elabBranchWith C (fun t => j (.stmt t)) ss {sc with overflow := some o} st memo
        pure ((P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData)), final), fm)) := by
  change elabStmtPWith C {callBodyRec C j with elabStmtP := elabStmtPWith C (callBodyRec C j)}
    (.checked o ss) sc st memo = _
  rw [checked_entry C _ o ss sc (by rfl)]
  cases sc
  cases ‹Option OFMode› <;> first | rfl | (cases ‹OFMode› <;> cases o <;> rfl)
/-- Checked entry reaches its body only when the production nesting guard admits its mode. -/
theorem knotF_checked_cut_agree_at (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (o : OFMode) (ss : List RawStmt)
    (checkedBodyDecrease : (sc.overflow = none ∨ sc.overflow = some o) → ∀ t,
      BlockSite C k {sc with overflow := some o, top := false} st memo ss t →
      WellFoundedRelation.rel (μ (.stmt t) {sc with overflow := some o, top := false}) level) :
    knotF C k (.stmt (.checked o ss)) sc st memo =
      knotF C (cut μ level k) (.stmt (.checked o ss)) sc st memo := by
  have branch (allowed : sc.overflow = none ∨ sc.overflow = some o) :
      elabBranchWith C (fun t => k (.stmt t)) ss {sc with overflow := some o} st memo =
      elabBranchWith C (fun t => cut μ level k (.stmt t)) ss {sc with overflow := some o} st memo := by
    simpa only [knotF_block C k ss {sc with overflow := some o} st memo, knotF_block C (cut μ level k) ss {sc with overflow := some o} st memo] using
      knotF_block_cut_agree_at C μ level k {sc with overflow := some o} st memo ss (checkedBodyDecrease allowed)
  rw [knotF_checked C k, knotF_checked C (cut μ level k)]
  cases mode : sc.overflow with
  | none => rw [branch (.inl mode)]
  | some prior =>
    by_cases same : prior = o
    · subst prior
      have scopeEq : {sc with overflow := some o} = sc := by cases sc; cases mode; rfl
      simpa only [scopeEq, beq_self_eq_true, ↓reduceIte] using branch (.inr mode)
    · have different : (prior == o) = false := by cases prior <;> cases o <;> simp_all
      simp only [different, Bool.false_eq_true, ↓reduceIte]
/-- With an empty hoisted prelude, a loop expression restores context and counter, keeping the memo. -/
theorem loopExpr_restores (k : Knot Call (Call.Res C)) (Γ : NCtx) (p : PrimTy)
    (e result : RawExpr) (what : String) (sc : ElabScope) (st next : ECtx × Nat) (memo store : CallMemo)
    (hoisted : (callBodyRec C k).hoist e sc st memo = .ok ((([], result), next), store)) :
    (callBodyRec C k).loopExpr Γ p e what sc st memo = checkIn C Γ p e sc st store := by
  change loopExprWith C (callBodyRec C k).hoist Γ p e what sc st memo = _
  dsimp only [loopExprWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure]
  rw [hoisted]
  rfl
namespace TraceLets
open Lean Meta Elab Tactic
private def traceParts? (t : Expr) : Option (Array Expr) := do
  guard (t.isAppOfArity ``Exists 2)
  let p := t.getAppArgs[1]!
  guard p.isLambda
  let b := p.bindingBody!
  guard (b.isAppOfArity ``DecodeTrace 8)
  return b.getAppArgs
private def inferTraceGoal (C k F sc st memo : Expr) : MetaM Expr := do
  withLocalDeclD `sites (mkApp (mkConst ``List [.zero]) (mkConst ``DecodeSite)) fun sites => do
    let body ← mkAppM ``DecodeTrace #[C, k, F, sc, st, memo, sites]
    mkAppM ``Exists #[← mkLambdaFVars #[sites] body]
private def traceGoal (C k β F sc st memo : Expr) : Expr :=
  let sitesTy := mkApp (mkConst ``List [.zero]) (mkConst ``DecodeSite)
  let body := mkAppN (mkConst ``DecodeTrace) #[C, k, β, F, sc, st, memo, .bvar 0]
  mkApp2 (mkConst ``Exists [.succ .zero]) sitesTy (.lam `sites sitesTy body .default)
/-- Constant stages are recognized syntactically, avoiding speculative normalization. -/
elab "trace_constant" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some a := traceParts? (← g.getType) | throwError "not a trace goal"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
    if body.hasLooseBVars then throwError "producer depends on knot"
    evalTactic (← `(tactic| exact ⟨[], .constant _ _ _ _⟩))
/-- Try callback facts only at a record projection, never at an entire suffix. -/
elab "trace_field " hs:ident+ : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some a := traceParts? (← g.getType) | throwError "not a trace goal"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
    let head := body.consumeMData.getAppFn
    unless head.isProj || head.isConst && head.constName!.toString.startsWith "Solidity.ElabRec." do
      throwError "not a record callback"
    for h in hs do
      let saved ← saveState
      try evalTactic (← `(tactic| exact $h _ _ _ _)); return
      catch _ => saved.restore
    throwError "no callback trace"
/-- Invoke compositional rules only at their visible production constructor. -/
elab "trace_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some a := traceParts? (← g.getType) | throwError "not a trace goal"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
    let head := body.consumeMData.getAppFn
    if head.isConstOf ``Bind.bind then evalTactic (← `(tactic| apply DecodeTrace.bind_exists))
    else if head.isConstOf ``ite then evalTactic (← `(tactic| apply decodeIf_trace))
    else throwError "not a bind or guard"
/-- Retain knot-dependent continuations instead of duplicating them at each guard. -/
elab "trace_let" : tactic => liftMetaTactic fun g => g.withContext do
  let some a := traceParts? (← g.getType) | throwError "not a trace goal"
  let F := a[3]!.consumeMData
  let .lam kn kt body bi := F | throwError "producer is not a lambda"
  let .letE n ty value rest _ := body.consumeMData | throwError "no outer producer let"
  let value := value.consumeMData
  let rebuild (b : Expr) := Expr.lam kn kt b bi
  if !value.hasLooseBVars then
    let (x, g') ← (← g.define n ty value).intro1
    let target ← g'.withContext do
      pure <| traceGoal a[0]! a[1]! a[2]! (rebuild (rest.instantiate1 (mkFVar x))) a[4]! a[5]! a[6]!
    return [← g'.replaceTargetDefEq target]
  if !value.isLambda || ty.hasLooseBVars then
    let target := traceGoal a[0]! a[1]! a[2]! (rebuild (rest.instantiate1 value)) a[4]! a[5]! a[6]!
    return [← g.replaceTargetDefEq target]
  let lifted := rebuild value
  let (jp, g') ← (← g.define n (← mkArrow kt ty) lifted).intro1
  g'.withContext do
    let side ← forallBoundedTelescope ty (some value.getNumHeadLambdas) fun args _ => do
      withLocalDeclD `state (← inferType a[5]!) fun state => do
        withLocalDeclD `store (← inferType a[6]!) fun store => do
          let producer ← withLocalDeclD kn kt fun K =>
            mkLambdaFVars #[K] (mkAppN (mkApp (mkFVar jp) K) args)
          mkForallFVars (args ++ #[state, store])
            (← inferTraceGoal a[0]! a[1]! producer a[4]! state store)
    let proof ← mkFreshExprSyntheticOpaqueMVar side
    let (_, main) ← (← g'.assert `traceContinuation side proof).intro1
    let target ← main.withContext do
      pure <| traceGoal a[0]! a[1]! a[2]! (rebuild (rest.instantiate1 (mkApp (mkFVar jp) (.bvar 0))))
        a[4]! a[5]! a[6]!
    let main ← main.replaceTargetDefEq target
    let (_, sideGoal) ← proof.mvarId!.intros
    return [sideGoal, main]
/-- Apply the trace fact for the shared continuation heading this producer. -/
elab "trace_local" : tactic => liftMetaTactic fun g => g.withContext do
  let some a := traceParts? (← g.getType) | throwError "not a trace goal"
  let .lam kn kt body bi := a[3]!.consumeMData | throwError "not a producer lambda"
  let head := body.consumeMData.getAppFn
  unless head.isFVar do throwError "not a local continuation"
  for d in ← getLCtx do
    if let some b := traceParts? d.type.getForallBody then
      if let .lam _ _ inner _ := b[3]!.consumeMData then
        if inner.consumeMData.getAppFn == head then
          return ← g.apply d.toExpr
  let some value ← head.fvarId!.getValue? | throwError "no continuation trace"
  let F' := Expr.lam kn kt (value.beta body.getAppArgs) bi
  return [← g.replaceTargetDefEq (traceGoal a[0]! a[1]! a[2]! F' a[4]! a[5]! a[6]!)]
/-- Split stored production discriminants while retaining their defining equation. -/
elab "trace_cases" : tactic => liftMetaTactic fun g => g.withContext do
  let some a := traceParts? (← g.getType) | throwError "not a trace goal"
  let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
  let some app ← matchMatcherApp? body.consumeMData | throwError "not a match"
  for d in app.discrs do
    if d.isFVar then
      let saved ← saveState
      try
        let g ← if let some value ← d.fvarId!.getValue? then do
          let g' ← g.assert `traceDiscriminant (← mkEq d value) (← mkEqRefl d)
          pure (← g'.intro1).2
        else pure g
        return (← g.cases d.fvarId!).toList.map (·.mvarId)
      catch _ => saved.restore
  throwError "no stored discriminant"
end TraceLets

/-- Trace construction for the unchanged preprocessing arm. Each bind retains the
actual successful output and full state; rejected guards have no suffix sites. -/
private theorem stmtP_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (hh : ∀ e sc st memo, ∃ sites, DecodeTrace C k (fun K => (R K).hoist e) sc st memo sites)
    (hp : ∀ s sc st memo, ∃ sites, DecodeTrace C k (fun K => (R K).elabStmtP s) sc st memo sites)
    (hb : ∀ ss sc st memo, ∃ sites, DecodeTrace C k (fun K => (R K).elabStmtsP ss) sc st memo sites)
    (hs : ∀ s sc st memo, ∃ sites, DecodeTrace C k (fun K => (R K).hoistStmt s) sc st memo sites)
    (hf : ∀ s sc st memo, ∃ sites, DecodeTrace C k (fun K => (R K).elabStmt1 s) sc st memo sites)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => elabStmtPWith C (R K) s) sc st memo sites := by
  unfold elabStmtPWith
  repeat' first
    | exact PUnit.unit
    | trace_let
    | trace_constant
    | trace_local
    | trace_field hh hp hb hs hf
    | trace_step
    | (intro v)
    | (dsimp -zeta only)
    | split
    | trace_cases
/-- H7210 intermediate interface only. The separate statement-trace-existence
step must discharge both hypotheses before exporting the original headline.
No trace-existence premise is added to that headline or to stability. -/
theorem knotF_stmt_cut_intermediate (μ : Call → ElabScope → α) (level : α)
    (k : Knot Call (Call.Res C)) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hoistStmtTrace : ∀ t scope state store, ∃ sites,
      DecodeTrace C k (fun K => (callBodyRec C K).hoistStmt t) scope state store sites)
    (elabStmt1Trace : ∀ t scope state store, ∃ sites,
      DecodeTrace C k (fun K => (callBodyRec C K).elabStmt1 t) scope state store sites)
    (reachedCallbackDecrease : ∀ site,
      DecodeReached k (fun K => knotF C K (.stmt s)) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level) :
    knotF C k (.stmt s) sc st memo = knotF C (cut μ level k) (.stmt s) sc st memo := by
  have inner (t : RawStmt) (scope : ElabScope) (state : ECtx × Nat) (store : CallMemo) :=
    stmtP_trace C k (callBodyRec C)
      (decodeActualHoist_trace C k)
      (fun t sc st memo => ⟨_, .call (.stmt t) sc st memo⟩)
      (fun ss sc st memo => decodeStmts_trace C k sc ss st memo)
      hoistStmtTrace elabStmt1Trace t scope state store
  have outer := stmtP_trace C k
    (fun K => {callBodyRec C K with elabStmtP := elabStmtPWith C (callBodyRec C K)})
    (decodeActualHoist_trace C k) inner
    (fun ss sc st memo => decodeStmts_trace C k sc ss st memo)
    hoistStmtTrace elabStmt1Trace s sc st memo
  obtain ⟨sites, traced⟩ := outer
  exact traced.cut_run μ level (fun site reached =>
    reachedCallbackDecrease site ⟨sites, traced, reached⟩)
end Solidity.ElabAgree.StmtConditional
