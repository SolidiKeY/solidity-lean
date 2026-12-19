import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2
import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2
import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Syntax.Elab.UncheckedPublicEntryV2

namespace Solidity.ModifiedCallbackClosureV2

variable [FreshNames]

/-- Actual dispatch through the modified functional reaches the callback-free
leaf. Errors, contexts, counters and memo are included in the equality. The
hypotheses select the existing guarded arm and are not public-entry premises. -/
theorem selected_statement (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (Γ : ECtx) (dst arg : String) (dstWidth argWidth counter : Nat)
    (dstMeta argMeta : List (String × Nat)) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy dst Γ = some (.val .int dstWidth dstMeta))
    (ha : Semantics.lookupBy arg Γ = some (.val .int argWidth argMeta)) :
    (UncheckedPublicEntryV2.step C k).statement
      (.assign (.name dst) (.unop .neg (.name arg))) sc (Γ,counter) memo =
      negationLeaf C argWidth dst arg sc (Γ,counter) memo := by
  dsimp only [UncheckedPublicEntryV2.step, UncheckedPublicEntryV2.statementWith]
  rw [UncheckedNegationProducerV2.statementRaw_run C _ Γ dst arg dstWidth argWidth
    counter dstMeta argMeta sc memo unc hd ha]
  rw [UncheckedPublicEntryV2.producer_callback_independent C _ default argWidth dst arg]
  rfl

/-- Arbitrary recursive callback families agree on the selected whole action.
No agreement premise on either family, or on successful results, is used. -/
theorem selected_statement_congr (C : Contract)
    (k l : UncheckedPublicEntryV2.Callbacks C)
    (Γ : ECtx) (dst arg : String) (dstWidth argWidth counter : Nat)
    (dstMeta argMeta : List (String × Nat)) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy dst Γ = some (.val .int dstWidth dstMeta))
    (ha : Semantics.lookupBy arg Γ = some (.val .int argWidth argMeta)) :
    (UncheckedPublicEntryV2.step C k).statement
      (.assign (.name dst) (.unop .neg (.name arg))) sc (Γ,counter) memo =
    (UncheckedPublicEntryV2.step C l).statement
      (.assign (.name dst) (.unop .neg (.name arg))) sc (Γ,counter) memo := by
  rw [selected_statement C k Γ dst arg dstWidth argWidth counter dstMeta argMeta sc memo unc hd ha,
    selected_statement C l Γ dst arg dstWidth argWidth counter dstMeta argMeta sc memo unc hd ha]

/-- The actual modified functional preserves the published successful-output
height invariant. This constrains returned expressions, not action equality or
recursive descent; statement and call callbacks remain unrestricted. -/
theorem step_hoist_output_height (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (e : RawExpr)
    (bound : ∀ a, ElabControlProof.Obs (k.hoistCall a)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height a)) :
    ElabControlProof.Obs ((UncheckedPublicEntryV2.step C k).hoistCall e)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height e) := by
  dsimp only [UncheckedPublicEntryV2.step, UncheckedPublicEntryV2.callbacks]
  exact ElabCallHeight.callbacks_closed_output_height C k.hoistCall k.statement
    (panicProducerWithCallbacks C k.statement k.callRet)
    (panicProducerWithCallbacks C k.statement k.callRet) e (fun a _ => bound a)
    ElabCallHeight.inlineSliceOpen_raw_height

omit [FreshNames] in
/-- Membership-indexed execution is the complete production list action,
not just equality of its successful program outputs. -/
theorem sequenceMembers_eq (C : Contract) (ss : List RawStmt)
    (stmt : RawStmt → ElabM (SProg C)) (sc : ElabScope) :
    sequenceMembers C ss (fun s _ => stmt s sc) = elabStmtsPWith C stmt ss sc := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [sequenceMembers, elabStmtsPWith]
    rw [ih]
    rfl

omit [FreshNames] in
/-- The descended block arm reproduces the actual branch action, including
reader changes, both state layers and exact errors. -/
theorem blockAction_eq (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    blockAction C ss sc (fun i sc' _ => k i sc') =
      elabBranchWith C (fun s => k (.stmt s)) ss sc := by
  unfold blockAction
  rw [sequenceMembers_eq C ss (fun s => k (.stmt s))]
  rfl

/-- The actual modified functional's block entry is implemented by the
upstream descended action. This supplies one real arm, not a closed triple. -/
theorem modifiedKnotF_block (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    modifiedKnotF C k (.stmt (.block ss)) sc =
      blockAction C ss sc (fun i sc' _ => k i sc') := by
  rw [blockAction_eq]
  funext st memo
  exact ElabAgree.knotF_block C k ss sc st memo

omit [FreshNames] in
/-- The descended checked branch is the full production branch action for any
chosen overflow mode, including state restoration and exact errors. -/
theorem checkedBranchAction_eq (C : Contract) (o : OFMode) (ss : List RawStmt)
    (sc : ElabScope) (mode : Option OFMode)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    checkedBranchAction C o ss sc mode (fun i sc' _ => k i sc') =
      elabBranchWith C (fun s => k (.stmt s)) ss {sc with overflow := mode} := by
  unfold checkedBranchAction
  rw [sequenceMembers_eq C ss (fun s => k (.stmt s))]
  rfl

/-- Complete correspondence of the actual modified checked entry, without a
nesting admission premise or assumed callback equation. The conflicting-mode
refusal and outermost overflow guards are part of the equality. -/
theorem modifiedKnotF_checked (C : Contract) (o : OFMode) (ss : List RawStmt)
    (sc : ElabScope) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    modifiedKnotF C k (.stmt (.checked o ss)) sc =
      checkedAction C o ss sc (fun i sc' _ => k i sc') := by
  funext st memo
  change knotF C k (.stmt (.checked o ss)) sc st memo = _
  rw [ElabAgree.StmtConditional.knotF_checked]
  simp only [checkedAction, checkedBranchAction_eq]
  cases sc
  cases ‹Option OFMode› with
  | none => rfl
  | some prior => cases prior <;> cases o <;> rfl

/-- Actual hoist entry correspondence for every callback family and reader.
No recursive callback or successful-run premise is used. -/
theorem modifiedKnotF_atomicHoist (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : AtomicHoist)
    (sc : ElabScope) :
    modifiedKnotF C k (.hoist a.expr) sc = atomicHoistAction C a := by
  change hoistWith C (ElabAgree.callBodyRec C k) a.expr sc = _
  cases a with
  | num n => rw [AtomicHoist.expr, Correctness.Lowering.Sim.hoist_num]; rfl
  | name x => rfl
  | bool b => rfl
  | env key => rfl

/-- The concrete tuple refusal is the complete modified functional action. -/
theorem modifiedKnotF_tupleHoist (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.tuple args)) sc = tupleHoistAction C args := by
  rfl

/-- Concrete unchecked execution: the actual preprocessing descent is proved,
not supplied by this action's caller. Final shared-rank reconciliation remains. -/
def uncheckedAction (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.unchecked ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.stmt (.unchecked ss)) :=
  uncheckedActionWith C ss sc
    (fun out s run member =>
      UncheckedNegationEntryV2.unchecked_child_rank C sc ss out s run member) recur

/-- Whole-action correspondence includes actual preprocessing failure, changed
child reader, sequential effects, successful context restoration and errors. -/
theorem modifiedKnotF_unchecked (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    modifiedKnotF C k (.stmt (.unchecked ss)) sc =
      uncheckedAction C ss sc (fun i sc' _ => k i sc') := by
  funext st memo
  change knotF C k (.stmt (.unchecked ss)) sc st memo = _
  rw [ElabAgree.StmtConditional.knotF_unchecked]
  unfold uncheckedAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts ss with
  | error err => rfl
  | ok out =>
    dsimp only
    rw [sequenceMembers_eq C out (fun s => k (.stmt s))]
    rfl

omit [FreshNames] in
/-- The upstream specialization changes only proof witnesses, preserving the
existing downstream action for every restricted callback family. -/
theorem uncheckedBranchAction_eq (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.unchecked ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    uncheckedBranchAction C ss sc recur = uncheckedAction C ss sc recur := by
  rfl

/-- The actual modified functional's entire unchecked action is implemented
upstream without a downstream correctness import or a caller descent premise. -/
theorem modifiedKnotF_uncheckedBranch (C : Contract) (ss : List RawStmt)
    (sc : ElabScope) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    modifiedKnotF C k (.stmt (.unchecked ss)) sc =
      uncheckedBranchAction C ss sc (fun i sc' _ => k i sc') := by
  rw [uncheckedBranchAction_eq]
  exact modifiedKnotF_unchecked C ss sc k

/-- Keep the production structural wrapper for arbitrary size expressions. -/
theorem modifiedKnotF_newArr (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy) (n : RawExpr) :
    modifiedKnotF C k (.hoist (.newArr T n)) =
      allocationWithSize C T ((ElabAgree.callBodyRec C k).hoist n) := by
  rfl

/-- A call operand routes through the actual wrapper to the hoist callback. -/
theorem callBodyRec_hoist_call (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr) :
    (ElabAgree.callBodyRec C k).hoist (.call f args) = k (.hoist (.call f args)) := by
  change ElabHoist.namedStructural C _ _ _ (.call f args) = _
  exact ElabHoist.namedStructural_call C _ _ _ f args

/-- Whole-action correspondence at the actual descended call operand. -/
theorem modifiedKnotF_allocationCall (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy)
    (f : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.newArr T (.call f args))) sc =
      allocationCallAction C T f args sc (fun i sc' _ => k i sc') := by
  rw [modifiedKnotF_newArr, callBodyRec_hoist_call]
  rfl

/-- The real call-return wrapper and core refuse function-value tuple targets
without invoking any callback, for all reader and state inputs. -/
theorem modifiedKnotF_callValueTargets (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (resNew selfFrame : Bool) :
    modifiedKnotF C k (.callRet callValueName args res w true false resNew selfFrame) =
      callValueTargetsAction C args := by
  funext sc st memo
  cases args <;> rfl


local macro "terminal_prefix " c:term " at " s:term " using " h:term : tactic =>
  `(tactic| (have hmap {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
                RawStmt.mapExprsM f $s = pure $s := rfl
             have hbytes (Γ : ECtx) : bytesStmt $c Γ $s = pure $s := rfl
             have lift_pure {β : Type} (x : β) :
                ElabM.lift (pure x) = (pure x : ElabM β) := rfl
             funext sc st memo
             simp [hmap, hbytes, lift_pure, elabStmtPWith, RawStmt.exprs, ($h)]
             rfl))

private theorem revert_prefix (C : Contract) (rc : ElabRec C)
    (hh : rc.hoistStmt .revert = pure ([], .revert)) :
    elabStmtPWith C rc .revert = rc.elabStmt1 .revert := by
  terminal_prefix C at RawStmt.revert using hh

private theorem assumeFalse_prefix (C : Contract) (rc : ElabRec C)
    (hh : rc.hoistStmt .assumeFalse = pure ([], .assumeFalse)) :
    elabStmtPWith C rc .assumeFalse = rc.elabStmt1 .assumeFalse := by
  terminal_prefix C at RawStmt.assumeFalse using hh

private theorem revertMsg_prefix (C : Contract) (rc : ElabRec C) (message : String)
    (hh : rc.hoistStmt (.revertMsg message) = pure ([], .revertMsg message)) :
    elabStmtPWith C rc (.revertMsg message) = rc.elabStmt1 (.revertMsg message) := by
  terminal_prefix C at (RawStmt.revertMsg message) using hh

private theorem terminalStatement_prefix (C : Contract) (rc : ElabRec C)
    (a : TerminalStatement)
    (hh : rc.hoistStmt a.raw = pure ([], a.raw)) :
    elabStmtPWith C rc a.raw = rc.elabStmt1 a.raw := by
  cases a with
  | revert => exact revert_prefix C rc hh
  | assumeFalse => exact assumeFalse_prefix C rc hh
  | revertMsg message => exact revertMsg_prefix C rc message hh

/-- Actual preprocessing and dispatch of terminal leaves, as complete actions. -/
theorem modifiedKnotF_terminalStatement (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : TerminalStatement) :
    modifiedKnotF C k (.stmt a.raw) = terminalStatementAction C a := by
  have entry : modifiedKnotF C k (.stmt a.raw) =
      elabStmtPClosedWith C (ElabAgree.callBodyRec C k) a.raw := by
    cases a <;> rfl
  rw [entry]
  unfold elabStmtPClosedWith
  rw [terminalStatement_prefix C _ a (by cases a <;> rfl)]
  cases a <;> rfl


/-- Whole-action field correspondence retains the actual structural base wrapper. -/
theorem modifiedKnotF_field (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : RawExpr) (f : String) :
    modifiedKnotF C k (.hoist (.field a f)) =
      fieldWithBase C f ((ElabAgree.callBodyRec C k).hoist a) := by
  rfl

/-- The field's call operand uses the descended callback without changing its action. -/
theorem modifiedKnotF_fieldCall (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f g : String)
    (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.field (.call g args) f)) sc =
      fieldCallAction C f g args sc (fun i sc' _ => k i sc') := by
  rw [modifiedKnotF_field, callBodyRec_hoist_call]
  rfl


/-- All named-argument guards and the reordered request match the actual functional. -/
theorem modifiedKnotF_named (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String)
    (ns : List String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.named f ns args)) sc =
      namedAction C f ns args sc (fun i sc' _ => k i sc') := by
  change hoistWith C (ElabAgree.callBodyRec C k) (.named f ns args) sc = _
  have hfold : (liftM (RawExpr.named f ns args).foldConst : ElabM RawExpr) =
      pure (.named f ns args) := rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  rw [callBodyRec_hoist_call]
  unfold namedAction
  dsimp only
  by_cases h1 : ((C.structFields f).map (·.1)).isEmpty = true <;>
    by_cases h2 : (ns.length == ((C.structFields f).map (·.1)).length &&
      ((C.structFields f).map (·.1)).all ns.contains) = true <;>
    by_cases h3 : (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = true <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> rfl

/-- The certified arm erases to the actual modified functional on certified callbacks. -/
theorem modifiedKnotF_namedCertified (C : Contract) (k : CertifiedKnot (OutputBound C))
    (f : String) (ns : List String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C (erase (OutputBound C) k) (.hoist (.named f ns args)) sc =
      (namedCertified C f ns args sc (fun i sc' _ => k i sc')).val :=
  modifiedKnotF_named C (erase (OutputBound C) k) f ns args sc

/-- Actual atomic computation is exactly the value of its constructed certificate. -/
theorem modifiedKnotF_atomicCertified (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : AtomicHoist) (sc : ElabScope) :
    modifiedKnotF C k (.hoist a.expr) sc = (atomicHoistCertified C a sc).val :=
  modifiedKnotF_atomicHoist C k a sc

/-- The actual tuple refusal survives certificate erasure as a complete action. -/
theorem modifiedKnotF_tupleCertified (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.tuple args)) sc = (tupleHoistCertified C args sc).val :=
  modifiedKnotF_tupleHoist C k args sc

/-- Allocation correspondence needs no recursive output invariant on its callbacks. -/
theorem modifiedKnotF_allocationCertified (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy)
    (f : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.newArr T (.call f args))) sc =
      (allocationCallCertified C T f args sc (fun i sc' _ => k i sc')).val :=
  modifiedKnotF_allocationCall C k T f args sc

/-- Actual unary dispatch retains the structural wrapper and its call routing. -/
theorem modifiedKnotF_unaryCall (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : UnOp) (f : String)
    (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.unop op (.call f args))) sc =
      unaryCallAction C op f args sc (fun i sc' _ => k i sc') := by
  change hoistWith C (ElabAgree.callBodyRec C k) (.unop op (.call f args)) sc = _
  rw [Correctness.Lowering.Sim.hoist_unop C _ op _ (by cases op <;> rfl)]
  rw [callBodyRec_hoist_call]
  rfl

/-- The same whole action is retained when smaller callbacks carry certificates. -/
theorem modifiedKnotF_unaryCertified (C : Contract)
    (k : (i : ElabV2.Call) → (sc : ElabScope) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i sc action})
    (op : UnOp) (f : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C (fun i sc' => (k i sc').val) (.hoist (.unop op (.call f args))) sc =
      (unaryCallCertified C op f args sc (fun i sc' _ => k i sc')).val :=
  modifiedKnotF_unaryCall C (fun i sc' => (k i sc').val) op f args sc

/-- Block certification preserves the actual modified functional as a whole action. -/
theorem modifiedKnotF_blockCertified (C : Contract) (ss : List RawStmt)
    (sc : ElabScope) (k : CertifiedKnot (OutputBound C)) :
    modifiedKnotF C (erase (OutputBound C) k) (.stmt (.block ss)) sc =
      (blockCertified C ss sc (fun i scope _ => k i scope)).val :=
  modifiedKnotF_block C ss sc (erase (OutputBound C) k)

/-- The production structural wrapper executes the same field suffix recursively. -/
theorem callBodyRec_hoist_field (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : RawExpr) (f : String) :
    (ElabAgree.callBodyRec C k).hoist (.field a f) =
      fieldWithBase C f ((ElabAgree.callBodyRec C k).hoist a) := by
  change ElabHoist.namedStructural C _ _ _ (.field a f) = _
  rw [ElabHoist.namedStructural_eq]
  rfl

theorem callBodyRec_hoist_fieldPath (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : RawExpr) (fs : List String) :
    (ElabAgree.callBodyRec C k).hoist (fieldPathExpr a fs) =
      fieldPathAction C ((ElabAgree.callBodyRec C k).hoist a) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (ElabAgree.callBodyRec C k).hoist (.field (fieldPathExpr a fs) f) = _
    rw [callBodyRec_hoist_field, ih]
    rfl

/-- Arbitrarily nested field operands retain actual structural callback routing. -/
theorem modifiedKnotF_fieldPath (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (fs : List String) (g : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (fieldPathExpr (.call g args) (f :: fs))) sc =
      fieldPathCallAction C f fs g args sc (fun i scope _ => k i scope) := by
  change modifiedKnotF C k (.hoist (.field (fieldPathExpr (.call g args) fs) f)) sc = _
  rw [modifiedKnotF_field, callBodyRec_hoist_fieldPath, callBodyRec_hoist_call]
  change fieldPathAction C (k (.hoist (.call g args))) (f :: fs) sc =
    fieldPathAction C (fun _ => k (.hoist (.call g args)) sc) (f :: fs) sc
  exact fieldPathAction_congr C _ _ _ sc rfl

/-- Certification erases to the same complete nested-field action. -/
theorem modifiedKnotF_fieldPathCertified (C : Contract)
    (k : CertifiedKnot (OutputBound C)) (f : String) (fs : List String)
    (g : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C (erase (OutputBound C) k)
      (.hoist (fieldPathExpr (.call g args) (f :: fs))) sc =
      (fieldPathCallCertified C f fs g args sc (fun i scope _ => k i scope)).val :=
  modifiedKnotF_fieldPath C (erase (OutputBound C) k) f fs g args sc

/-- Allocation size traversal matches the actual structural wrapper completely. -/
theorem modifiedKnotF_allocationPath (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy) (fs : List String)
    (f : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc =
      allocationPathAction C T fs f args sc (fun i scope _ => k i scope) := by
  rw [modifiedKnotF_newArr, callBodyRec_hoist_fieldPath, callBodyRec_hoist_call]
  apply allocationWithSize_congr
  exact fieldPathAction_congr C _ _ fs sc rfl

/-- The actual allocation-path equation needs no supplied child output invariant. -/
theorem modifiedKnotF_allocationPathCertified (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy) (fs : List String)
    (f : String) (args : List RawExpr) (sc : ElabScope) :
    modifiedKnotF C k (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc =
      (allocationPathCertified C T fs f args sc (fun i scope _ => k i scope)).val :=
  modifiedKnotF_allocationPath C k T fs f args sc

/-- Erasing checked-arm certificates retains the actual whole functional action. -/
theorem modifiedKnotF_checkedCertified (C : Contract) (o : OFMode) (ss : List RawStmt)
    (sc : ElabScope) (k : CertifiedKnot (OutputBound C)) :
    modifiedKnotF C (erase (OutputBound C) k) (.stmt (.checked o ss)) sc =
      (checkedCertified C o ss sc (fun i scope _ => k i scope)).val :=
  modifiedKnotF_checked C o ss sc (erase (OutputBound C) k)

/-- Unchecked certificate erasure preserves preprocessing and the entire action. -/
theorem modifiedKnotF_uncheckedCertified (C : Contract) (ss : List RawStmt)
    (sc : ElabScope) (k : CertifiedKnot (OutputBound C)) :
    modifiedKnotF C (erase (OutputBound C) k) (.stmt (.unchecked ss)) sc =
      (uncheckedCertified C ss sc (fun i scope _ => k i scope)).val :=
  modifiedKnotF_uncheckedBranch C ss sc (erase (OutputBound C) k)

/-- The actual terminal branch equals the certified action for any callbacks. -/
theorem modifiedKnotF_terminalCertified (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (a : TerminalStatement) (sc : ElabScope) :
    modifiedKnotF C k (.stmt a.raw) sc =
      (terminalStatementCertified C a sc).val :=
  congrFun (modifiedKnotF_terminalStatement C k a) sc

end Solidity.ModifiedCallbackClosureV2
