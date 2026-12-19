import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2
import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2
import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Syntax.Elab.UncheckedPublicEntryV2
import Solidity.Correctness.Elab.KnotStable.Hoist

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

/-! Generic hoist arm assemblies at an arbitrary callback family `K`. Statements
and proofs are those of `KnotStable/Hoist.lean` with the knot abstracted; the
fixed-knot statements there are their instances at `knotWith μ C`. -/
namespace Solidity.ModifiedCallbackClosureV2.Generic

open Semantics ElabAgree.HoistConditional ElabKnotLaws.Hoist

/-- Assemble the selected nonrecursive production cases at the measured knot
and its actual entry cutoff. Equality of `.run sc` retains every incoming
context, locals, counter and memo, and the complete success or error result.
No recursive callback or decrease premise is needed in these cases. -/
theorem nonrecursive_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : NonrecursiveDispatch e sc) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  funext st memo
  cases folded_to : e.foldConst with
  | error err =>
    exact foldError_cut_run μ (μ (.hoist e) sc) K
      e sc st memo err folded_to
  | ok folded =>
    cases folded with
    | num n =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.num n) sc st memo folded_to trivial
    | name x =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.name x) sc st memo folded_to trivial
    | bool b =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.bool b) sc st memo folded_to trivial
    | env key =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.env key) sc st memo folded_to trivial
    | tuple es =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.tuple es) sc st memo folded_to trivial
    | call f args =>
      simp only [NonrecursiveDispatch, folded_to] at selected
      obtain ⟨builtin, hash, bad⟩ := selected
      cases kind_eq : HashKind.ofName? f with
      | none => simp only [isHashName, kind_eq, Option.isSome_none, Bool.false_eq_true] at hash
      | some kind =>
        have name_eq : kind.toStr = f := by
          unfold HashKind.ofName? at kind_eq
          split at kind_eq <;> cases kind_eq <;> rfl
        have original : RawExpr.call f args = e := by
          rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
          · exact same
          · cases lit
        subst e
        rw [← name_eq] at builtin bad ⊢
        exact hashBadArity_entry_cut_run μ (μ (.hoist (.call kind.toStr args)) sc)
          K kind args sc st memo builtin bad
    | _ => simp only [NonrecursiveDispatch, folded_to] at selected

attribute [local irreducible] hoistWith

/-- The selected compound-assignment refusal reaches no callback. The guard
is read from the actual folded constructor; all other write cases remain open.
This applies the production write congruence without assuming callback agreement. -/
theorem opAssign_refusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.opAssign _ l _) => l.hasIncDec = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | opAssign op l r =>
      simp only [folded_to] at selected
      have original : RawExpr.opAssign op l r = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.opAssign op l r) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K))
        (.opAssign op l r) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.opAssign op l r) sc st memo
      exact ElabAgree.hoistWith_opAssign_agree C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K))
        (ElabAgree.callBodyRec C K) sc op l r
        (fun pure_target => by simp only [selected, Bool.true_eq_false] at pure_target) st memo
    | _ => simp only [folded_to] at selected

/-- A unary arm with an actual folded numeric operand uses the closed
structural numeric producer. This includes negative constants produced by
folding a different source constructor, without a recursive cut obligation. -/
theorem numericUnary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.unop _ (.num _)) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | unop op a =>
      cases a with
      | num n =>
        funext st memo
        change hoistWith C
          (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)) e sc st memo =
          hoistWith C (ElabAgree.callBodyRec C K) e sc st memo
        exact ElabAgree.hoistWith_unop_agree C _ _ sc e (.num n) op folded_to
          (by rw [ElabAgree.Arithmetic.closed_num_eq, ElabAgree.Arithmetic.closed_num_eq]
              exact ElabAgree.agree_refl _ _) st memo
      | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- Actual builtin decoder calls with the wrong argument count refuse before
any callback. The selected fold, name guard and arity determine the production
branch; no observation or reached-state decrease is supplied by the caller. -/
theorem decodeBadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          (f == "abi.decode" || f == abiDecodeName) = true ∧
          args.length ≠ (if f = "abi.decode" then 2 else 4)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, decoder, bad⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have name : f = "abi.decode" ∨ f = abiDecodeName := by
        simpa only [Bool.or_eq_true, beq_iff_eq] using decoder
      funext st memo
      apply decodeBadArity_entry_cut_run μ (μ (.hoist (.call f args)) sc)
        K f args sc st memo name builtin
      · intro hpublic b ty shape
        apply bad
        simp only [hpublic, ↓reduceIte, shape, List.length_cons, List.length_nil]
      · intro hinternal b ty i n shape
        apply bad
        simp only [hinternal, ↓reduceIte, shape, List.length_cons, List.length_nil]
    | _ => simp only [folded_to] at selected

/-- A builtin ERC-7201 call with one literal namespace performs no callback.
The fold, builtin selection, single argument and bytes recognition are read
from the actual production dispatch before applying the entry equality. -/
theorem erc7201Literal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧ f = "erc7201" ∧
          match args with
          | [arg] => arg.bytesLit?.isSome = true
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, name, literal⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      subst f
      cases args with
      | nil => contradiction
      | cons arg rest =>
        cases rest with
        | cons next rest => contradiction
        | nil =>
          cases bytes : arg.bytesLit? with
          | none => simp only [bytes, Option.isSome_none, Bool.false_eq_true] at literal
          | some bs =>
            funext st memo
            exact erc7201Literal_entry_cut_run μ (μ (.hoist (.call "erc7201" [arg])) sc)
              K arg bs sc st memo builtin bytes
    | _ => simp only [folded_to] at selected

/-- A public decoder with a tuple type refuses before the generated internal
call. Its actual folded shape and builtin guard discharge the entry theorem
without a callback or rank-decrease premise. -/
theorem publicDecodeTuple_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [_, .tuple _]) =>
          sc.funs.all (·.1 != f) = true ∧ f = "abi.decode"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      cases args with
      | nil => simp only [folded_to] at selected
      | cons b rest =>
        cases rest with
        | nil => simp only [folded_to] at selected
        | cons ty rest =>
          cases rest with
          | cons next rest => simp only [folded_to] at selected
          | nil =>
            cases ty with
            | tuple ts =>
              simp only [folded_to] at selected
              obtain ⟨builtin, name⟩ := selected
              subst f
              funext st memo
              exact publicDecode_entry_cut_run μ
                (μ (.hoist (.call "abi.decode" [b, .tuple ts])) sc)
                K b (.tuple ts) sc st memo builtin (by intro impossible; cases impossible)
            | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- The internal decoder refuses four arguments when the offset or length is
not a numeric constructor. The selected production shape supplies the refusal;
no callback observation or rank-decrease premise is needed. -/
theorem internalDecodeMalformed_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧ f = abiDecodeName ∧
          match args with
          | [_, _, .num _, .num _] => False
          | [_, _, _, _] => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, name, malformed⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      subst f
      funext st memo
      apply decodeBadArity_entry_cut_run μ (μ (.hoist (.call abiDecodeName args)) sc)
        K abiDecodeName args sc st memo (Or.inr rfl) builtin
      · intro h
        exact False.elim ((by decide : abiDecodeName ≠ "abi.decode") h)
      · intro _ b ty i n shape
        simp only [shape] at malformed
    | _ => simp only [folded_to] at selected

/-- Unary dispatch over an actual leaf operand uses only the structural
closure and the leaf producer. This preserves name/environment reads and tuple
refusal as well as literals, without any recursive callback or decrease premise. -/
theorem leafUnary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.unop _ a) => match a with
          | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | unop op a =>
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
          ((ElabAgree.callBodyRec C K).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
        cases a <;> simp only [folded_to] at selected
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)) e sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) e sc st memo
      exact ElabAgree.hoistWith_unop_agree C _ _ sc e a op folded_to child st memo
    | _ => simp only [folded_to] at selected

/-- Ordinary binary dispatch with actual leaf operands preserves both
production evaluation orders, capture/refusal and narrow conversion. Power
and short-circuit arms remain separate cases of the eventual full theorem. -/
theorem leafBinary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.binop op a b) => (op == .pow) = false ∧ op.shortCircuits = false ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
      ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
      ((ElabAgree.callBodyRec C K).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
    cases a <;> try contradiction
    case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | binop op a b =>
      simp only [folded_to] at selected
      obtain ⟨ordinary, eager, left, right⟩ := selected
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)) e sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) e sc st memo
      apply ElabAgree.hoistWith_ordinaryBinop_agree C _ _ sc e a b op folded_to ordinary eager
      exact ElabAgree.hoistBinopWith_agree C _ _ sc op a b (child a left) (child b right)
    | _ => simp only [folded_to] at selected

/-- Actual short-circuit dispatch with a leaf left operand and a number, name,
boolean or environment expression on the right needs no generated statement callback: its reached effects test is false.
Other short-circuit inputs remain obligations of the universal Hoist theorem. -/
theorem leafShortCircuit_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.binop op a b) => op.shortCircuits = true ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | binop op a b =>
      simp only [folded_to] at selected
      obtain ⟨short, left, right⟩ := selected
      have original : RawExpr.binop op a b = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.binop op a b) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C
            (ElabV2.cut μ (μ (.hoist (.binop op a b)) sc) K)).hoist a)
          ((ElabAgree.callBodyRec C K).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.binop op a b)) sc) K
          a a sc st memo
        cases a <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      apply ElabAgree.HoistBranchConditional.shortCircuit_at C μ _ _ sc st memo op a b short child
      intro captured st₁ memo₁ reached needed
      cases b <;> try contradiction
      all_goals
        simp only [RawExpr.hasCall, RawExpr.any, Bool.or_self, RawExpr.hasIncDec, hasNarrow,
          checkedNarrow?, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
          Option.isSome_none, powerDataNeeded, Bool.and_false, Bool.false_eq_true] at needed
    | _ => simp only [folded_to] at selected

/-- Actual conditional dispatch with a leaf condition and number, name,
boolean or environment branches has neither a string body nor an effects body.
All other conditional inputs remain part of the unfinished universal theorem. -/
theorem leafConditional_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.ternary c a b) =>
          (match c with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | ternary c a b =>
      simp only [folded_to] at selected
      obtain ⟨condition, left, right⟩ := selected
      have original : RawExpr.ternary c a b = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.ternary c a b) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C
            (ElabV2.cut μ (μ (.hoist (.ternary c a b)) sc) K)).hoist c)
          ((ElabAgree.callBodyRec C K).hoist c) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.ternary c a b)) sc) K
          c c sc st memo
        cases c <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      have noStrings : (hoistWith.stringsOnly a && hoistWith.stringsOnly b) = false := by
        cases a <;> try contradiction
        all_goals rfl
      have noEffects (Γ : ECtx) :
          ElabAgree.HoistBranchConditional.conditionalEffects C sc Γ a b = false := by
        cases a <;> try contradiction
        all_goals cases b <;> try contradiction
        all_goals
          simp only [ElabAgree.HoistBranchConditional.conditionalEffects, RawExpr.hasCall,
            RawExpr.any, Bool.or_self, RawExpr.hasIncDec, hasNarrow, checkedNarrow?,
            Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
            Option.isSome_none, powerDataNeeded, Bool.and_false]
      funext st memo
      apply ElabAgree.HoistBranchConditional.conditional_reached_at C μ _ _ sc st memo c a b
      · intro captured st₁ memo₁ reached body st' memo' branch
        cases branch <;> simp_all only [noStrings, noEffects, Bool.false_eq_true, Bool.true_eq_false]
      · exact child st memo
      · intro captured st₁ memo₁ reached strings effects
        simp only [noEffects, Bool.false_eq_true] at effects
    | _ => simp only [folded_to] at selected

/-- The actual selected address, enum or cast conversion refuses a wrong
argument count before reaching a callback. Selection retains production
priority and shadowing, and the equality retains the complete run result. -/
theorem conversionBadArity_dispatch (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
          (ElabAgree.Conversion.select C sc f args).isSome = true ∧ args.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨conversion, bad⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      cases chosen : ElabAgree.Conversion.select C sc f args with
      | none => simp only [chosen, Option.isSome_none, Bool.false_eq_true] at conversion
      | some arm =>
        funext st memo
        exact ElabAgree.Conversion.conversion_refusal_cut_run C μ
          (μ (.hoist (.call f args)) sc) K sc st memo f args arm chosen bad
    | _ => simp only [folded_to] at selected

/-- Actual field, index and array-allocation dispatch with leaf operands
uses the production basic congruences, including their capture, type checks
and refusals. Recursive operands and the distinct `#array` family remain open. -/
theorem leafAccess_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : let leaf := fun a : RawExpr => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      match e.foldConst with
      | .ok (.field a _) => leaf a
      | .ok (.index a b) => leaf a ∧ leaf b
      | .ok (.newArr _ n) => leaf n
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
        ((ElabAgree.callBodyRec C K).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
    cases a <;> try contradiction
    case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | field a f =>
      simp only [folded_to] at selected
      have original : (RawExpr.field a f) = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.field a f) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.field a f)) sc) K))
        (.field a f) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.field a f) sc st memo
      exact ElabAgree.hoistWith_field_agree C _ _ sc a f (child a selected) st memo
    | index a b =>
      simp only [folded_to] at selected
      have original : (RawExpr.index a b) = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.index a b) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.index a b)) sc) K))
        (.index a b) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.index a b) sc st memo
      exact ElabAgree.hoistWith_index_agree C _ _ sc a b (child a selected.1) (child b selected.2) st memo
    | newArr T n =>
      simp only [folded_to] at selected
      have original : (RawExpr.newArr T n) = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.newArr T n) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.newArr T n)) sc) K))
        (.newArr T n) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.newArr T n) sc st memo
      exact ElabAgree.hoistWith_newArr_agree C _ _ sc T n (child n selected) st memo
    | _ => simp only [folded_to] at selected

/-- Actual builtin byte-prefix calls with an unparsed width, a width outside
1..32, or a wrong argument count refuse before reaching any callback. The
selector reads production guards, without assuming a dynamic-bytes observation. -/
theorem bytesPrefixRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          f.startsWith "#bytesPrefix" = true ∧
          (match (f.drop 12).toNat? with
          | none => True
          | some n => if (0 < n && n ≤ 32) then args.length ≠ 1 else True)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, isPrefix, refused⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call f args)) sc) K))
        (.call f args) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.call f args) sc st memo
      apply ElabAgree.HoistBytesPrefix.bytesPrefixHoist_refusal_cut_run C μ _ _
        sc st memo f args isPrefix builtin
      intro n a ⟨parsed, inRange, singleton, _⟩
      simp only [parsed, inRange, ↓reduceIte] at refused
      exact refused (by simp only [singleton, List.length_cons, List.length_nil])
    | _ => simp only [folded_to] at selected

/-- Actual selected address, enum and cast conversions with one leaf argument
preserve the complete run, including the conversion capture and its refusals.
Argument agreement is derived at the actual parent cutoff; no decrease or
callback observation is assumed. Recursive arguments remain unfinished. -/
theorem leafConversion_dispatch (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [a]) =>
          (ElabAgree.Conversion.select C sc f [a]).isSome = true ∧
          (match a with
          | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
          | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b rest => simp only [folded_to] at selected
        | nil =>
          simp only [folded_to] at selected
          obtain ⟨conversion, leaf⟩ := selected
          have original : RawExpr.call f [a] = e := by
            rcases ElabHoist.foldConst_same_or_lit e (.call f [a]) folded_to with same | lit
            · exact same
            · cases lit
          subst e
          cases chosen : ElabAgree.Conversion.select C sc f [a] with
          | none => simp only [chosen, Option.isSome_none, Bool.false_eq_true] at conversion
          | some arm =>
            funext st memo
            apply ElabAgree.Conversion.knotF_conversion_cut_run_of_argument C μ
              (μ (.hoist (.call f [a])) sc) K sc st memo f [a] arm chosen
            intro arg singleton
            have same : a = arg := by injection singleton
            subst arg
            have leaf_run := leaf_cut_run μ (μ (.hoist (.call f [a])) sc)
              K a a sc st memo
            cases a <;> try contradiction
            case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
            all_goals
              simp only [structural_entry]
              exact leaf_run rfl trivial
    | _ => simp only [folded_to] at selected

/-- Actual builtin byte-prefix calls with a numeric, boolean, environment or
tuple argument refuse for every context. Their dynamic-bytes check is derived
from syntax, not supplied as an observation. Earlier width refusals also agree;
accepted byte-string operands and their recursive callbacks remain unfinished. -/
theorem bytesPrefixTypeRefusal_dispatch (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [a]) => sc.funs.all (·.1 != f) = true ∧
          f.startsWith "#bytesPrefix" = true ∧
          (match a with
          | .num .. | .bool .. | .env .. | .tuple .. => True
          | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b rest => simp only [folded_to] at selected
        | nil =>
          simp only [folded_to] at selected
          obtain ⟨builtin, isPrefix, nonBytes⟩ := selected
          have emptyShape : sameShape [] dynBytesRows = false := by decide
          have notBytes (Γ : ECtx) : dynamicBytesExpr C Γ a = false := by
            cases a <;> simp only at nonBytes
            all_goals
              simp only [dynamicBytesExpr, exprShape, placeShape, widthPath?,
                emptyShape, Bool.false_and]
          have original : RawExpr.call f [a] = e := by
            rcases ElabHoist.foldConst_same_or_lit e (.call f [a]) folded_to with same | lit
            · exact same
            · cases lit
          subst e
          funext st memo
          change hoistWith C
            (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call f [a])) sc) K))
            (.call f [a]) sc st memo =
            hoistWith C (ElabAgree.callBodyRec C K) (.call f [a]) sc st memo
          apply ElabAgree.HoistBytesPrefix.bytesPrefixHoist_refusal_cut_run C μ _ _
            sc st memo f [a] isPrefix builtin
          intro n arg ⟨_, _, singleton, dynamic⟩
          have same : a = arg := by injection singleton
          subst arg
          rw [notBytes] at dynamic
          cases dynamic
    | _ => simp only [folded_to] at selected

/-- Actual modular arithmetic with leaf operands preserves both IR and legacy
argument orders, the modulus check, captures and refusals. Recursive operands
remain obligations of the full Hoist arm; no rank premise is needed here. -/
theorem leafModular_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : let leaf := fun a : RawExpr => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      match e.foldConst with
      | .ok (.modular _ a b k) => leaf a ∧ leaf b ∧ leaf k
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
        ((ElabAgree.callBodyRec C K).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
    cases a <;> try contradiction
    case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | modular op a b k =>
      simp only [folded_to] at selected
      have original : RawExpr.modular op a b k = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.modular op a b k) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.modular op a b k)) sc) K))
        (.modular op a b k) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.modular op a b k) sc st memo
      apply ElabAgree.hoistWith_modular_agree
      · apply ElabAgree.hoistArgsWith_agree
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact child x selected.1
        · exact child x selected.2.1
        · exact child x selected.2.2
      · exact child k selected.2.2
      · apply ElabAgree.hoistArgsWith_agree
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact child x selected.2.1
        · exact child x selected.1
    | _ => simp only [folded_to] at selected

/-- Actual prefix/postfix increment and decrement with a leaf operand preserve
all typed-target checks, captures, narrow checks and refusals. Recursive
operands remain obligations of the full Hoist arm. -/
theorem leafIncDec_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.incDec _ a) => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | incDec op a =>
      simp only [folded_to] at selected
      have original : RawExpr.incDec op a = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.incDec op a) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C
            (ElabV2.cut μ (μ (.hoist (.incDec op a)) sc) K)).hoist a)
          ((ElabAgree.callBodyRec C K).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.incDec op a)) sc)
          K a a sc st memo
        cases a <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.incDec op a)) sc) K))
        (.incDec op a) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.incDec op a) sc st memo
      exact ElabAgree.hoistWith_incDec_agree C _ _ sc op a child st memo
    | _ => simp only [folded_to] at selected

/-- Actual named-initializer refusals reach no reordered callback. The selected
case reads the production field, name-list and effect guards; successful named
initializers and their transformed call remain obligations of the full arm. -/
theorem namedRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.named f ns args) =>
        let fs := (C.structFields f).map (·.1)
        fs.isEmpty = true ∨ (ns.length == fs.length && fs.all ns.contains) = false ∨
          (ns != fs && args.any (·.hasIncDec)) = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | named f ns args =>
      simp only [folded_to] at selected
      have original : RawExpr.named f ns args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.named f ns args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      have agree := ElabAgree.hashNamedHoist_cut_run C μ (μ (.hoist (.named f ns args)) sc)
        K sc st memo f ns args (by
          dsimp only
          intro nonempty names effects
          rcases selected with empty | badNames | badOrder
          · rw [empty] at nonempty
            cases nonempty
          · rw [badNames] at names
            cases names
          · rw [badOrder] at effects
            cases effects)
      simpa only [structural_entry] using agree
    | _ => simp only [folded_to] at selected

/-- A single tuple argument reaches the ordinary hash pipeline, but its production
hoister refuses before bytes capture or result declaration. Thus no callback
rank obligation is introduced, even for effectful expressions inside the tuple. -/
theorem hashTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
        sc.funs.all (·.1 != f) = true ∧ isHashName f = true ∧
          f ≠ "ecrecover" ∧ ∃ ts, args = [.tuple ts]
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, hash, unary, ts, rfl⟩ := selected
      have original : RawExpr.call f [.tuple ts] = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f [.tuple ts]) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      cases kind_eq : HashKind.ofName? f with
      | none => simp only [isHashName, kind_eq, Option.isSome_none, Bool.false_eq_true] at hash
      | some kind =>
        have name_eq : kind.toStr = f := by
          unfold HashKind.ofName? at kind_eq
          split at kind_eq <;> cases kind_eq <;> rfl
        subst f
        let cutoff := μ (.hoist (.call kind.toStr [.tuple ts])) sc
        let k := K
        let cut := ElabV2.cut μ cutoff k
        have child : ElabAgree.Agree sc
            ((ElabAgree.callBodyRec C cut).hoist (.tuple ts))
            ((ElabAgree.callBodyRec C k).hoist (.tuple ts)) := by
          intro st memo
          simp only [structural_entry]
          exact leaf_cut_run μ cutoff k (.tuple ts) (.tuple ts) sc st memo rfl trivial
        have refused (out : SProg C × RawExpr) :
            ¬ ElabAgree.Out sc ((ElabAgree.callBodyRec C cut).hoist (.tuple ts)) out := by
          rintro ⟨st, memo, st', memo', success⟩
          rw [structural_entry] at success
          change hoistWith C (ElabAgree.callBodyRec C cut) (.tuple ts) sc st memo = _ at success
          unfold hoistWith at success
          change Except.error _ = Except.ok _ at success
          cases success
        funext st memo
        change knotF C cut (.hoist (.call kind.toStr [.tuple ts])) sc st memo =
          knotF C k (.hoist (.call kind.toStr [.tuple ts])) sc st memo
        rw [hash_entry_run _ _ _ _ _ _ builtin, hash_entry_run _ _ _ _ _ _ builtin]
        exact ElabAgree.hoistHashWith_single_agree C
          (ElabAgree.callBodyRec C cut).hoist (ElabAgree.callBodyRec C k).hoist
          (ElabAgree.callBodyRec C cut).abiMemBytes (ElabAgree.callBodyRec C k).abiMemBytes
          (ElabAgree.callBodyRec C cut).elabStmtsP (ElabAgree.callBodyRec C k).elabStmtsP
          sc kind.toStr (.tuple ts) unary child
          (fun out success => (refused out success).elim)
          (fun out _ _ success _ _ => (refused out success).elim) st memo
    | _ => simp only [folded_to] at selected

/-- Empty selector/signature/encodeCall arguments are refused by actual selector
preparation, before receiver effects, hoisting or encoding can call the knot. -/
theorem selectorEmptyRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f []) =>
        sc.funs.all (·.1 != f) = true ∧
          (f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
            f = "abi.encodeCall")
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | cons a rest => simp only [folded_to] at selected
      | nil =>
        simp only [folded_to] at selected
        obtain ⟨builtin, route⟩ := selected
        have original : RawExpr.call f [] = e := by
          rcases ElabHoist.foldConst_same_or_lit e (.call f []) folded_to with same | lit
          · exact same
          · cases lit
        subst e
        funext st memo
        change knotF C _ (.hoist (.call f [])) sc st memo =
          knotF C _ (.hoist (.call f [])) sc st memo
        generalize K = k
        generalize ElabV2.cut μ (μ (.hoist (.call f [])) sc) k = cut
        rw [selector_entry_run _ _ _ _ _ _ route builtin,
          selector_entry_run _ _ _ _ _ _ route builtin]
        simp only [selectorPreparation, bind_assoc]
        apply bind_run sc st memo _ _ _ _ rfl
        intro Γ s m _
        have empty : encodeSelector? C Γ f [] = .ok none := by
          rcases route with rfl | rfl | rfl <;> rfl
        simp only [empty]
        change ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m =
          ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m
        simp only [pure_bind]
        exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A nonempty `abi.encodeCall` with a wrong argument count is refused by
actual selector preparation before function resolution or argument effects. -/
theorem selectorCallBadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (_ :: rest)) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧ rest.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        simp only [folded_to] at selected
        obtain ⟨builtin, rfl, bad⟩ := selected
        have original : RawExpr.call "abi.encodeCall" (a :: rest) = e := by
          rcases ElabHoist.foldConst_same_or_lit e
              (.call "abi.encodeCall" (a :: rest)) folded_to with same | lit
          · exact same
          · cases lit
        subst e
        funext st memo
        change knotF C _ (.hoist (.call "abi.encodeCall" (a :: rest))) sc st memo =
          knotF C _ (.hoist (.call "abi.encodeCall" (a :: rest))) sc st memo
        generalize K = k
        generalize ElabV2.cut μ (μ (.hoist (.call "abi.encodeCall" (a :: rest))) sc) k = cut
        rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin,
          selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin]
        simp only [selectorPreparation, bind_assoc]
        apply bind_run sc st memo _ _ _ _ rfl
        intro Γ s m _
        have refused : encodeSelector? C Γ "abi.encodeCall" (a :: rest) = .ok none := by
          cases rest with
          | nil => rfl
          | cons b tail =>
            cases tail with
            | nil => exact (bad rfl).elim
            | cons c tail => rfl
        simp only [refused]
        change ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m =
          ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m
        simp only [pure_bind]
        exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A two-argument `abi.encodeCall` whose callee is neither a name nor a
field is refused before function resolution, receiver handling or effects. -/
theorem selectorCallCalleeRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [g, _]) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧
          (match g with | .name _ | .field _ _ => False | _ => True)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons g rest =>
        cases rest with
        | nil => simp only [folded_to] at selected
        | cons t tail =>
          cases tail with
          | cons a rest => simp only [folded_to] at selected
          | nil =>
            simp only [folded_to] at selected
            obtain ⟨builtin, rfl, bad⟩ := selected
            have original : RawExpr.call "abi.encodeCall" [g, t] = e := by
              rcases ElabHoist.foldConst_same_or_lit e
                  (.call "abi.encodeCall" [g, t]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            funext st memo
            change knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo =
              knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo
            generalize K = k
            generalize ElabV2.cut μ (μ (.hoist (.call "abi.encodeCall" [g, t])) sc) k = cut
            rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin,
              selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin]
            simp only [selectorPreparation, bind_assoc]
            apply bind_run sc st memo _ _ _ _ rfl
            intro Γ s m _
            have refused : encodeSelector? C Γ "abi.encodeCall" [g, t] =
                .error "abi.encodeCall(f, …): f a function of the contract or a function value" := by
              cases g <;> first | exact bad.elim | rfl
            simp only [refused]
            change ((throw "abi.encodeCall(f, …): f a function of the contract or a function value"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m =
              ((throw "abi.encodeCall(f, …): f a function of the contract or a function value"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m
            exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A two-argument `abi.encodeCall` whose field receiver is boolean or tuple
is refused before receiver handling or effects. -/
theorem selectorCallFieldRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [g, _]) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧
          (match g with
            | .field (.bool _) _ | .field (.tuple _) _ => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons g rest =>
        cases rest with
        | nil => simp only [folded_to] at selected
        | cons t tail =>
          cases tail with
          | cons a rest => simp only [folded_to] at selected
          | nil =>
            simp only [folded_to] at selected
            obtain ⟨builtin, rfl, bad⟩ := selected
            have original : RawExpr.call "abi.encodeCall" [g, t] = e := by
              rcases ElabHoist.foldConst_same_or_lit e
                  (.call "abi.encodeCall" [g, t]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            funext st memo
            change knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo =
              knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo
            generalize K = k
            generalize ElabV2.cut μ (μ (.hoist (.call "abi.encodeCall" [g, t])) sc) k = cut
            rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin,
              selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin]
            simp only [selectorPreparation, bind_assoc]
            apply bind_run sc st memo _ _ _ _ rfl
            intro Γ s m _
            have member : extMember? C Γ g = none := by
              cases g with
              | field r f =>
                cases r <;> try contradiction
                all_goals
                  simp only [extMember?]
                  split
                  · simp only [extRecv?, synth, pure, Except.pure, Option.map]
                  · rfl
              | _ => contradiction
            have refused : encodeSelector? C Γ "abi.encodeCall" [g, t] =
                .error "abi.encodeCall: an external function member is required" := by
              cases g with
              | field r f =>
                unfold encodeSelector?
                split <;> simp_all
                obtain ⟨rfl, rfl⟩ := ‹r.field f = _ ∧ t = _›
                simp_all
                rfl
              | _ => contradiction
            simp only [refused]
            change ((throw "abi.encodeCall: an external function member is required"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m =
              ((throw "abi.encodeCall: an external function member is required"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m
            exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A builtin ERC-7201 call with the wrong argument count refuses before
literal recognition or the synthesized expression can invoke a callback. -/
theorem erc7201BadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          f = "erc7201" ∧ args.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, rfl, bad⟩ := selected
      have original : RawExpr.call "erc7201" args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call "erc7201" args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      exact erc7201_entry_cut_run μ (μ (.hoist (.call "erc7201" args)) sc)
        K args sc st memo builtin (by
          intro a shape
          subst args
          exact (bad rfl).elim)
    | _ => simp only [folded_to] at selected

/-- Packed encoding and concatenation preserve a single tuple through their
actual preprocessing; its hoister refuses before encoding or contained effects. -/
theorem packedTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [.tuple _]) => sc.funs.all (·.1 != f) = true ∧
          (f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b tail => simp only [folded_to] at selected
        | nil =>
          cases a with
          | tuple ts =>
            simp only [folded_to] at selected
            obtain ⟨builtin, route⟩ := selected
            have original : RawExpr.call f [.tuple ts] = e := by
              rcases ElabHoist.foldConst_same_or_lit e (.call f [.tuple ts]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            have refused (K : ElabAgree.DecodeKnot C) :
                (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
                  throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
              funext scope st memo
              rw [structural_entry]
              change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
              unfold hoistWith
              rfl
            have args_refused (K : ElabAgree.DecodeKnot C) :
                (ElabAgree.callBodyRec C K).hoistArgs [.tuple ts] =
                  throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
              change hoistArgsWith C (ElabAgree.callBodyRec C K).hoist [.tuple ts] = _
              rw [hoistArgsWith, refused]
              rfl
            have inputs : ((encodeInputs [.tuple ts]).map fun (a : RawExpr) =>
                if a.bytesLit?.isSome then .num 0 else a) = [.tuple ts] := rfl
            funext st memo
            change knotF C _ (.hoist (.call f [.tuple ts])) sc st memo =
              knotF C _ (.hoist (.call f [.tuple ts])) sc st memo
            rw [packed_entry_run _ _ _ _ _ _ route builtin,
              packed_entry_run _ _ _ _ _ _ route builtin]
            simp only [packedEntry, inputs, bind_assoc]
            apply bind_run sc st memo _ _ _ _ rfl
            intro marks s m _
            rw [args_refused, args_refused]
            exact ElabAgree.agree_throw_bind _ _ _ s m
          | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- Instance at the measured modified knot: the selected nonrecursive hoist
cases discharge `modified_stable_of_arms`'s hoist premise there. -/
theorem modified_nonrecursive_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : NonrecursiveDispatch e sc) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (ElabV2.fix μ (modifiedKnotF C))) (.hoist e)).run sc =
      (knotF C (ElabV2.fix μ (modifiedKnotF C)) (.hoist e)).run sc :=
  nonrecursive_dispatch μ (ElabV2.fix μ (modifiedKnotF C)) e sc selected

end Solidity.ModifiedCallbackClosureV2.Generic
