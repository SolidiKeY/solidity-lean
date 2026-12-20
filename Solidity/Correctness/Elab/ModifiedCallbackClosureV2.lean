import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2
import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2
import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Syntax.Elab.UncheckedPublicEntryV2
import Solidity.Correctness.Elab.KnotStable.HoistCallValueRefusal
import Solidity.Correctness.Elab.KnotStable.HoistStructRefusal
import Solidity.Correctness.Elab.KnotStable.HoistCallAssembly
import Solidity.Correctness.Elab.KnotStable.StmtArmConditional
import Solidity.Correctness.Elab.KnotStable.CallArmConditional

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

namespace Solidity.ModifiedCallbackClosureV2.Generic

open Semantics ElabAgree.HoistConditional ElabKnotLaws.Hoist

/-- The tuple refusal message of the structural hoister. -/
abbrev tupleRefusal : String :=
  "a tuple is the right-hand side of a tuple assignment or of a `return`"

/-- Hoisting a tuple refuses through the record of any knot, as an action. -/
theorem tuple_hoist_refused {C : Contract} [FreshNames] (K : ElabAgree.DecodeKnot C)
    (ts : List RawExpr) :
    (ElabAgree.callBodyRec C K).hoist (.tuple ts) = throw tupleRefusal := by
  funext scope st memo
  rw [structural_entry]
  change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
  unfold hoistWith
  rfl

/-- Hoisting an argument list headed by a tuple refuses through the record of any knot. -/
theorem tuple_head_args_refused {C : Contract} [FreshNames] (K : ElabAgree.DecodeKnot C)
    (ts tail : List RawExpr) :
    (ElabAgree.callBodyRec C K).hoistArgs (.tuple ts :: tail) = throw tupleRefusal := by
  change hoistArgsWith C (ElabAgree.callBodyRec C K).hoist (.tuple ts :: tail) = _
  rw [hoistArgsWith, tuple_hoist_refused]
  rfl

/-- Hoisting a single tuple argument list refuses through the record of any knot. -/
theorem tuple_args_refused {C : Contract} [FreshNames] (K : ElabAgree.DecodeKnot C)
    (ts : List RawExpr) :
    (ElabAgree.callBodyRec C K).hoistArgs [.tuple ts] = throw tupleRefusal :=
  tuple_head_args_refused K ts []

/-- Packed encoding and concatenation of a single tuple refuse before encoding or
contained effects, at any knot. -/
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
  split at selected
  · rename_i f ts folded_to
    obtain ⟨builtin, route⟩ := selected
    obtain rfl := folded_call folded_to
    have inputs : ((encodeInputs [.tuple ts]).map fun (a : RawExpr) =>
        if a.bytesLit?.isSome then .num 0 else a) = [.tuple ts] := rfl
    funext st memo
    change knotF C _ (.hoist (.call f [.tuple ts])) sc st memo =
      knotF C _ (.hoist (.call f [.tuple ts])) sc st memo
    rw [packed_entry_run _ _ _ _ _ _ route builtin, packed_entry_run _ _ _ _ _ _ route builtin]
    simp only [packedEntry, inputs, bind_assoc]
    apply bind_run sc st memo _ _ _ _ rfl
    intro marks s m _
    rw [tuple_args_refused, tuple_args_refused]
    exact ElabAgree.agree_throw_bind _ _ _ s m
  · exact selected.elim

/-- Standard encoding of one tuple runs alike over any two records whose argument
hoisters both refuse that tuple: the refusal precedes encoding and effects. -/
theorem standard_tuple_run {C : Contract} [FreshNames] (rc rd : ElabRec C)
    (ts : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != "abi.encode") = true)
    (hc : rc.hoistArgs [.tuple ts] = throw tupleRefusal)
    (hd : rd.hoistArgs [.tuple ts] = throw tupleRefusal) :
    hoistWith C rc (.call "abi.encode" [.tuple ts]) sc st memo =
      hoistWith C rd (.call "abi.encode" [.tuple ts]) sc st memo := by
  have fold : (liftM (RawExpr.call "abi.encode" [.tuple ts]).foldConst : ElabM RawExpr) =
      pure (.call "abi.encode" [.tuple ts]) := rfl
  have reader (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have names : ("abi.encode".startsWith "#bytesPrefix" = false) ∧
      (("abi.encode" == "erc7201") = false) ∧ (isHashName "abi.encode" = false) ∧
      (("abi.encode" == "abi.encodeWithSelector" || "abi.encode" == "abi.encodeWithSignature" ||
        "abi.encode" == "abi.encodeCall") = false) ∧
      (("abi.encode" == "abi.encode" || "abi.encode" == "abi.encodePacked" ||
        "abi.encode" == "string.concat" || "abi.encode" == "bytes.concat") = true) := by
    refine ⟨by decide, by decide, rfl, by decide, by decide⟩
  obtain ⟨hp, he, hh, hs, ha⟩ := names
  unfold hoistWith
  rw [fold]
  simp -zeta only [pure_bind]
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
    ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo
  rw [reader, reader]
  simp -zeta only [builtin, hp, he, hh, hs, ha, Bool.true_and,
    Bool.false_eq_true, if_false, if_true, bind_pure]
  change ((abiMarks C [.tuple ts] >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
    ((abiMarks C [.tuple ts] >>= _) : ElabM (SProg C × RawExpr)) sc st memo
  apply bind_run sc st memo _ _ _ _ rfl
  intro marks s m _
  change ((rc.hoistArgs [.tuple ts] >>= _) : ElabM (SProg C × RawExpr)) sc s m =
    ((rd.hoistArgs [.tuple ts] >>= _) : ElabM (SProg C × RawExpr)) sc s m
  rw [hc, hd]
  exact ElabAgree.agree_throw_bind _ _ _ s m

/-- Standard encoding of a single tuple refuses before encoding or contained
effects, at any knot. -/
theorem standardTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [.tuple _]) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encode"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected
  · rename_i f ts folded_to
    obtain ⟨builtin, rfl⟩ := selected
    obtain rfl := folded_call folded_to
    funext st memo
    exact standard_tuple_run _ _ ts sc st memo builtin
      (tuple_args_refused _ ts) (tuple_args_refused _ ts)
  · exact selected.elim

/-- A tuple selector refuses in the actual selector hoist before remaining
arguments, marks, encoding or contained effects, at any knot. -/
theorem selectorTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (.tuple _ :: _)) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encodeWithSelector"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected
  · rename_i f ts rest folded_to
    obtain ⟨builtin, rfl⟩ := selected
    obtain rfl := folded_call folded_to
    have receiver (k : ElabAgree.DecodeKnot C) :
        selectorReceiver k "abi.encodeWithSelector" (.tuple ts :: rest) = pure [] := by
      cases rest <;> rfl
    funext st memo
    change knotF C _ (.hoist (.call "abi.encodeWithSelector" (.tuple ts :: rest))) sc st memo =
      knotF C _ (.hoist (.call "abi.encodeWithSelector" (.tuple ts :: rest))) sc st memo
    rw [selector_entry_run _ _ _ _ _ _ (Or.inl rfl) builtin,
      selector_entry_run _ _ _ _ _ _ (Or.inl rfl) builtin]
    simp only [selectorPreparation, bind_assoc]
    apply bind_run sc st memo _ _ _ _ rfl
    intro Γ s m _
    change ((pure (some (RawExpr.tuple ts, rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m =
      ((pure (some (RawExpr.tuple ts, rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m
    simp only [pure_bind, receiver, stripEncodeSelector, bind_assoc]
    rw [tuple_hoist_refused, tuple_hoist_refused]
    exact ElabAgree.agree_throw_bind _ _ _ s m
  · exact selected.elim

end Solidity.ModifiedCallbackClosureV2.Generic

/-! Generic single-arm hoist refusals at an arbitrary knot, from the small
`KnotStable/Hoist*Refusal` files with the knot abstracted. -/
namespace Solidity.ModifiedCallbackClosureV2.GenericRefusal

open Semantics ElabAgree.HoistConditional ElabAgree.HoistFunctionValue

attribute [local irreducible] hoistWith

/-- Opening a tuple as a slice view refuses at every scope. -/
theorem tuple_slice_noopen [FreshNames] (sc : ElabScope) (ts : List RawExpr)
    (out : SliceView × List RawStmt) :
    ¬ ElabAgree.Out sc (ElabAgree.sliceDecodeOpen (.tuple ts)) out := by
  intro ho
  obtain ⟨fresh, _, opened⟩ := ElabAgree.sliceDecodeOpen_origin sc (.tuple ts) out ho
  simp [inlineSliceOpen] at opened

/-- The slice opening prefix of a tuple view refuses through any record. -/
theorem tuple_slice_noprefix {C : Contract} [FreshNames] (rc : ElabRec C) (sc : ElabScope)
    (ts : List RawExpr) : ∀ out, ¬ ElabAgree.Out sc (ElabAgree.sliceDecodePrefix C rc (.tuple ts)) out := by
  intro out ho
  unfold ElabAgree.sliceDecodePrefix at ho
  obtain ⟨opened, hopen, _⟩ := ElabAgree.Out.bind ho
  exact tuple_slice_noopen sc ts opened hopen

/-- The dedicated bytes-index arm refuses its tuple base before capture,
index processing or the generated byte expression, preserving the complete run. -/
theorem bytesIndexTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#bytesIndex" [.tuple _, .num _, .num _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts i n folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#bytesIndex" [.tuple ts, .num i, .num n]) sc st memo =
    hoistWith C _ (.call "#bytesIndex" [.tuple ts, .num i, .num n]) sc st memo
  apply ElabAgree.hoistWith_bytesIndex_agree C _ _ sc (.tuple ts) (.num i) n
  · intro s m
    rw [Generic.tuple_hoist_refused, Generic.tuple_hoist_refused]
  · intro s m
    simp only [ElabAgree.Arithmetic.closed_num_eq]
  · intro bh ih bc ic hb _ _ _
    rcases hb with ⟨s, m, s', m', h⟩
    rw [Generic.tuple_hoist_refused] at h
    cases h

/-- The dedicated bytes-index arm preserves the shared numeric-base capture,
including its errors and returned state, then refuses its tuple index before
byte extraction or evaluation of tuple-contained effects. -/
theorem bytesIndexTupleIndexRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#bytesIndex" [.num _, .tuple _, .num _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i b ts n folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#bytesIndex" [.num b, .tuple ts, .num n]) sc st memo =
    hoistWith C _ (.call "#bytesIndex" [.num b, .tuple ts, .num n]) sc st memo
  apply ElabAgree.hoistWith_bytesIndex_agree C _ _ sc (.num b) (.tuple ts) n
  · intro s m
    simp only [ElabAgree.Arithmetic.closed_num_eq]
  · intro s m
    rw [Generic.tuple_hoist_refused, Generic.tuple_hoist_refused]
  · intro bh ih bc ic _ hi _ _
    rcases hi with ⟨s, m, s', m', h⟩
    rw [Generic.tuple_hoist_refused] at h
    cases h

/-- A call through a value refuses before any callback when it names no callee,
or when its callee is a numeral or boolean literal, which is a function value in
no context. Every reached-site premise of the landed `#callValue` producer is
vacuous then, so the cutoff and the measured knot agree on the complete run for
arbitrary (possibly recursive) arguments. Function-valued callees remain open. -/
theorem callValueRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => f = callValueName ∧ lookupBy callValueName C.enums = none ∧
          (sc.funs.all (·.1 != callValueName) && !(C.structFields callValueName).isEmpty) = false ∧
          match args with
          | [] | .num _ :: _ | .bool _ :: _ => True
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
      obtain ⟨rfl, enums, struct, callee⟩ := selected
      obtain rfl := Generic.folded_call folded_to
      funext st memo
      have literal : ∀ h rest, args = h :: rest → ∀ Γ, fnTyOfExpr C Γ h = none := by
        intro h rest hargs Γ
        subst hargs
        cases h <;> simp only at callee <;>
          simp only [fnTyOfExpr, extMember?, widthPath?, Option.bind_eq_bind, Option.bind_none]
      refine (callValue_cut_run C μ (μ (.hoist (.call callValueName args)) sc) K
        sc st memo args (Entry.callValue C sc args enums struct) ?_ ?_ ?_ ?_ ?_).symm
      · intro b hb; subst hb; simp only at callee
      · intro b _ _ _ _ _ hb; subst hb; simp only at callee
      · intro g rest hg; subst hg; simp only at callee
      · intro h rest _ _ ty _ _ _ hargs _ hty
        rw [literal h rest hargs] at hty; cases hty
      · intro h rest _ _ ty _ _ _ _ _ hargs _ hty
        rw [literal h rest hargs] at hty; cases hty
    | _ => simp only [folded_to] at selected

/-- The dedicated slice-at arm preserves shared fresh capture, including
its errors and resulting state, then refuses a tuple view before any recursive
callback or evaluation of tuple-contained or index effects. -/
theorem sliceAtTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceAt" [.tuple _, _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts k folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#sliceAt" [.tuple ts, k]) sc st memo =
    hoistWith C _ (.call "#sliceAt" [.tuple ts, k]) sc st memo
  apply ElabAgree.hoistWith_sliceAt_agree C _ _ sc (.tuple ts) k
  · intro opened ho
    exact (tuple_slice_noopen sc ts opened ho).elim
  · intro out ho
    exact (tuple_slice_noprefix _ sc ts out ho).elim

/-- The dedicated slice-copy arm preserves shared fresh capture, including
its errors and resulting state, then refuses a tuple view before any recursive
callback or evaluation of tuple-contained effects. -/
theorem sliceCopyTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceCopy" [.tuple _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#sliceCopy" [.tuple ts]) sc st memo =
    hoistWith C _ (.call "#sliceCopy" [.tuple ts]) sc st memo
  apply ElabAgree.hoistWith_sliceCopy_agree C _ _ sc (.tuple ts)
  · intro t opened _ hopen
    change Except.error "internal: a slice descriptor" = Except.ok opened at hopen
    contradiction
  · intro t opened P Γ E p L j r copy hopen
    change Except.error "internal: a slice descriptor" = Except.ok opened at hopen
    contradiction

/-- The dedicated slice-decode arm preserves shared fresh capture, including
its errors and resulting state, then refuses a tuple view before any recursive
callback or evaluation of tuple-contained or trailing-argument effects. -/
theorem sliceDecodeTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceDecode" (.tuple _ :: _)) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts rest folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#sliceDecode" (.tuple ts :: rest)) sc st memo =
    hoistWith C _ (.call "#sliceDecode" (.tuple ts :: rest)) sc st memo
  apply ElabAgree.hoistWith_sliceDecode_agree C _ _ sc (.tuple ts) rest
  · intro opened ho
    exact (tuple_slice_noopen sc ts opened ho).elim
  · intro out ho
    exact (tuple_slice_noprefix _ sc ts out ho).elim

/-- The dedicated slice-length arm preserves shared fresh capture, including
its errors and resulting state, then refuses a tuple view before any recursive
callback or evaluation of tuple-contained effects. -/
theorem sliceLengthTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.tuple _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#sliceLength" [.tuple ts]) sc st memo =
    hoistWith C _ (.call "#sliceLength" [.tuple ts]) sc st memo
  apply ElabAgree.hoistWith_sliceLength_agree C _ _ sc (.tuple ts)
  · intro opened ho
    exact (tuple_slice_noopen sc ts opened ho).elim
  · intro out ho
    exact (tuple_slice_noprefix _ sc ts out ho).elim

/-- A builtin struct literal with the wrong number of arguments refuses before
any field is hoisted, for arbitrary (possibly recursive) arguments. The guards
are the production call routing that reaches the struct arm: no dedicated shape,
no bytes literal, no earlier builtin, no conversion, and an unshadowed struct.
The struct's own reached-site premise is vacuous at a wrong arity, so no
callback or decrease premise is needed; matching arities remain open. -/
theorem structBadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
        ElabAgree.Conversion.dedicated f args = false ∧ (RawExpr.call f args).bytesLit? = none ∧
          (sc.funs.all (·.1 != f) && ElabAgree.Conversion.earlierBuiltin f) = false ∧
          ElabAgree.Conversion.select C sc f args = none ∧
          (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true ∧
          (C.structFields f).length ≠ args.length
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨generic, bytes, earlier, conversion, hstruct, bad⟩ := selected
      obtain rfl := Generic.folded_call folded_to
      funext st memo
      exact (struct_entry_cut_run μ (μ (.hoist (.call f args)) sc) K
        f args sc st memo generic bytes earlier conversion hstruct
        (fun same => absurd (beq_iff_eq.mp same) bad)).symm
    | _ => simp only [folded_to] at selected

/-- The dedicated slice-index arm refuses its tuple index before capture,
length processing or offset addition, at any knot. -/
theorem sliceIndexTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceIndex" [_, .num _, .tuple _, _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i off n ts past folded_to
  obtain rfl := Generic.folded_call folded_to
  funext st memo
  change hoistWith C _ (.call "#sliceIndex" [off, .num n, .tuple ts, past]) sc st memo =
    hoistWith C _ (.call "#sliceIndex" [off, .num n, .tuple ts, past]) sc st memo
  apply ElabAgree.hoistWith_sliceIndex_agree C _ _ sc off (.num n) (.tuple ts) past
  · intro s m
    rw [Generic.tuple_hoist_refused, Generic.tuple_hoist_refused]
  · intro kh Γ fresh hk _ _ _
    exact (Generic.tuple_refused _ sc ts kh hk).elim
  · intro s m
    simp only [ElabAgree.Arithmetic.closed_num_eq]
  · intro kh xv hk _
    exact (Generic.tuple_refused _ sc ts kh hk).elim

/-- A selector preparation that yields a numeric selector and a tuple payload
refuses at the payload, before capture, tail effects or encoding, at any knot. -/
theorem numericSelector_tuplePayload {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (sig : RawExpr) (n : Nat)
    (ts rest : List RawExpr) (sc : ElabScope)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨ f = "abi.encodeCall")
    (builtin : sc.funs.all (·.1 != f) = true)
    (selection : ∀ Γ, encodeSelector? C Γ f (sig :: .tuple ts :: rest) =
      .ok (some (.num n, .tuple ts :: rest)))
    (receiver : ∀ k : ElabAgree.DecodeKnot C,
      selectorReceiver k f (sig :: .tuple ts :: rest) = pure []) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.call f (sig :: .tuple ts :: rest))) sc) K)
        (.hoist (.call f (sig :: .tuple ts :: rest)))).run sc =
      (knotF C K (.hoist (.call f (sig :: .tuple ts :: rest)))).run sc := by
  have inputs : ((encodeInputs (.tuple ts :: rest)).map fun (a : RawExpr) =>
      if a.bytesLit?.isSome then .num 0 else a) = .tuple ts ::
        ((encodeInputs rest).map fun (a : RawExpr) =>
          if a.bytesLit?.isSome then .num 0 else a) := rfl
  funext st memo
  rw [ReaderT.run, ReaderT.run, selector_entry_run _ _ _ _ _ _ route builtin,
    selector_entry_run _ _ _ _ _ _ route builtin]
  simp only [selectorPreparation, bind_assoc]
  apply bind_run sc st memo _ _ _ _ rfl
  intro Γ s m _
  simp only [selection Γ]
  change ((pure (some (RawExpr.num n, RawExpr.tuple ts :: rest)) >>= _) :
      ElabM (SProg C × RawExpr)) sc s m =
    ((pure (some (RawExpr.num n, RawExpr.tuple ts :: rest)) >>= _) :
      ElabM (SProg C × RawExpr)) sc s m
  simp only [pure_bind, receiver, stripEncodeSelector, ElabAgree.Arithmetic.closed_num_eq,
    bind_assoc]
  apply bind_run sc s m _ _ _ _ rfl
  intro marks s' m' _
  simp only [inputs]
  rw [Generic.tuple_head_args_refused, Generic.tuple_head_args_refused]
  exact ElabAgree.agree_throw_bind _ _ _ s' m'

/-- A numeric selector followed by a tuple payload refuses at the payload, at any knot. -/
theorem selectorPayloadTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (.num _ :: .tuple _ :: _)) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encodeWithSelector"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i f n ts rest folded_to
  obtain ⟨builtin, rfl⟩ := selected
  obtain rfl := Generic.folded_call folded_to
  exact numericSelector_tuplePayload μ K _ (.num n) n ts rest sc (Or.inl rfl) builtin
    (fun _ => rfl) (fun _ => by cases rest <;> rfl)

/-- A literal signature, whose Keccak selector is numeric, followed by a tuple
payload refuses at the payload, at any knot. -/
theorem signaturePayloadTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (sig :: .tuple _ :: _)) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encodeWithSignature" ∧ sig.bytesLit?.isSome = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i f sig ts rest folded_to
  obtain ⟨builtin, rfl, literal⟩ := selected
  obtain rfl := Generic.folded_call folded_to
  cases literal_value : sig.bytesLit? with
  | none => simp only [literal_value, Option.isSome_none, Bool.false_eq_true] at literal
  | some bs =>
    refine numericSelector_tuplePayload μ K _ sig (Keccak.keccak256Nat bs / 2 ^ 224) ts rest sc
      (Or.inr (Or.inl rfl)) builtin (fun Γ => ?_) (fun _ => by cases rest <;> rfl)
    change (match sig.bytesLit? with
      | some bytes => Except.ok (some (RawExpr.num (Keccak.keccak256Nat bytes / 2 ^ 224),
          RawExpr.tuple ts :: rest))
      | none => Except.ok (some (RawExpr.binop .shr (.call "keccak256" [sig]) (.num 224),
          RawExpr.tuple ts :: rest))) = _
    rw [literal_value]

/-- A named slice descriptor opens to its own view with an empty prelude. -/
theorem descriptor_opens [FreshNames] (sc : ElabScope) (base : String) (off fin : RawExpr)
    (out : SliceView × List RawStmt)
    (ho : ElabAgree.Out sc (ElabAgree.sliceDecodeOpen (.call "#sliceDesc" [.name base, off, fin])) out) :
    out = (⟨base, off, fin⟩, []) := by
  obtain ⟨fresh, _, opened⟩ := ElabAgree.sliceDecodeOpen_origin sc _ out ho
  change Except.ok (⟨base, off, fin⟩, []) = Except.ok out at opened
  exact (Except.ok.inj opened).symm

/-- The length of a named slice descriptor resumes its length expression; the
arm agrees at any knot once that resumed hoist agrees. -/
theorem descriptorLength_run {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (base : String) (off fin len : RawExpr)
    (sc : ElabScope) (length : (⟨base, off, fin⟩ : SliceView).len = len)
    (child : ElabAgree.Agree sc
      ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call "#sliceLength"
        [.call "#sliceDesc" [.name base, off, fin]])) sc) K)).hoist len)
      ((ElabAgree.callBodyRec C K).hoist len)) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.call "#sliceLength"
        [.call "#sliceDesc" [.name base, off, fin]])) sc) K)
        (.hoist (.call "#sliceLength" [.call "#sliceDesc" [.name base, off, fin]]))).run sc =
      (knotF C K (.hoist (.call "#sliceLength"
        [.call "#sliceDesc" [.name base, off, fin]]))).run sc := by
  funext st memo
  change hoistWith C _ (.call "#sliceLength" [.call "#sliceDesc" [.name base, off, fin]]) sc st memo =
    hoistWith C _ (.call "#sliceLength" [.call "#sliceDesc" [.name base, off, fin]]) sc st memo
  apply ElabAgree.hoistWith_sliceLength_agree C _ _ sc _
  · intro out ho
    rw [descriptor_opens sc base off fin out ho]
    intro s m
    rfl
  · intro out ho
    unfold ElabAgree.sliceDecodePrefix at ho
    obtain ⟨opened, hopen, ho⟩ := ElabAgree.Out.bind ho
    rw [descriptor_opens sc base off fin opened hopen] at ho
    obtain ⟨P, _, hret⟩ := ElabAgree.Out.bind ho
    rw [ElabAgree.Out.pure_value hret,
      show ((⟨base, off, fin⟩ : SliceView), P).fst.len = len from length]
    exact child

/-- A zero-offset descriptor with a numeric or tuple endpoint, at any knot. -/
theorem sliceDescriptorLength_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.call "#sliceDesc" [.name _, .num 0, endpoint]]) =>
          match endpoint with
          | .num .. | .tuple .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i base endpoint folded_to
  obtain rfl := Generic.folded_call folded_to
  refine descriptorLength_run μ K base _ _ endpoint sc (by cases endpoint <;> rfl) ?_
  cases endpoint <;> try contradiction
  case num n => intro st memo; simp only [ElabAgree.Arithmetic.closed_num_eq]
  case tuple ts => intro st memo; rw [Generic.tuple_hoist_refused, Generic.tuple_hoist_refused]

/-- Numeric descriptor endpoints resume the truncated subtraction, at any knot. -/
theorem sliceDescriptorNumericLength_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.call "#sliceDesc" [.name _, .num _, .num _]]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i base off fin folded_to
  obtain rfl := Generic.folded_call folded_to
  exact descriptorLength_run μ K base _ _ (.num (fin - off)) sc (by cases off <;> rfl)
    (fun st memo => by simp only [ElabAgree.Arithmetic.closed_num_eq])

/-- Zero-offset descriptors with a name, boolean or environment endpoint, at any knot. -/
theorem sliceDescriptorLeafLength_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.call "#sliceDesc" [.name _, .num 0, endpoint]]) =>
          match endpoint with
          | .name .. | .bool .. | .env .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i base endpoint folded_to
  obtain rfl := Generic.folded_call folded_to
  refine descriptorLength_run μ K base _ _ endpoint sc (by cases endpoint <;> rfl) ?_
  intro st memo
  have leaf_run := leaf_cut_run μ (μ (.hoist (.call "#sliceLength"
    [.call "#sliceDesc" [.name base, .num 0, endpoint]])) sc) K endpoint endpoint sc st memo
  cases endpoint <;> try contradiction
  all_goals
    simp only [structural_entry]
    exact leaf_run rfl trivial

/-- `l op= r` with a pure target reaches its singleton statement; its strict
decrease gives agreement of the whole arm, at any knot. -/
theorem opAssign_success_entry_cut {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : BinOp) (l r : RawExpr)
    (sc : ElabScope) (_pure_target : l.hasIncDec = false)
    (decrease : WellFoundedRelation.rel (μ (.stmt (.opAssign op l r)) sc)
      (μ (.hoist (.opAssign op l r)) sc)) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K) (.hoist (.opAssign op l r))).run sc =
      (knotF C K (.hoist (.opAssign op l r))).run sc := by
  funext st memo
  refine ElabAgree.hoistWith_opAssign_agree C _ _ sc op l r (fun _ => ?_) st memo
  change ElabAgree.Agree sc
    (elabStmtsPWith C (fun s => ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K (.stmt s))
      [.opAssign op l r]) (elabStmtsPWith C (fun s => K (.stmt s)) [.opAssign op l r])
  apply ElabAgree.elabStmtsPWith_agree C
  intro s hs st memo
  obtain rfl : s = .opAssign op l r := by simpa only [List.mem_singleton] using hs
  simp only [ElabV2.cut, if_pos decrease]
  rfl

/-- Every compound assignment at any knot: the effectful-target refusal needs no
decrease, the pure target only its reached statement's strict decrease. -/
theorem opAssign_entry_cut {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : BinOp) (l r : RawExpr)
    (sc : ElabScope)
    (decrease : l.hasIncDec = false →
      WellFoundedRelation.rel (μ (.stmt (.opAssign op l r)) sc)
        (μ (.hoist (.opAssign op l r)) sc)) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K) (.hoist (.opAssign op l r))).run sc =
      (knotF C K (.hoist (.opAssign op l r))).run sc := by
  cases guard : l.hasIncDec with
  | false => exact opAssign_success_entry_cut μ K op l r sc guard (decrease guard)
  | true => exact Generic.opAssign_refusal_dispatch μ K _ sc guard

end Solidity.ModifiedCallbackClosureV2.GenericRefusal

/-! Whole-knot assembly at any knot `K`, from the landed knot-generic arm
cuts: hoist (`hoist_cut_agreement`), statement outside the guarded leaf
(`selected_cut`) and call (`call_cut_agree`). Only their own decrease premises
remain, stated at `K` and the weighted rank, unweakened. -/
namespace Solidity.ModifiedCallbackClosureV2.Assembly
open ElabAgree

variable {C : Contract} [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Stability of the modified functional at any knot from the three arms'
decrease premises; the guarded statement needs none. -/
theorem stable_of_decreases (p : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (hoist : ∀ e sc st memo, HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) K e sc st memo)
    (stmt : ∀ s sc Γ n memo, ¬ Guarded s sc Γ →
      StmtArmConditional.SelectedDecreasesAt C (ElabV3.weightedRank C p) K s sc (Γ,n) memo)
    (call : ∀ f args res w t c rn sf sc, ElabKnotLaws.CallArm.ReachedDecreases C p K sc
      f args res w t c rn sf) :
    ElabV2.Stable (ElabV3.weightedRank C p) (modifiedKnotF C) K :=
  modified_stable_of_arms C _ K
    (fun e sc => funext fun st => funext fun memo =>
      HoistConditional.hoist_cut_agreement _ K e sc st memo (hoist e sc st memo))
    (fun s sc Γ n memo g =>
      (StmtArmConditional.selected_cut C _ K s sc (Γ,n) memo (stmt s sc Γ n memo g)).symm)
    (fun f args res w t c rn sf sc => funext fun st => funext fun memo =>
      (ElabKnotLaws.CallArm.call_cut_agree C p K sc f args res w t c rn sf
        (call f args res w t c rn sf sc) st memo).symm)

end Solidity.ModifiedCallbackClosureV2.Assembly
