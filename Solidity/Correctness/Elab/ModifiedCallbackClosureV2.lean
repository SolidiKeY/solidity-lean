import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2
import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Syntax.Elab.UncheckedPublicEntryV2

namespace Solidity.ModifiedCallbackClosureV2

variable [FreshNames]

/-- The selected guarded arm is a leaf: its entire action uses no recursive
callback. This is a local arm fact, not a closed public callback triple. -/
def negationLeaf (C : Contract) (width : Nat) (dst arg : String) : ElabM (SProg C) :=
  UncheckedNegationProducerV2.produceRaw C default width dst arg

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

/-- Index the actual public callback triple without changing any action. -/
def toKnot (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist e => k.hoistCall e
  | .stmt s => k.statement s
  | .callRet f args res w t c rn sf => k.callRet f args res w t c rn sf

/-- The modified functional expressed using the original three-entry body.
Only the existing guarded negation case is replaced by a callback-free leaf. -/
def modifiedKnotF (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt s => fun sc (Γ,n) memo =>
    (match s with
    | .assign (.name d) (.unop .neg (.name a)) =>
      match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
      | some (.val .int w _), some (.val .int _ _) =>
        if sc.unchecked then negationLeaf C w d a else knotF C k (.stmt s)
      | _, _ => knotF C k (.stmt s)
    | _ => knotF C k (.stmt s)) sc (Γ,n) memo
  | i => knotF C k i

/-- Exact, unconditional correspondence of all three complete actions. This
identifies the functional; it does not assert that a recursive knot exists. -/
theorem step_correspondence (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    toKnot C (UncheckedPublicEntryV2.step C k) = modifiedKnotF C (toKnot C k) := by
  have base (s : RawStmt) : knotF C (toKnot C k) (.stmt s) =
      elabStmtPClosedWith C (UncheckedPublicEntryV2.callbacks C k) s := by
    dsimp only [knotF, toKnot, UncheckedPublicEntryV2.callbacks]
  funext i
  cases i with
  | hoist e =>
    dsimp only [toKnot, modifiedKnotF, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.callbacks, knotF]
  | callRet f args res w t c rn sf =>
    dsimp only [toKnot, modifiedKnotF, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.callbacks, knotF]
  | stmt s =>
    funext sc st memo
    rcases st with ⟨Γ,n⟩
    change UncheckedPublicEntryV2.statementWith C k s sc (Γ,n) memo = _
    rw [UncheckedPublicEntryV2.statementWith_dispatch]
    simp only [modifiedKnotF, base]
    split <;> (try simp_all only) <;> (try rfl)
    rename_i d a
    split <;> (try simp_all only) <;> (try rfl)
    rename_i unc
    cases ha : Semantics.lookupBy a Γ with
    | none => rfl
    | some ty =>
      cases ty <;> try (rfl)
      rename_i p w am
      cases p <;> try (rfl)
      cases hd : Semantics.lookupBy d Γ with
      | none => rfl
      | some ty =>
        cases ty <;> try (rfl)
        rename_i p dw dm
        cases p <;> try (rfl)
        dsimp only
        rw [UncheckedNegationProducerV2.withRawHook_run C _ Γ d a dw w n dm am sc memo unc hd ha]
        exact congrFun (congrFun (congrFun
          (UncheckedPublicEntryV2.producer_callback_independent C _ default w d a) sc)
            (Γ,n)) memo

/-- Reconstruct all public callbacks from their indexed complete actions. -/
def fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    UncheckedPublicEntryV2.Callbacks C where
  hoistCall := fun e => k (.hoist e)
  statement := fun s => k (.stmt s)
  callRet := fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)

omit [FreshNames] in
/-- Indexing and reconstructing the public triple loses no callback. -/
theorem fromKnot_toKnot (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    fromKnot C (toKnot C k) = k := by cases k; rfl

omit [FreshNames] in
/-- Reconstructing and indexing loses no complete indexed action. -/
theorem toKnot_fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    toKnot C (fromKnot C k) = k := by funext i; cases i <;> rfl

/-- The correspondence also reconstructs the exact public functional.
This transports one application, without supplying a recursive fixed point. -/
theorem step_fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    UncheckedPublicEntryV2.step C (fromKnot C k) = fromKnot C (modifiedKnotF C k) := by
  have h := congrArg (fromKnot C) (step_correspondence C (fromKnot C k))
  simpa only [fromKnot_toKnot, toKnot_fromKnot] using h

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

end Solidity.ModifiedCallbackClosureV2
