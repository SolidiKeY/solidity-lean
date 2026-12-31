import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementEmptyPushPopGeneralOrder

/-!
# The inputs of the statement arm, from one rank to another

`StatementClosed.selected` takes its inputs at one rank. Here the inputs that are plain comparisons go from a rank `p` to a rank `p'`, each in
any type with a well-founded relation. **Every transfer is a hypothesis**: no charge and no rank is chosen, no comparison is proved at a
concrete rank, and `Solidity.Goals.elabKernelTotal` is not proved.

**Plain comparisons.** An `Edges` is a set of pairs of a call and its parent statement, each at its scope. `BranchEdge`, `HoistEdge`,
`NestedEdge`, `OwnEdge` and `EmptyEdge` list, field by field, the pairs that a landed structure compares, under the guards of that field, and
`Holds E p` says that `p` drops at each. `branch_iff`, `hoist_iff`, `nested_iff`, `own_iff` and `empty_iff` prove that this is the structure
itself; for `Own`, together with `Runs`.

* `Carries E p p'` is the transfer: at the pairs of `E` only, a drop of `p` is a drop of `p'`. `branch`, `hoist`, `nested`, `own` and `empty`
  give the structure at `p'` from the one at `p` and the transfer of each field.
* `Moves E N p p'` asks nothing of `p` at the pairs in `N`, which are supplied at `p'`. A field that is false at `p`, as `hoist.own`,
  `Own.transfer` or `Own.loweredLoop` can be without a restriction, goes there, whole or in part.
* `carries_ahead_iff`: where `p` drops at `E`, the transfer to a component `D` put before `p` is exactly `NoRise E D`, that `D` does not rise
  at these pairs, which stays a hypothesis.

**Comparisons at runs of the measured knot** are not carried, since that knot changes with the rank. `Runs` has those of `Own`, at `p'`. Two
kinds follow from plain comparisons at `p'`, which have more pairs than the field, by landed lemmas: the preludes of slice tuples
(`prelude_of_opened`; also `EntryRawPrelude.prelude_statement`, given `RawOpenAgrees` and charges that meet `Opens`), and `callMember` and
`callValue` (`computed_of_plain`, given `WithinV2`). No landed theorem states the others from plain comparisons in any order: `pushed` (a
getter returned a storage array), `encode` and `memory` of `revertErr` (sites of the encoder at the values that the arguments ran to), and
the resumptions (a selected certificate of the resumed statement). `selected` takes `Runs`, `WithinV2` and the tuple fields of `Open` at
`p'`: `StatementTupleClosed` gives both fields from comparisons that partly speak of runs of that knot, and `EntryStatementTuples.selected`
from plain ones, but not where the right side decodes. `Open.pushEmpty` and `Open.pop` come from `EmptyEdge`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementAnyRank
open Semantics ElabV2 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall hoistedFirst Received StorageArray)
open HoistEncodeConditional (EncodingM)
open AnyHoistV2 (WithinV2 BranchBoundsV2 HoistBoundsV2)
open StatementClosed (Lower Chosen Nested Own)
open StatementRevertErrorGeneralOrder (EncodingReady)
open StatementSliceTuplesGeneralOrder (PreludeDecrease ResumeDecrease)
open EntryRawPrelude (ahead ahead_iff)

/-! ## Sets of comparisons -/

/-- A set of pairs: a call at its scope, and the statement at its scope that it is compared with. -/
abbrev Edges := Call → ElabScope → RawStmt → ElabScope → Prop

/-- The pairs of `E` that are not in `N`. -/
abbrev Edges.without (E N : Edges) : Edges := fun i sc' s sc => E i sc' s sc ∧ ¬ N i sc' s sc

section Transfer
variable {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
  {E N : Edges} {p : Call → ElabScope → α} {p' : Call → ElabScope → β} {D : Call → ElabScope → Nat}

/-- `p` drops at every pair of `E`. -/
def Holds (E : Edges) (p : Call → ElabScope → α) : Prop := ∀ i sc' s sc, E i sc' s sc → Lower p i sc' s sc

/-- **The transfer**: at the pairs of `E`, a drop of `p` is a drop of `p'`. -/
def Carries (E : Edges) (p : Call → ElabScope → α) (p' : Call → ElabScope → β) : Prop :=
  ∀ i sc' s sc, E i sc' s sc → Lower p i sc' s sc → Lower p' i sc' s sc

/-- `D` does not rise from the statement at the pairs of `E`. -/
def NoRise (E : Edges) (D : Call → ElabScope → Nat) : Prop := ∀ i sc' s sc, E i sc' s sc → D i sc' ≤ D (.stmt s) sc

/-- **The transfer with exceptions**: the pairs in `N` are supplied at `p'`, and nothing is asked of `p` there. -/
structure Moves (E N : Edges) (p : Call → ElabScope → α) (p' : Call → ElabScope → β) : Prop where
  old : Holds (E.without N) p
  carries : Carries (E.without N) p p'
  new : ∀ i sc' s sc, E i sc' s sc → N i sc' s sc → Lower p' i sc' s sc

theorem Holds.carry (old : Holds E p) (carries : Carries E p p') : Holds E p' := fun i sc' s sc e => carries i sc' s sc e (old i sc' s sc e)
theorem Moves.holds (m : Moves E N p p') : Holds E p' := fun i sc' s sc e =>
  (Classical.em (N i sc' s sc)).elim (fun n => m.new _ _ _ _ e n) fun n => m.old.carry m.carries _ _ _ _ ⟨e, n⟩
/-- **A component before `p`**: where `p` drops, the transfer says exactly that the component does not rise. -/
theorem carries_ahead_iff (old : Holds E p) : Carries E p (ahead D p) ↔ NoRise E D :=
  ⟨fun h _ _ _ _ e => (ahead_iff (old _ _ _ _ e)).mp (h _ _ _ _ e (old _ _ _ _ e)),
    fun h _ _ _ _ e low => (ahead_iff low).mpr (h _ _ _ _ e)⟩
end Transfer

/-! ## The pairs that each structure compares -/
section Fields
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
inductive BranchField | branch | body | message | reason
/-- The pairs of `BranchBoundsV2`. -/
inductive BranchEdge : BranchField → Edges
  | branch {c t e sc s} : s ∈ t ∨ s ∈ e → BranchEdge .branch (.stmt s) {sc with top := false} (.ite c t e) sc
  | body {a c ss sc t} : t ∈ ss → BranchEdge .body (.stmt t) {sc with top := false} (.loop a c ss) sc
  | message {c m sc} : BranchEdge .message (.stmt (.revertMsg m)) {sc with top := false} (.requireMsg c m) sc
  | reason {c c' m m' Γ sc} : Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → m'.bytesLit?.isSome = true →
      BranchEdge .reason (.stmt (.revertReason m')) {sc with top := false} (.requireReason c m) sc
inductive HoistField | own | data | held | read
/-- The pairs of `HoistBoundsV2` at the selection `S`. -/
inductive HoistEdge (S : RawStmt → Prop) : HoistField → Edges
  | own {s s' Γ sc e i} : S s → hoistOnly sc s = true → Prepared C sc Γ s s' → e ∈ s'.exprs → Requests C R e i → HoistEdge S .own i sc s sc
  | data {w m m' v x Γ sc} : w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → S (w m) → Prepared C sc Γ (w m) (w m') → R m' v →
      HoistEdge S .data (.stmt (holder "bytes" x v)) sc (w m) sc
  | held {c c' m m' v x Γ sc} : S (.requireReason c m) → Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
      HoistEdge S .held (.stmt (holder "string" x v)) sc (.requireReason c m) sc
  | read {c m x sc} : S (.requireReason c m) → HoistEdge S .read (.stmt (.revertReason (.name x))) {sc with top := false} (.requireReason c m) sc
inductive NestedField | block | unchecked | checked | loop
/-- The pairs of `StatementClosed.Nested`. -/
inductive NestedEdge : NestedField → Edges
  | block {ss sc t} : t ∈ ss → NestedEdge .block (.stmt t) {sc with top := false} (.block ss) sc
  | unchecked {ss body sc t} : uncheckStmts ss = .ok body → t ∈ body →
      NestedEdge .unchecked (.stmt t) {sc with unchecked := true, top := false} (.unchecked ss) sc
  | checked {o ss sc t} : sc.overflow = none ∨ sc.overflow = some o → t ∈ ss →
      NestedEdge .checked (.stmt t) {sc with overflow := some o, top := false} (.checked o ss) sc
  | loop {s s' Γ sc ss t} : sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → t ∈ ss → NestedEdge .loop (.stmt t) sc s sc
/-- The calls at which a condition `T` on predicates asks for its predicate: those in every predicate that meets `T`. To prove a transfer
there, take the implication between the two drops as the predicate. -/
def Least (T : (Call → Prop) → Prop) (i : Call) : Prop := ∀ P, T P → P i
/-- The fields of `Own` with a plain comparison, a field of a nested structure by both names. -/
inductive OwnField
  | transfer | loweredLoop | declInitLow | declInitCalled | assignLow | assignCalled | storageWhole | storageArgument | storageLateCopy
  | storageResult | memoryLow | memoryCalled | opAssignOperand | opAssignRewritten | pushOpAssign | pushIncDec | sendOperands | sendBody | sendWrite
  | sendNested | pushValueFirst | pushValueLateCopy | pushValueGetter | pushManyGetter | pushManyLateCopy | pushManyOrdinary | callNameDiscard
  | callNameBuiltin | callNameModular | callNameArgument | callNameLateCopy | callNameOrdinary | callNameConstructor | sliceBase | sliceHoist
  | sliceArgument | sliceLateCopy | sliceResult | revertErrArgument | requireErrHoist | requireErrBranch | requireErrLiteral | requireErrHolder | requireErrRead
  | tryOperand | tryAttempt | tryCheck | tryOwn | tryClause | tryBinder | receiverFirst | receiverLate | receiverGetter | receiverPushed
/-- The late copy of a storage argument. -/
local notation "copy" => fun T y x => Call.stmt (RawStmt.declMemory T y (some (RawExpr.name x)))
/-- The initializer that `StatementSliceBaseGeneralOrder` prepares at a captured base. -/
def SliceInit (e : RawExpr) (x : String) (sc : ElabScope) (r : RawExpr) : Prop :=
  ∃ (Γ : ECtx) (v : RawExpr) (E : Ty) (path : MPath C Γ.toNCtx.ctx (.ref (.array E))), R e v ∧
    synth C Γ.toNCtx v = .ok (.mpath (.ref (.array E)) path) ∧
    Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some v))
      (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some r))

open StatementNamedCallGeneralOrder in
open StatementRequireErrorGeneralOrder (Lowered) in
open StatementRequireErrorGeneralOrder renaming Prepared → Rest in
/-- **The pairs of `StatementClosed.Own`** at its fields with a plain comparison. -/
inductive OwnEdge : OwnField → Edges
  | transfer {e as Γ e' as' sc i} : Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) → OwnEdge .transfer i sc (.call (.field e "transfer") as) sc
  | loweredLoop {a c ss Γ a' c' sc e i} : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → e ∈ loopHoists a' c' → Requests C R e i →
      OwnEdge .loweredLoop i sc (.loop a c ss) sc
  | declInitLow {T x r sc Γ r' i} : Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → Reaches C R r' i →
      OwnEdge .declInitLow i sc (.decl T x (some r)) sc
  | declInitCalled {T x r sc Γ r' f as res w} : Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → Left R r' (.call f as) →
      OwnEdge .declInitCalled (.callRet f as res w false false true false) sc (.decl T x (some r)) sc
  | assignLow {l r sc Γ l' r' i} : Prepared C sc Γ (.assign l r) (.assign l' r') → Requests C R l' i ∨ Reaches C R r' i →
      OwnEdge .assignLow i sc (.assign l r) sc
  | assignCalled {l r sc Γ l' r' f as i} : Prepared C sc Γ (.assign l r) (.assign l' r') → Left R r' (.call f as) → Least (CallBelow C sc f as) i →
      OwnEdge .assignCalled i sc (.assign l r) sc
  | storageWhole {T x e sc Γ e' i} : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) → (∀ f args, e' = .call f args →
      sc.funs.any (·.1 == f) = false) → Requests C R e' i → OwnEdge .storageWhole i sc (.declStorage T x (some e)) sc
  | storageArgument {T x e sc Γ f args a i} : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
      sc.funs.any (·.1 == f) = true → a ∈ args → Requests C R a i → OwnEdge .storageArgument i sc (.declStorage T x (some e)) sc
  | storageLateCopy {T x e sc Γ f args U y z} : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
      sc.funs.any (·.1 == f) = true → C.evalOrder.binaryLeftToRight = true → OwnEdge .storageLateCopy (copy U y z) sc (.declStorage T x (some e)) sc
  | storageResult {T x e sc Γ e' f args Γ' ref widths} : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
      StatementStorageInitGeneralOrder.ResultCall R sc e' f args → elabTyW C T = .ok (.ref ref, widths) →
      shapeCheck C Γ' widths (.call f args) = .ok () →
      OwnEdge .storageResult (.callRet f args none 256 false false false false) sc (.declStorage T x (some e)) sc
  | memoryLow {T x e sc Γ r i} : T ≠ .named "#sliceBase" → Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      Least (StatementMemoryInitGeneralOrder.InitializerBounds C R sc r) i → OwnEdge .memoryLow i sc (.declMemory T x (some e)) sc
  | memoryCalled {T x e sc Γ r f as i} : T ≠ .named "#sliceBase" → Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      Left R r (.call f as) → Least (StatementMemoryInitGeneralOrder.MemoryCallBounds C sc f as) i →
      OwnEdge .memoryCalled i sc (.declMemory T x (some e)) sc
  | opAssignOperand {op : BinOp} {l r sc Γ l' r' i} : op.hasCompoundAssign = false → Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
      (Requests C R l' i ∨ Requests C R r' i) → OwnEdge .opAssignOperand i sc (.opAssign op l r) sc
  | opAssignRewritten {op : BinOp} {l r sc Γ l' r' l₂ r₂ Γ' e} : op.hasCompoundAssign = false → Rewrites op = true →
      Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') → R l' l₂ → HoistCallTailDecreases.Output R r' r₂ →
      narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
      OwnEdge .opAssignRewritten (.stmt (.assign l₂ e)) sc (.opAssign op l r) sc
  | pushOpAssign {op b r sc Γ b' r' t} : sc.unchecked = true → Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') → Pushes op b' r' t →
      OwnEdge .pushOpAssign (.stmt t) sc (.pushOpAssign op b r) sc
  | pushIncDec {op b sc Γ b' t} : sc.unchecked = true → Passed C sc Γ (.pushIncDec op b) (.pushIncDec op b') → Pushes (stepOp op) b' (.num 1) t →
      OwnEdge .pushIncDec (.stmt t) sc (.pushIncDec op b) sc
  | sendOperands {T x r a sc Γ x' r' a' e i} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → e = r' ∨ e = a' → Requests C R e i →
      OwnEdge .sendOperands i sc (.send T x r a true) sc
  | sendBody {T x r a sc Γ x' r' a' v d} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → R a' v →
      sc.funs.find? (·.1 == "receive") = some ("receive", d) → (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      OwnEdge .sendBody (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc) (.send T x r a true) sc
  | sendWrite {T x r a sc Γ x' r' a' b} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      OwnEdge .sendWrite (.stmt (.assign x' (.bool b))) sc (.send T x r a true) sc
  | sendNested {T x r a sc Γ x' r' a'} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      OwnEdge .sendNested (.stmt (.assign x' (.bool false))) {sc with top := false} (.send T x r a true) sc
  | pushValueFirst {b a sc Γ r x e i} : (∀ f args, b ≠ .call f args) → Prepared C sc Γ (pushOn b a) (pushOn r x) → e ∈ hoistedFirst x r →
      Requests C R e i → OwnEdge .pushValueFirst i sc (pushOn b a) sc
  | pushValueLateCopy {b a sc Γ g as x T y z} : (∀ f args, b ≠ .call f args) → Prepared C sc Γ (pushOn b a) (pushOn (.call g as) x) →
      C.evalOrder.binaryLeftToRight = true → (g = "constructor" ∨ sc.funs.any (·.1 == g) = true) →
      OwnEdge .pushValueLateCopy (copy T y z) sc (pushOn b a) sc
  | pushValueGetter {b a sc Γ r x g as x'} : (∀ f args, b ≠ .call f args) → Prepared C sc Γ (pushOn b a) (pushOn r x) → Received R x r g as x' →
      OwnEdge .pushValueGetter (getterCall g as) sc (pushOn b a) sc
  | pushManyGetter {r a a' args sc Γ f as b b' bs e i} : Prepared C sc Γ (.call (.field r "push") (a :: a' :: args)) (.call (.field (.call f as)
      "push") (b :: b' :: bs)) → e ∈ as → Requests C R e i → OwnEdge .pushManyGetter i sc (.call (.field r "push") (a :: a' :: args)) sc
  | pushManyLateCopy {r a a' args sc Γ f as b b' bs T y x} : Prepared C sc Γ (.call (.field r "push") (a :: a' :: args)) (.call (.field (.call f as)
      "push") (b :: b' :: bs)) → C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      OwnEdge .pushManyLateCopy (copy T y x) sc (.call (.field r "push") (a :: a' :: args)) sc
  | pushManyOrdinary {r a a' args sc Γ e b b' bs x i} : (∀ f as, e ≠ .call f as) →
      Prepared C sc Γ (.call (.field r "push") (a :: a' :: args)) (.call (.field e "push") (b :: b' :: bs)) → x ∈ e :: b :: b' :: bs →
      Requests C R x i → OwnEdge .pushManyOrdinary i sc (.call (.field r "push") (a :: a' :: args)) sc
  | callNameDiscard {f args sc Γ e i} : DiscardPrepared C sc Γ f args e → Requests C R e i → OwnEdge .callNameDiscard i sc (.call (.name f) args) sc
  | callNameBuiltin {f args sc Γ actuals i} : NamedPrepared C sc Γ f args actuals → undeclared sc f = true → wholeBuiltin f = true →
      Requests C R (.call f actuals) i → OwnEdge .callNameBuiltin i sc (.call (.name f) args) sc
  | callNameModular {f args sc Γ op a b k i} : NamedPrepared C sc Γ f args [a, b, k] → undeclared sc f = true → wholeBuiltin f = false →
      ModOp.ofName? f = some op → Requests C R (.modular op a b k) i → OwnEdge .callNameModular i sc (.call (.name f) args) sc
  | callNameArgument {f args sc Γ actuals a i} : NamedPrepared C sc Γ f args actuals → PreparesArgs sc f → a ∈ actuals → Requests C R a i →
      OwnEdge .callNameArgument i sc (.call (.name f) args) sc
  | callNameLateCopy {f args sc Γ actuals T y x} : NamedPrepared C sc Γ f args actuals → PreparesArgs sc f → C.evalOrder.binaryLeftToRight = true →
      f = "constructor" ∨ sc.funs.any (·.1 == f) = true → OwnEdge .callNameLateCopy (copy T y x) sc (.call (.name f) args) sc
  | callNameOrdinary {f args sc Γ actuals bs} : NamedPrepared C sc Γ f args actuals → PreparesArgs sc f → f ≠ "constructor" →
      HoistCallTailDecreases.Prepared R actuals bs → bs.length ≤ actuals.length →
      OwnEdge .callNameOrdinary (.callRet f bs none 256 false false false false) sc (.call (.name f) args) sc
  | callNameConstructor {f args sc Γ actuals bs} : NamedPrepared C sc Γ f args actuals → PreparesArgs sc f → f = "constructor" → sc.top = true →
      HoistCallTailDecreases.Prepared R actuals bs → bs.length ≤ actuals.length →
      OwnEdge .callNameConstructor (.callRet "constructor" bs none 256 true true false false) sc (.call (.name f) args) sc
  | sliceBase {x e sc i} : Requests C R e i → OwnEdge .sliceBase i sc (.declMemory (.named "#sliceBase") x (some e)) sc
  | sliceHoist {x e sc r a i} : SliceInit C R e x sc r → StatementSliceBaseGeneralOrder.initializerHoist sc r = some a → Requests C R a i →
      OwnEdge .sliceHoist i sc (.declMemory (.named "#sliceBase") x (some e)) sc
  | sliceArgument {x e sc f args a i} : SliceInit C R e x sc (.call f args) → StatementSliceBaseGeneralOrder.keepsCall sc f = true → a ∈ args →
      Requests C R a i → OwnEdge .sliceArgument i sc (.declMemory (.named "#sliceBase") x (some e)) sc
  | sliceLateCopy {x e sc f args T y z} : SliceInit C R e x sc (.call f args) → StatementSliceBaseGeneralOrder.keepsCall sc f = true →
      C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
      OwnEdge .sliceLateCopy (copy T y z) sc (.declMemory (.named "#sliceBase") x (some e)) sc
  | sliceResult {x e sc r f args i} : SliceInit C R e x sc r → Left R r (.call f args) → Least (fun P => CallBelow C sc f args fun i =>
      (i = .callRet f args none 256 false false false false ∨ ∃ t, i = .stmt t) → P i) i →
      OwnEdge .sliceResult i sc (.declMemory (.named "#sliceBase") x (some e)) sc
  | revertErrArgument {e args prepared sc Γ a i} : ErrorArgs C sc Γ e args prepared → a ∈ prepared → Requests C R a i →
      OwnEdge .revertErrArgument i sc (.revertErr e args) sc
  | requireErrHoist {c e args sc st s s' a i} : Lowered C sc st c e args s → Rest C sc st.1 s s' → a ∈ s'.exprs → Requests C R a i →
      OwnEdge .requireErrHoist i sc (.requireErr c e args) sc
  | requireErrBranch {c e args sc st s c' yes no t} : Lowered C sc st c e args s → Rest C sc st.1 s (.ite c' yes no) → t ∈ yes ∨ t ∈ no →
      OwnEdge .requireErrBranch (.stmt t) {sc with top := false} (.requireErr c e args) sc
  | requireErrLiteral {c e args sc st s c' m} : Lowered C sc st c e args s → Rest C sc st.1 s (.requireReason c' m) → m.bytesLit?.isSome = true →
      OwnEdge .requireErrLiteral (.stmt (.revertReason m)) {sc with top := false} (.requireErr c e args) sc
  | requireErrHolder {c e args sc st s c' m v x} : Lowered C sc st c e args s → Rest C sc st.1 s (.requireReason c' m) → m.bytesLit? = none →
      R m v → OwnEdge .requireErrHolder (.stmt (holder "string" x v)) sc (.requireErr c e args) sc
  | requireErrRead {c e args sc st s c' m x} : Lowered C sc st c e args s → Rest C sc st.1 s (.requireReason c' m) → m.bytesLit? = none →
      OwnEdge .requireErrRead (.stmt (.revertReason (.name x))) {sc with top := false} (.requireErr c e args) sc
  | tryOperand {e g args rets ok err code pnc other sc s' Γ a i} : Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
      a ∈ s'.exprs → Requests C R a i → OwnEdge .tryOperand i sc (.tryCall e g args rets ok err code pnc other) sc
  | tryAttempt {e g args rets ok err code pnc other sc raw targets} : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      raw.length = args.length → (∀ a ∈ raw, TryDecreases.SimpleRaw a) →
      OwnEdge .tryAttempt (.callRet g raw none 256 targets false false true) sc (.tryCall e g args rets ok err code pnc other) sc
  | tryCheck {e g args rets ok err code pnc other sc t} : TryDecreases.DecodeCheck rets t →
      OwnEdge .tryCheck (.stmt t) sc (.tryCall e g args rets ok err code pnc other) sc
  | tryOwn {e g args rets ok err code pnc other sc t} : t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
      OwnEdge .tryOwn (.stmt t) sc (.tryCall e g args rets ok err code pnc other) sc
  | tryClause {e g args rets ok err code pnc other sc t} : t ∈ err ∨ t ∈ pnc ∨ t ∈ other →
      OwnEdge .tryClause (.stmt t) {sc with top := false} (.tryCall e g args rets ok err code pnc other) sc
  | tryBinder {e g args rets ok err code pnc other sc T x n} : .declMemory T x (some (.name n)) ∈ err ++ pnc ++ other →
      OwnEdge .tryBinder (.stmt (.declMemory T x none)) {sc with top := false} (.tryCall e g args rets ok err code pnc other) sc
  | receiverFirst {f args a sc Γ r b e i} : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → e ∈ hoistedFirst b r → Requests C R e i →
      OwnEdge .receiverFirst i sc (pushOn (.call f args) a) sc
  | receiverLate {f args a sc T y x} : OwnEdge .receiverLate (copy T y x) sc (pushOn (.call f args) a) sc
  | receiverGetter {f args a sc Γ r b g as b'} : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → Received R b r g as b' →
      OwnEdge .receiverGetter (getterCall g as) sc (pushOn (.call f args) a) sc
  | receiverPushed {f args a sc Γ r b g as b' i} : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → Received R b r g as b' →
      Requests C R b' i → OwnEdge .receiverPushed i sc (pushOn (.call f args) a) sc
inductive EmptyField | callArgument | lateCopy | callGetter | ordinary | ordinaryGetter
/-- The pairs of `StatementEmptyPushPopGeneralOrder.Bounds` at the statement `s` with the member `m`. -/
inductive EmptyEdge (s : RawStmt) (m : String) : EmptyField → Edges
  | callArgument {sc Γ f args outer a i} : Prepared C sc Γ s (.call (.field (.call f args) m) outer) → a ∈ args → Requests C R a i →
      EmptyEdge s m .callArgument i sc s sc
  | lateCopy {sc Γ f args outer T y x} : Prepared C sc Γ s (.call (.field (.call f args) m) outer) → C.evalOrder.binaryLeftToRight = true →
      (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) → EmptyEdge s m .lateCopy (copy T y x) sc s sc
  | callGetter {sc Γ f args args'} : Prepared C sc Γ s (.call (.field (.call f args) m) []) → TailCodings.Aligned R args args' →
      EmptyEdge s m .callGetter (getterCall f args') sc s sc
  | ordinary {sc Γ r outer i} : Prepared C sc Γ s (.call (.field r m) outer) → (∀ f args, r ≠ .call f args) →
      (Requests C R r i ∨ ∃ a ∈ outer, Requests C R a i) → EmptyEdge s m .ordinary i sc s sc
  | ordinaryGetter {sc Γ r f args} : Prepared C sc Γ s (.call (.field r m) []) → (∀ g xs, r ≠ .call g xs) → R r (.call f args) →
      EmptyEdge s m .ordinaryGetter (getterCall f args) sc s sc
omit [FreshNames] in /-- Every statement that opening `view` writes, below `s`, whether or not elaborating the earlier ones succeeds. -/
inductive OpenedEdge (s : RawStmt) (view : RawExpr) : Edges
  | mk {sc st memo opened st₁ memo₁ t} : sliceDecodeOpen view sc st memo = .ok ((opened, st₁), memo₁) → t ∈ opened.2 →
      OpenedEdge s view (.stmt t) sc s sc

/-! ## The structures are these comparisons -/
variable {C R} {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
theorem branch_iff : BranchBoundsV2 C p ↔ ∀ f, Holds (BranchEdge C f) p where
  mp h _ _ _ _ _ e := match e with
    | .branch m => h.branch _ _ _ _ _ m | .body m => h.body _ _ _ _ _ m | .message => h.message ..
    | .reason prep lit => h.reason _ _ _ _ _ _ prep lit
  mpr h := ⟨fun _ _ _ _ _ m => h _ _ _ _ _ (.branch m), fun _ _ _ _ _ m => h _ _ _ _ _ (.body m),
    fun _ _ _ => h _ _ _ _ _ .message, fun _ _ _ _ _ _ prep lit => h _ _ _ _ _ (.reason prep lit)⟩
theorem hoist_iff {S : RawStmt → Prop} : HoistBoundsV2 C R p S ↔ ∀ f, Holds (HoistEdge C R S f) p where
  mp h f i sc' s sc e := by cases e with
    | own chosen one prep he r => exact h.own _ _ _ _ chosen one prep _ he _ r
    | data form chosen prep r => exact h.data _ form _ _ _ _ _ _ chosen prep r
    | held chosen prep r => exact h.held _ _ _ _ _ _ _ _ chosen prep r
    | read chosen => exact h.read _ _ _ _ chosen
  mpr h := ⟨fun _ _ _ _ chosen one prep _ he _ r => h _ _ _ _ _ (.own chosen one prep he r),
    fun _ form _ _ _ _ _ _ chosen prep r => h _ _ _ _ _ (.data form chosen prep r),
    fun _ _ _ _ _ _ _ _ chosen prep r => h _ _ _ _ _ (.held chosen prep r), fun _ _ _ _ chosen => h _ _ _ _ _ (.read chosen)⟩
theorem nested_iff : Nested C p ↔ ∀ f, Holds (NestedEdge C f) p where
  mp h _ _ _ _ _ e := match e with
    | .block m => h.block _ _ _ m | .unchecked body m => h.unchecked _ _ _ body _ m | .checked mode m => h.checked _ _ _ mode _ m
    | .loop source prep low m => h.loop _ _ _ _ _ source prep low _ m
  mpr h := ⟨fun _ _ _ m => h _ _ _ _ _ (.block m), fun _ _ _ body _ m => h _ _ _ _ _ (.unchecked body m),
    fun _ _ _ mode _ m => h _ _ _ _ _ (.checked mode m), fun _ _ _ _ _ source prep low _ m => h _ _ _ _ _ (.loop source prep low m)⟩
theorem empty_iff {s : RawStmt} {m : String} :
    StatementEmptyPushPopGeneralOrder.Bounds C R p s m ↔ ∀ f, Holds (EmptyEdge C R s m f) p where
  mp h _ _ _ _ _ e := match e with
    | .callArgument prep ha r => h.callArgument _ _ _ _ _ prep _ ha _ r | .lateCopy prep order known => h.lateCopy _ _ _ _ _ prep order known ..
    | .callGetter prep out => h.callGetter _ _ _ _ _ prep out | .ordinary prep other r => h.ordinary _ _ _ _ prep other _ r
    | .ordinaryGetter prep other r => h.ordinaryGetter _ _ _ _ _ prep other r
  mpr h := ⟨fun _ _ _ _ _ prep _ ha _ r => h _ _ _ _ _ (.callArgument prep ha r),
    fun _ _ _ _ _ prep order known _ _ _ => h _ _ _ _ _ (.lateCopy prep order known), fun _ _ _ _ _ prep out => h _ _ _ _ _ (.callGetter prep out),
    fun _ _ _ _ prep other _ r => h _ _ _ _ _ (.ordinary prep other r), fun _ _ _ _ _ prep other r => h _ _ _ _ _ (.ordinaryGetter prep other r)⟩

/-! ## Each structure at another rank -/
variable {β : Type} [WellFoundedRelation β] {p' : Call → ElabScope → β}
theorem branch (old : BranchBoundsV2 C p) (t : ∀ f, Carries (BranchEdge C f) p p') : BranchBoundsV2 C p' :=
  branch_iff.mpr fun f => (branch_iff.mp old f).carry (t f)
theorem hoist {S : RawStmt → Prop} (old : HoistBoundsV2 C R p S) (t : ∀ f, Carries (HoistEdge C R S f) p p') :
    HoistBoundsV2 C R p' S := hoist_iff.mpr fun f => (hoist_iff.mp old f).carry (t f)
theorem nested (old : Nested C p) (t : ∀ f, Carries (NestedEdge C f) p p') : Nested C p' :=
  nested_iff.mpr fun f => (nested_iff.mp old f).carry (t f)
theorem empty {s : RawStmt} {m : String} (old : StatementEmptyPushPopGeneralOrder.Bounds C R p s m)
    (t : ∀ f, Carries (EmptyEdge C R s m f) p p') : StatementEmptyPushPopGeneralOrder.Bounds C R p' s m :=
  empty_iff.mpr fun f => (empty_iff.mp old f).carry (t f)

/-! ## `Own`, whose other fields speak of runs -/
variable [DecidableRel (WellFoundedRelation.rel (α := α))]
/-- **The fields of `Own` that speak of runs of the knot measured by `p`**, each as `Own` states it. -/
structure Runs (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) : Prop where
  pushed : ∀ b a, (∀ f args, b ≠ .call f args) → ∀ sc Γ r x g as x', Prepared C sc Γ (pushOn b a) (pushOn r x) →
    Received R x r g as x' → ∀ st memo result next nextMemo,
    knotWith (ElabV3.weightedRank C p) C (getterCall g as) sc st memo = .ok ((result, next), nextMemo) →
    StorageArray result.1 → ∀ i, Requests C R x' i → Lower p i sc (pushOn b a) sc
  callMember : ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" →
    ∀ sc Γ, StatementComputedCallGeneralOrder.Comparisons C R p (.call (.field b m) args) sc Γ
  callValue : ∀ f args, (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) →
    ∀ sc Γ, StatementComputedCallGeneralOrder.Comparisons C R p (.call f args) sc Γ
  encode : ∀ e args prepared sc Γ, ErrorArgs C sc Γ e args prepared → ∀ sig values marks st memo,
    EncodingReady C (knotWith (ElabV3.weightedRank C p) C) e prepared sc sig values marks st memo → ∀ site,
    EncodingM.StandardBelow (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.stmt (.revertErr e args)) sc)
      (knotWith (ElabV3.weightedRank C p) C) false values marks (some (.num (customSelector sig).toNat)) sc st memo site
  memory : ∀ e args prepared sc Γ, ErrorArgs C sc Γ e args prepared → ∀ sig values marks st memo,
    EncodingReady C (knotWith (ElabV3.weightedRank C p) C) e prepared sc sig values marks st memo →
    ∀ Q bytes st' memo', (callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).abiEncode true false values marks
      (some (.num (customSelector sig).toNat)) sc st memo = .ok (((Q, bytes), st'), memo') →
    shapeCheck C st'.1 dynBytesRows bytes = .ok () → ∀ tag s sc' st'' memo'',
    (EncodingM.bytes .body bytes).reaches (fun s => knotWith (ElabV3.weightedRank C p) C (.stmt s))
      sc st' memo' tag s sc' st'' memo'' → Under C p (.revertErr e args) sc ⟨.stmt s, sc', st'', memo''⟩
  declPrelude : ∀ vs view rest sc st memo, PreludeDecrease C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) view sc st memo
  declResume : ∀ vs view rest sc st memo, ResumeDecrease C p (.tupleDecl vs) view rest sc st memo
  assignPrelude : ∀ ls view rest sc st memo, PreludeDecrease C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) view sc st memo
  assignResume : ∀ ls view rest sc st memo, ResumeDecrease C p (.tupleAssign ls) view rest sc st memo
/-- The pairs of the comparisons for a call statement `s` whose callee is no name, without their runs. -/
inductive ComputedEdge (C : Contract) (R : RawExpr → RawExpr → Prop) (s : RawStmt) : Edges
  | builtin {sc Γ es es' e i} : StatementComputedCallGeneralOrder.PreparedCall C sc Γ s (.eval es) (.eval es') → e ∈ es' → Requests C R e i →
      ComputedEdge C R s i sc s sc
  | argument {sc Γ as as' e i} : StatementComputedCallGeneralOrder.PreparedCall C sc Γ s (.call (.name callValueName) as)
      (.call (.name callValueName) as') → e ∈ as' → Requests C R e i → ComputedEdge C R s i sc s sc
  | lateCopy {sc Γ as as' T y x} : StatementComputedCallGeneralOrder.PreparedCall C sc Γ s (.call (.name callValueName) as)
      (.call (.name callValueName) as') → ComputedEdge C R s (copy T y x) sc s sc
  | dispatch {sc Γ as as' bs} : StatementComputedCallGeneralOrder.PreparedCall C sc Γ s (.call (.name callValueName) as)
      (.call (.name callValueName) as') → HoistCallTailDecreases.Prepared R as' bs →
      ComputedEdge C R s (.callRet callValueName bs none 256 false false false false) sc s sc
/-- **The fields `callMember` and `callValue` of `Runs` from plain comparisons**: outputs within `R` give the prepared arguments. -/
theorem computed_of_plain {s : RawStmt} (out : WithinV2 C R p) (h : Holds (ComputedEdge C R s) p) (sc Γ) :
    StatementComputedCallGeneralOrder.Comparisons C R p s sc Γ :=
  ⟨fun _ _ q _ m _ r _ _ _ _ _ => h _ _ _ _ (.builtin q m r), fun _ _ q _ m _ r _ _ _ _ _ => h _ _ _ _ (.argument q m r),
    fun _ _ q _ _ _ _ _ _ _ _ => h _ _ _ _ (.lateCopy q), fun _ _ q _ _ _ _ _ _ run => h _ _ _ _ (.dispatch q
      (HoistCallTailDecreases.prepared_of_outputs (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) _ _ _ _ _ _ _ _ _ run))⟩
/-- **The preludes from plain comparisons**, at every statement that the opener writes. -/
theorem prelude_of_opened {s : RawStmt} {view : RawExpr} (h : Holds (OpenedEdge s view) p) (sc st memo) :
    PreludeDecrease C p s view sc st memo := fun _ _ _ run _ _ _ reached =>
  .right _ (h _ _ _ _ (.mk run (HoistBuiltinDecreases.decodeStmt_mem reached)))
private theorem own_edges (h : Own C R p) (f) : Holds (OwnEdge C R f) p := fun _ _ _ _ e => match e with
  | .transfer q r => h.transfer _ _ _ _ _ _ q _ r | .loweredLoop q m r => h.loweredLoop _ _ _ _ _ _ _ q _ m _ r
  | .declInitLow q r => h.declInitLow _ _ _ _ _ _ q _ r | .declInitCalled q l => h.declInitCalled _ _ _ _ _ _ q _ _ l _ _
  | .assignLow q r => h.assignLow _ _ _ _ _ _ q _ r | .assignCalled q l least => least _ (h.assignCalled _ _ _ _ _ _ q _ _ l)
  | .storageWhole q w r => h.storageWhole _ _ _ _ _ _ q w _ r | .storageArgument q k m r => h.storageArgument _ _ _ _ _ _ _ q k _ m _ r
  | .storageLateCopy q k o => h.storageLateCopy _ _ _ _ _ _ _ q k o _ _ _ | .storageResult q r T s => h.storageResult _ _ _ _ _ _ q _ _ r _ _ _ T s
  | .memoryLow n q least => least _ (h.memoryLow _ _ _ n _ _ _ q) | .memoryCalled n q l least => least _ (h.memoryCalled _ _ _ n _ _ _ q _ _ l)
  | .opAssignOperand n q r => r.elim (h.opAssignOther.left _ _ _ _ _ _ _ n q _) (h.opAssignOther.right _ _ _ _ _ _ _ n q _)
  | .opAssignRewritten n w q l r e c => h.opAssignOther.rewritten _ _ _ _ _ _ _ n w q _ _ _ _ l r e c
  | .pushOpAssign u pass m => h.pushOpAssign _ _ _ _ u _ _ _ pass _ m | .pushIncDec u pass m => h.pushIncDec _ _ _ u _ _ pass _ m
  | .sendOperands q m r => h.sendOperands _ _ _ _ _ _ _ _ _ q _ m _ r | .sendBody q v d free => h.sendBody _ _ _ _ _ _ _ _ _ q _ v _ d free
  | .sendWrite q => h.sendWrite _ _ _ _ _ _ _ _ _ q _ | .sendNested q => h.sendNested _ _ _ _ _ _ _ _ _ q
  | .pushValueFirst n q m r => (h.pushValue _ _ n).first _ _ _ _ q _ m _ r
  | .pushValueLateCopy n q o k => (h.pushValue _ _ n).lateCopy _ _ _ _ _ q o k _ _ _
  | .pushValueGetter n q g => (h.pushValue _ _ n).getter _ _ _ _ _ _ _ q g
  | .pushManyGetter q m r => h.pushManyGetter _ _ _ _ _ _ _ _ _ _ _ q _ m _ r
  | .pushManyLateCopy q o k => h.pushManyLateCopy _ _ _ _ _ _ _ _ _ _ _ q o k _ _ _
  | .pushManyOrdinary n q m r => h.pushManyOrdinary _ _ _ _ _ _ _ _ _ _ n q _ m _ r | .callNameDiscard q r => (h.callName _ _ _ _).discard _ q _ r
  | .callNameBuiltin q u w r => (h.callName _ _ _ _).builtin _ q u w _ r
  | .callNameModular q u w o r => (h.callName _ _ _ _).modular _ _ _ _ q u w o _ r
  | .callNameArgument q a m r => (h.callName _ _ _ _).argument _ q a _ m _ r
  | .callNameLateCopy q a o k => (h.callName _ _ _ _).lateCopy _ q a o k _ _ _
  | .callNameOrdinary q a n p l => (h.callName _ _ _ _).ordinary _ q a n _ p l
  | .callNameConstructor q a n t p l => (h.callName _ _ _ _).constructor _ q a n t _ p l | .sliceBase r => h.sliceBase.base _ _ _ _ r
  | .sliceHoist ⟨_, _, _, _, v, ty, q⟩ a r => (h.sliceBase.initializer _ _ _ _ _ v _ _ ty _ q).hoist _ a _ r
  | .sliceArgument ⟨_, _, _, _, v, ty, q⟩ k m r => (h.sliceBase.initializer _ _ _ _ _ v _ _ ty _ q).argument _ _ rfl k _ m _ r
  | .sliceLateCopy ⟨_, _, _, _, v, ty, q⟩ k o c => (h.sliceBase.initializer _ _ _ _ _ v _ _ ty _ q).lateCopy _ _ rfl k o c _ _ _
  | .sliceResult ⟨_, _, _, _, v, ty, q⟩ l least => least _ ((h.sliceBase.initializer _ _ _ _ _ v _ _ ty _ q).result _ _ l)
  | .revertErrArgument q m r => h.revertErr.argument _ _ _ _ _ q _ m _ r | .requireErrHoist l q m r => (h.requireErr _ _ _ _ _).hoist l q m r
  | .requireErrBranch l q m => (h.requireErr _ _ _ _ _).branch l q m | .requireErrLiteral l q b => (h.requireErr _ _ _ _ _).literal l q b
  | .requireErrHolder l q n v => (h.requireErr _ _ _ _ _).holder _ l q n v | .requireErrRead l q n => (h.requireErr _ _ _ _ _).read _ l q n
  | .tryOperand q m r => (h.tryCall _ _ _ _ _ _ _ _ _ _).operand _ _ q _ m _ r
  | .tryAttempt k x l s => (h.tryCall _ _ _ _ _ _ _ _ _ _).attempt k x _ _ l s | .tryCheck m => (h.tryCall _ _ _ _ _ _ _ _ _ _).check _ m
  | .tryOwn m => (h.tryCall _ _ _ _ _ _ _ _ _ _).own _ m | .tryClause m => (h.tryCall _ _ _ _ _ _ _ _ _ _).clause _ m
  | .tryBinder m => (h.tryCall _ _ _ _ _ _ _ _ _ _).binder _ _ _ m | .receiverFirst q m r => h.receiverPush.first _ _ _ _ _ _ _ q _ m _ r
  | .receiverLate => h.receiverPush.late _ _ _ _ _ _ _ | .receiverGetter q g => h.receiverPush.getter _ _ _ _ _ _ _ _ _ _ q g
  | .receiverPushed q g r => h.receiverPush.pushed _ _ _ _ _ _ _ _ _ _ q g _ r
private theorem own_of (h : ∀ f, Holds (OwnEdge C R f) p) (runs : Runs C R p) : Own C R p :=
  have low {f i sc' s sc} (e : OwnEdge C R f i sc' s sc) : Lower p i sc' s sc := h f _ _ _ _ e
  have below {f as s sc} {field} (e : ∀ i, Least (CallBelow C sc f as) i → OwnEdge C R field i sc s sc) :
      CallBelow C sc f as fun i => Lower p i sc s sc :=
    ⟨fun res w => low (e _ fun _ b => b.result res w),
      fun c rest q T y v s he hs => low (e _ fun _ b => b.capture c rest q T y v s he hs),
      fun c rest q tag dst fail ys cs ht l n d o => low (e _ fun _ b => b.tree c rest q tag dst fail ys cs ht l n d o)⟩
  { transfer _ _ _ _ _ _ prep _ r := low (.transfer prep r), loweredLoop _ _ _ _ _ _ _ prep _ m _ r := low (.loweredLoop prep m r),
    declInitLow _ _ _ _ _ _ prep _ r := low (.declInitLow prep r), declInitCalled _ _ _ _ _ _ prep _ _ l _ _ := low (.declInitCalled prep l),
    assignLow _ _ _ _ _ _ prep _ r := low (.assignLow prep r),
    assignCalled _ _ _ _ _ _ prep _ _ l := below fun _ least => .assignCalled prep l least,
    storageWhole _ _ _ _ _ _ prep w _ r := low (.storageWhole prep w r),
    storageArgument _ _ _ _ _ _ _ prep k _ m _ r := low (.storageArgument prep k m r),
    storageLateCopy _ _ _ _ _ _ _ prep k o _ _ _ := low (.storageLateCopy prep k o),
    storageResult _ _ _ _ _ _ prep _ _ r _ _ _ T s := low (.storageResult prep r T s),
    memoryLow _ _ _ n _ _ _ prep := have low {i} (e : Least _ i) := low (.memoryLow n prep e); ⟨fun U n eq i r => low fun _ b => b.size U n eq i r,
      fun w i r => low fun _ b => b.whole w i r, fun f as eq k a m i r => low fun _ b => b.argument f as eq k a m i r,
      fun f as eq k o c T y z => low fun _ b => b.lateCopy f as eq k o c T y z⟩,
    memoryCalled _ _ _ n _ _ _ prep _ _ l := have low {i} (e : Least _ i) := low (.memoryCalled n prep l e); ⟨fun res w none wide => low fun _ b =>
      b.result res w none wide, fun c rest q T y v s he hs => low fun _ b => b.capture c rest q T y v s he hs,
      fun c rest q tag dst fail ys cs ht l b d o => low fun _ h => h.tree c rest q tag dst fail ys cs ht l b d o⟩,
    opAssignOther := ⟨fun _ _ _ _ _ _ _ n prep _ r => low (.opAssignOperand n prep (.inl r)),
      fun _ _ _ _ _ _ _ n prep _ r => low (.opAssignOperand n prep (.inr r)),
      fun _ _ _ _ _ _ _ n w prep _ _ _ _ l r e c => low (.opAssignRewritten n w prep l r e c)⟩,
    pushOpAssign _ _ _ _ u _ _ _ pass _ m := low (.pushOpAssign u pass m), pushIncDec _ _ _ u _ _ pass _ m := low (.pushIncDec u pass m),
    sendOperands _ _ _ _ _ _ _ _ _ prep _ m _ r := low (.sendOperands prep m r),
    sendBody _ _ _ _ _ _ _ _ _ prep _ v _ d free := low (.sendBody prep v d free), sendWrite _ _ _ _ _ _ _ _ _ prep _ := low (.sendWrite prep),
    sendNested _ _ _ _ _ _ _ _ _ prep := low (.sendNested prep),
    pushValue b a n := ⟨fun _ _ _ _ prep _ m _ r => low (.pushValueFirst n prep m r),
      fun _ _ _ _ _ prep o k _ _ _ => low (.pushValueLateCopy n prep o k), fun _ _ _ _ _ _ _ prep g => low (.pushValueGetter n prep g),
      runs.pushed b a n⟩, pushManyGetter _ _ _ _ _ _ _ _ _ _ _ prep _ m _ r := low (.pushManyGetter prep m r),
    pushManyLateCopy _ _ _ _ _ _ _ _ _ _ _ prep o k _ _ _ := low (.pushManyLateCopy prep o k),
    pushManyOrdinary _ _ _ _ _ _ _ _ _ _ n prep _ m _ r := low (.pushManyOrdinary n prep m r),
    callName _ _ _ _ := ⟨fun _ prep _ r => low (.callNameDiscard prep r), fun _ prep u w _ r => low (.callNameBuiltin prep u w r),
      fun _ _ _ _ prep u w o _ r => low (.callNameModular prep u w o r), fun _ prep a _ m _ r => low (.callNameArgument prep a m r),
      fun _ prep a o k _ _ _ => low (.callNameLateCopy prep a o k), fun _ prep a n _ q l => low (.callNameOrdinary prep a n q l),
      fun _ prep a n t _ q l => low (.callNameConstructor prep a n t q l)⟩, callMember := runs.callMember, callValue := runs.callValue,
    sliceBase := ⟨fun _ _ _ _ r => low (.sliceBase r), fun _ _ _ Γ v out E path ty _ prep =>
      have init : SliceInit C R _ _ _ _ := ⟨Γ, v, E, path, out, ty, prep⟩; ⟨fun _ a _ r => low (.sliceHoist init a r), fun _ _ eq k _ m _ r => low (.sliceArgument (eq ▸ init) k m r),
      fun _ _ eq k o c _ _ _ => low (.sliceLateCopy (eq ▸ init) k o c), fun _ _ l =>
      have low {i} (e : Least _ i) := low (.sliceResult init l e); ⟨fun res w g => low fun _ b => b.result res w g,
      fun c rest q T y v s he hs g => low fun _ b => b.capture c rest q T y v s he hs g,
      fun c rest q tag dst fail ys cs ht l n d o g => low fun _ b => b.tree c rest q tag dst fail ys cs ht l n d o g⟩⟩⟩,
    revertErr := ⟨fun _ _ _ _ _ prep _ m _ r => low (.revertErrArgument prep m r), runs.encode, runs.memory⟩,
    requireErr _ _ _ _ _ := ⟨fun l prep m r => low (.requireErrHoist l prep m r), fun l prep m => low (.requireErrBranch l prep m),
      fun l prep b => low (.requireErrLiteral l prep b), fun _ l prep n v => low (.requireErrHolder l prep n v),
      fun _ l prep n => low (.requireErrRead l prep n)⟩,
    tryCall _ _ _ _ _ _ _ _ _ _ := ⟨fun _ _ prep _ m _ r => low (.tryOperand prep m r), fun k x _ _ l s => low (.tryAttempt k x l s),
      fun _ m => low (.tryCheck m), fun _ m => low (.tryOwn m), fun _ m => low (.tryClause m), fun _ _ _ m => low (.tryBinder m)⟩,
    receiverPush := ⟨fun _ _ _ _ _ _ _ prep _ m _ r => low (.receiverFirst prep m r), fun _ _ _ _ _ _ _ => low .receiverLate,
      fun _ _ _ _ _ _ _ _ _ _ prep g => low (.receiverGetter prep g), fun _ _ _ _ _ _ _ _ _ _ prep g _ r => low (.receiverPushed prep g r)⟩,
    declPrelude := runs.declPrelude, declResume := runs.declResume, assignPrelude := runs.assignPrelude, assignResume := runs.assignResume }

/-- **`Own` is its plain comparisons and `Runs`.** -/
theorem own_iff : Own C R p ↔ (∀ f, Holds (OwnEdge C R f) p) ∧ Runs C R p :=
  ⟨fun h => ⟨own_edges h, fun b a n => (h.pushValue b a n).pushed, h.callMember, h.callValue, h.revertErr.encode,
    h.revertErr.memory, h.declPrelude, h.declResume, h.assignPrelude, h.assignResume⟩, fun h => own_of h.1 h.2⟩
variable [DecidableRel (WellFoundedRelation.rel (α := β))]
/-- `Runs` is asked at `p'`; what `Own` says of the knot of `p` is not used. -/
theorem own (old : Own C R p) (t : ∀ f, Carries (OwnEdge C R f) p p') (runs : Runs C R p') : Own C R p' :=
  own_iff.mpr ⟨fun f => ((own_iff.mp old).1 f).carry (t f), runs⟩

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **`StatementClosed.selected` at `p'`** from the comparisons at `p`, with exceptions `B`, `H`, `I`, `O`, `U` and `V` that
are supplied at `p'`. What speaks of runs of the knot of `p'`, and both tuple families, are hypotheses at `p'`. -/
theorem selected {B : BranchField → Edges} {H : HoistField → Edges} {I : NestedField → Edges} {O : OwnField → Edges}
    {U V : EmptyField → Edges} (out : WithinV2 C R p') (branch : ∀ f, Moves (BranchEdge C f) (B f) p p')
    (hoist : ∀ f, Moves (HoistEdge C R Chosen f) (H f) p p') (nested : ∀ f, Moves (NestedEdge C f) (I f) p p')
    (own : ∀ f, Moves (OwnEdge C R f) (O f) p p') (runs : Runs C R p')
    (push : ∀ b f, Moves (EmptyEdge C R (.call (.field b "push") []) "push" f) (U f) p p')
    (pop : ∀ b args f, Moves (EmptyEdge C R (.call (.field b "pop") args) "pop" f) (V f) p p')
    (tupleDecl : ∀ vs e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) → StatementCasesV2.Always C p' (.tupleDecl vs e))
    (tupleAssign : ∀ ls e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) → StatementCasesV2.Always C p' (.tupleAssign ls e)) :
    StmtArmConditional.StmtSelectedDecreases C p' :=
  StatementClosed.selected out (branch_iff.mpr fun f => (branch f).holds) (hoist_iff.mpr fun f => (hoist f).holds)
    (nested_iff.mpr fun f => (nested f).holds) (own_iff.mpr ⟨fun f => (own f).holds, runs⟩)
    ⟨StatementEmptyPushPopGeneralOrder.pushEmpty out fun b => empty_iff.mpr fun f => (push b f).holds,
      StatementEmptyPushPopGeneralOrder.pop out fun b args => empty_iff.mpr fun f => (pop b args f).holds,
      tupleDecl, tupleAssign⟩
end Fields

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.carries_ahead_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms carries_ahead_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms empty
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.own_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.prelude_of_opened' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_of_opened
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.computed_of_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_of_plain
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAnyRank.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected

end Solidity.ElabKnotLaws.RankClosed.StatementAnyRank
