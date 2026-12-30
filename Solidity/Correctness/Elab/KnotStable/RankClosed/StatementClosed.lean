import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAllGasSendGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementMemoryInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOpAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushManyGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushValueGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceBaseGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStorageInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementUncheckedPushGeneralOrder
import Solidity.Correctness.Elab.KnotStable.TryDecreasesV2

/-!
# The Stmt arm from named comparisons

`selected` proves `StmtSelectedDecreases C p` for a potential `p` in any type with a decidable
well-founded relation, by filling every field of `StatementCasesV2.StatementFamilies C p`;
`selected_pair` is its instance at `StatementLexLift.pair d q`, for any first component `d`.

**Conditional.** All inputs below are hypotheses. None is proved at a concrete potential here, and
their joint consistency is not claimed. `Solidity.Goals.elabKernelTotal` is not proved here.

The step `et3r-rank-closed-stmt` is to discharge every input at the final rank, in `Statement.lean`,
and to export `RankOpen.stmt`. The table names, for each input, the theorem that consumes it, or the
step that is to replace it by comparisons first.

| input | fields of `StatementFamilies` | consumed by, or first proved by |
|---|---|---|
| `out : WithinV2 C R p` | those of `branch`, `hoist` and `Own`, but for the slice tuples | comes from `et3r-rank-open-discharge` |
| `branch : BranchBoundsV2` | `conditional`, `requireMsg`, `requireReason`, `requireReasonComputed`, `loweredLoop` | `AnyHoistV2` |
| `hoist : HoistBoundsV2` at `Chosen` | the seventeen fields of `AnyHoistV2` with a selection; `pushIncDec`, `pushOpAssign` at checked scopes | `AnyHoistV2` |
| `Nested.block`, `.unchecked`, `.checked`, `.loop` | the same names | `block_below`, `unchecked_below`, `checked_below`, `sourceLoop_below` |
| `Own.transfer`, `.loweredLoop` | the same names | `AnyHoistV2` |
| `Own.declInitLow`, `.declInitCalled`; `.assignLow`, `.assignCalled` | `declInit`; `assign` | `StatementAssignGeneralOrder` |
| `Own.storageWhole`, `.storageArgument`, `.storageLateCopy`, `.storageResult` | `declStorageInit` | `StatementStorageInitGeneralOrder` |
| `Own.memoryLow`, `.memoryCalled` | `declMemoryInit` | `StatementMemoryInitGeneralOrder` |
| `Own.opAssignOther` | `opAssignOther` | `StatementOpAssignGeneralOrder` |
| `Own.pushOpAssign`, `.pushIncDec` | the same names at unchecked scopes | `StatementUncheckedPushGeneralOrder` |
| `Own.sendOperands`, `.sendBody`, `.sendWrite`, `.sendNested` | `sendAllGas` | `StatementAllGasSendGeneralOrder` |
| `Own.pushValue` | `pushValue` | `StatementPushValueGeneralOrder` |
| `Own.pushManyGetter`, `.pushManyLateCopy`, `.pushManyOrdinary` | `pushMany` | `StatementPushManyGeneralOrder` |
| `Own.callName`; `.callMember`, `.callValue` | the same names | `StatementNamedCallGeneralOrder`; `StatementComputedCallGeneralOrder` |
| `Own.sliceBase` | `sliceBase` | `StatementSliceBaseGeneralOrder` |
| `Own.revertErr`; `.requireErr` | the same names | `StatementRevertErrorGeneralOrder`; `StatementRequireErrorGeneralOrder` |
| `Own.tryCall` | `tryCall` | `TryDecreases.tryCallV2` |
| `Own.receiverPush` | `receiverPush` | `ReceiverPushDecreasesV2.receiverPushV2` |
| `Own.declPrelude`, `.declResume`; `.assignPrelude`, `.assignResume` | `tupleDeclSlice`; `tupleAssignSlice` | `StatementSliceTuplesGeneralOrder` |
| `Open.pushEmpty`, `.pop` | the same names | the `et3r-rank-closed-*-general-order` step for the empty push and pop |
| `Open.tupleDecl`, `.tupleAssign` | the same names | `et3r-rank-closed-literal-tuple-statements` and the `et3r-rank-closed-tuple-*` steps |

`inertStmt`, `returned`, `decl`, `declStorage`, `declMemory` and `revertReason` need no input.
A field of `Open` is a family whose theorem has not landed, in the exact form of the field; once it
lands, its comparisons are to take its place. The tuple families are certified in part only, by right
side: refused ones (`StatementTupleFallback`), the builtin `abi.decode` (`StatementAbiDecodeTuples`),
calls and ternaries inside `elabTuple` (`StatementTupleTail`). So both tuple fields stay whole.

**Known obstructions**, for the step that discharges:

* `branch.reason` fails at `require(true, hex"")` for the landed count, payment and potential
  (`StatementOwnCharges.reason_fails_codings`): the final rank must pay there in some component.
* `Nested.loop` fails for `potential C` alone (`Loops.loop_fails`). The payment pays, where the passes
  keep it (`StatementLoopNested.loop_field`).
* `hoist.own` and `Own.loweredLoop` fail for `potential C` alone and for `refined C` alone, whatever
  `R` is: `RefinedPotential.residuals_fail` refutes them at quiet conditions, whose requests are
  `Requests C R` (`ReceiverPushDecreases.requests_mem`). An earlier component must pay.
* `RankPotential.own_conflict` refutes `StmtBounds` beside `MemberBounds` at `Within C`, for every
  potential in `Nat`, by a comparison that `hoist.own` asks for too; so `R` also stays a parameter.
* `Own.tryCall` and `Own.receiverPush` need an earlier component where `potential C` does not drop:
  the fields `…Unpaid` of `TryPushFamilies`.

`Chosen` leaves out what another input covers or none is needed for: calls, `transfer` among them,
and `revert` of a bytes literal.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementClosed
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreases)
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open StatementCasesV2 (Always StatementFamilies)
open AnyHoistV2 (WithinV2 BranchBoundsV2 HoistBoundsV2 BranchFalls HoistFalls)
open StatementLexLift (pair)

/-- The statements at which `HoistBoundsV2` is asked: all but calls, whose `transfer` has its own
input, and `revert` of a bytes literal, which needs none. -/
def Chosen : RawStmt → Prop
  | .call .. => False
  | .revertReason m => m.bytesLit?.isSome = false
  | _ => True

/-! ## The inputs -/
section Inputs
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
  {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α)

/-- `i` at `sc'` is below the statement `s` at `sc`. -/
abbrev Lower (i : Call) (sc' : ElabScope) (s : RawStmt) (sc : ElabScope) : Prop :=
  WellFoundedRelation.rel (p i sc') (p (.stmt s) sc)

/-- The statements of a nested block or a lowered source loop: the fields of the same names of
`StmtBoundsV2`, without its other fields. -/
structure Nested : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, Lower p (.stmt t) {sc with top := false} (.block ss) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    Lower p (.stmt t) {sc with unchecked := true, top := false} (.unchecked ss) sc
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    Lower p (.stmt t) {sc with overflow := some o, top := false} (.checked o ss) sc
  loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
    ∀ t ∈ ss, Lower p (.stmt t) sc s sc

/-- The comparisons of the families whose theorem has landed, with the guards of that theorem. -/
structure Own [DecidableRel (WellFoundedRelation.rel (α := α))] : Prop where
  transfer : ∀ e as Γ e' as' sc,
    Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
    ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) →
      Lower p i sc (.call (.field e "transfer") as) sc
  loweredLoop : ∀ a c ss Γ a' c' sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', ∀ i, Requests C R e i → Lower p i sc (.loop a c ss) sc
  declInitLow : ∀ T x r sc Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
    ∀ i, Reaches C R r' i → Lower p i sc (.decl T x (some r)) sc
  declInitCalled : ∀ T x r sc Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
    ∀ f as, Left R r' (.call f as) → ∀ res w,
      Lower p (.callRet f as res w false false true false) sc (.decl T x (some r)) sc
  assignLow : ∀ l r sc Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
    ∀ i, Requests C R l' i ∨ Reaches C R r' i → Lower p i sc (.assign l r) sc
  assignCalled : ∀ l r sc Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
    ∀ f as, Left R r' (.call f as) → CallBelow C sc f as fun i => Lower p i sc (.assign l r) sc
  storageWhole : ∀ T x e sc Γ e',
    Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
    (∀ f args, e' = .call f args → sc.funs.any (·.1 == f) = false) →
      ∀ i, Requests C R e' i → Lower p i sc (.declStorage T x (some e)) sc
  storageArgument : ∀ T x e sc Γ f args,
    Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
    sc.funs.any (·.1 == f) = true → ∀ a ∈ args, ∀ i, Requests C R a i →
      Lower p i sc (.declStorage T x (some e)) sc
  storageLateCopy : ∀ T x e sc Γ f args,
    Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
    sc.funs.any (·.1 == f) = true → C.evalOrder.binaryLeftToRight = true → ∀ U y z,
      Lower p (.stmt (.declMemory U y (some (.name z)))) sc (.declStorage T x (some e)) sc
  storageResult : ∀ T x e sc Γ e',
    Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
    ∀ f args, StatementStorageInitGeneralOrder.ResultCall R sc e' f args → ∀ Γ' ref widths,
      elabTyW C T = .ok (.ref ref, widths) → shapeCheck C Γ' widths (.call f args) = .ok () →
        Lower p (.callRet f args none 256 false false false false) sc (.declStorage T x (some e)) sc
  memoryLow : ∀ T x e, T ≠ .named "#sliceBase" → ∀ sc Γ r,
    Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      StatementMemoryInitGeneralOrder.InitializerBounds C R sc r fun i =>
        Lower p i sc (.declMemory T x (some e)) sc
  memoryCalled : ∀ T x e, T ≠ .named "#sliceBase" → ∀ sc Γ r,
    Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
    ∀ f as, Left R r (.call f as) → StatementMemoryInitGeneralOrder.MemoryCallBounds C sc f as
      fun i => Lower p i sc (.declMemory T x (some e)) sc
  opAssignOther : StatementOpAssignGeneralOrder.SiteComparisons C R p
  pushOpAssign : ∀ op b r sc, sc.unchecked = true → ∀ Γ b' r',
    Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') → ∀ t, Pushes op b' r' t →
      Lower p (.stmt t) sc (.pushOpAssign op b r) sc
  pushIncDec : ∀ op b sc, sc.unchecked = true → ∀ Γ b',
    Passed C sc Γ (.pushIncDec op b) (.pushIncDec op b') → ∀ t, Pushes (stepOp op) b' (.num 1) t →
      Lower p (.stmt t) sc (.pushIncDec op b) sc
  sendOperands : ∀ T x r a sc Γ x' r' a',
    Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → ∀ e, e = r' ∨ e = a' →
      ∀ i, Requests C R e i → Lower p i sc (.send T x r a true) sc
  sendBody : ∀ T x r a sc Γ x' r' a',
    Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → ∀ v, R a' v →
    ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
        Lower p (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc)
          (.send T x r a true) sc
  sendWrite : ∀ T x r a sc Γ x' r' a',
    Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → ∀ b,
      Lower p (.stmt (.assign x' (.bool b))) sc (.send T x r a true) sc
  sendNested : ∀ T x r a sc Γ x' r' a',
    Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      Lower p (.stmt (.assign x' (.bool false))) {sc with top := false} (.send T x r a true) sc
  pushValue : ∀ b a, (∀ f args, b ≠ .call f args) →
    StatementPushValueGeneralOrder.PushValueBounds C R p b a
  pushManyGetter : ∀ r a a' args sc Γ f as b b' bs,
    Prepared C sc Γ (.call (.field r "push") (a :: a' :: args))
      (.call (.field (.call f as) "push") (b :: b' :: bs)) → ∀ e ∈ as, ∀ i, Requests C R e i →
        Lower p i sc (.call (.field r "push") (a :: a' :: args)) sc
  pushManyLateCopy : ∀ r a a' args sc Γ f as b b' bs,
    Prepared C sc Γ (.call (.field r "push") (a :: a' :: args))
      (.call (.field (.call f as) "push") (b :: b' :: bs)) →
    C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
    ∀ T y x, Lower p (.stmt (.declMemory T y (some (.name x)))) sc
      (.call (.field r "push") (a :: a' :: args)) sc
  pushManyOrdinary : ∀ r a a' args sc Γ e b b' bs, (∀ f as, e ≠ .call f as) →
    Prepared C sc Γ (.call (.field r "push") (a :: a' :: args))
      (.call (.field e "push") (b :: b' :: bs)) → ∀ x ∈ e :: b :: b' :: bs, ∀ i, Requests C R x i →
        Lower p i sc (.call (.field r "push") (a :: a' :: args)) sc
  callName : ∀ f args sc Γ, StatementNamedCallGeneralOrder.Comparisons C R p f args sc Γ
  callMember : ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" → ∀ sc Γ,
    StatementComputedCallGeneralOrder.Comparisons C R p (.call (.field b m) args) sc Γ
  callValue : ∀ f args, (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) → ∀ sc Γ,
    StatementComputedCallGeneralOrder.Comparisons C R p (.call f args) sc Γ
  sliceBase : StatementSliceBaseGeneralOrder.SliceBaseComparisons C R p
  revertErr : StatementRevertErrorGeneralOrder.RevertErrorBounds C R p
  requireErr : ∀ c e args sc st, StatementRequireErrorGeneralOrder.Bounds C R p c e args sc st
  tryCall : ∀ e g args rets ok err code pnc other sc,
    TryDecreases.TryBoundsV2 C R p e g args rets ok err code pnc other sc
      (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc)
  receiverPush : ReceiverPushDecreasesV2.ReceiverPushBoundsV2 C R p
  declPrelude : ∀ vs view rest sc st memo, StatementSliceTuplesGeneralOrder.PreludeDecrease C p
    (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) view sc st memo
  declResume : ∀ vs view rest sc st memo,
    StatementSliceTuplesGeneralOrder.ResumeDecrease C p (.tupleDecl vs) view rest sc st memo
  assignPrelude : ∀ ls view rest sc st memo, StatementSliceTuplesGeneralOrder.PreludeDecrease C p
    (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) view sc st memo
  assignResume : ∀ ls view rest sc st memo,
    StatementSliceTuplesGeneralOrder.ResumeDecrease C p (.tupleAssign ls) view rest sc st memo

/-- The families without a landed theorem, each exactly the field of the same name of
`StatementFamilies`. The module's table names the step for each. -/
structure Open [DecidableRel (WellFoundedRelation.rel (α := α))] : Prop where
  pushEmpty : ∀ b, Always C p (.call (.field b "push") [])
  pop : ∀ b args, Always C p (.call (.field b "pop") args)
  tupleDecl : ∀ vs e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleDecl vs e)
  tupleAssign : ∀ ls e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleAssign ls e)

end Inputs

/-! ## Nested scopes, at every knot

`StmtDecreases.V2.unchecked` and `checked` ask for all of `StmtBoundsV2`, although they use one
field. These certificates, companions of `block_below`, ask for the entered statements only. -/
section Scopes
variable [FreshNames] {C : Contract}

/-- `unchecked { ss }`: a refused rewrite reaches nothing. -/
theorem unchecked_below (k : DecodeKnot C) (B : DecodeSite → Prop) (ss : List RawStmt) (sc st memo)
    (h : ∀ body, uncheckStmts ss = .ok body → ∀ t ∈ body, ∀ st memo,
      B ⟨.stmt t, {sc with unchecked := true, top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.unchecked ss))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.knotF_unchecked]) ?_
  cases lowered : uncheckStmts ss with
  | error err => exact .const (throw err) sc st memo
  | ok body => exact .reader _ (branch_below body _ st memo (h body lowered))

/-- `checked { ss }`, `ignoringOverflow { ss }`: a refused nesting reaches nothing. -/
theorem checked_below (k : DecodeKnot C) (B : DecodeSite → Prop) (o : OFMode) (ss : List RawStmt)
    (sc st memo) (h : sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, ∀ st memo,
      B ⟨.stmt t, {sc with overflow := some o, top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.checked o ss))) sc st memo := by
  cases mode : sc.overflow with
  | none =>
    have entered := branch_below (k := k) (B := B) ss {sc with overflow := some o} st memo (h (.inl mode))
    have wrapped := Below.bind (.reader (fun sc => {sc with overflow := some o}) entered) fun P _ _ _ =>
      .const (pure (P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData)))) ..
    exact .transfer (fun K => by rw [StmtConditional.knotF_checked, mode]; rfl) wrapped
  | some o' =>
    refine .transfer (fun K => by rw [StmtConditional.knotF_checked, mode]) ?_
    dsimp only
    split
    · rename_i same
      cases eq_of_beq same
      exact branch_below ss sc st memo fun t ht st memo => by
        have low := h (.inr mode) t ht st memo
        rwa [← mode] at low
    · exact .const (throw _) sc st memo

end Scopes

/-! ## The assembly -/
section Assembly
variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {α : Type}
  [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

/-- **Every statement family** from the named inputs, in any well-founded order. -/
theorem families (out : WithinV2 C R p) (branch : BranchBoundsV2 C p)
    (hoist : HoistBoundsV2 C R p Chosen) (nested : Nested C p) (own : Own C R p) (rest : Open C p) :
    StatementFamilies C p where
  inertStmt := StatementCasesV2.inertStmt
  returned := StatementCasesV2.returned
  decl := StatementCasesV2.decl
  declInit T x e sc st memo := StatementAssignGeneralOrder.declInit out T x e sc st memo
    (own.declInitLow T x e sc) (own.declInitCalled T x e sc)
  declStorage := StatementCasesV2.declStorage
  declStorageInit T x e sc st memo := StatementStorageInitGeneralOrder.declStorageInit out T x e
    sc st memo (own.storageWhole T x e sc _) (own.storageArgument T x e sc _)
    (own.storageLateCopy T x e sc _) (own.storageResult T x e sc _)
  declMemory := StatementCasesV2.declMemory
  declMemoryInit T x e other sc st memo := StatementMemoryInitGeneralOrder.declMemoryInit out T x e
    other sc st memo (own.memoryLow T x e other sc) (own.memoryCalled T x e other sc)
  sliceBase := StatementSliceBaseGeneralOrder.sliceBase out own.sliceBase
  assign l r sc st memo := StatementAssignGeneralOrder.assign out l r sc st memo
    (own.assignLow l r sc) (own.assignCalled l r sc)
  delete := AnyHoistV2.delete branch hoist out fun _ => trivial
  incDec := AnyHoistV2.incDec branch hoist out fun _ _ => trivial
  assignIncDec := AnyHoistV2.assignIncDec branch hoist out fun _ _ _ => trivial
  opAssign := AnyHoistV2.opAssign branch hoist out fun _ _ _ _ => trivial
  opAssignOther := StatementOpAssignGeneralOrder.opAssignOther out own.opAssignOther
  assignPush := AnyHoistV2.assignPush branch hoist out fun _ _ => trivial
  declPush := AnyHoistV2.declPush branch hoist out fun _ _ _ => trivial
  declStoragePush := AnyHoistV2.declStoragePush branch hoist out fun _ _ _ => trivial
  pushIncDec op b sc st memo := match scope : sc.unchecked with
    | false => AnyHoistV2.pushIncDecChecked branch hoist out (fun _ _ => trivial) op b sc st memo scope
    | true => StatementUncheckedPushGeneralOrder.pushIncDecUnchecked out op b sc st memo scope
      (own.pushIncDec op b sc scope)
  pushOpAssign op b r sc st memo := match scope : sc.unchecked with
    | false => AnyHoistV2.pushOpAssignChecked branch hoist out (fun _ _ _ => trivial) op b r
      sc st memo scope
    | true => StatementUncheckedPushGeneralOrder.pushOpAssignUnchecked out op b r sc st memo scope
      (own.pushOpAssign op b r sc scope)
  receiverPush := ReceiverPushDecreasesV2.receiverPushV2 own.receiverPush out
  pushValue b a value := StatementPushValueGeneralOrder.pushValue out b a value (own.pushValue b a value)
  pushEmpty := rest.pushEmpty
  pushMany r a a' args sc st memo := StatementPushManyGeneralOrder.pushMany out r a a' args sc st memo
    (own.pushManyGetter r a a' args sc _) (own.pushManyLateCopy r a a' args sc _)
    (own.pushManyOrdinary r a a' args sc _)
  pop := rest.pop
  transfer := AnyHoistV2.transfer out own.transfer
  callName f args sc st memo :=
    StatementNamedCallGeneralOrder.callName out f args sc st memo (own.callName f args sc _)
  callMember b m args push pop transfer sc st memo := StatementComputedCallGeneralOrder.callMember
    b m args push pop transfer sc st memo out (own.callMember b m args push pop transfer sc _)
  callValue f args named member sc st memo := StatementComputedCallGeneralOrder.callValue
    f args named member sc st memo out (own.callValue f args named member sc _)
  conditional := AnyHoistV2.conditional branch hoist out fun _ _ _ => trivial
  require := AnyHoistV2.require branch hoist out fun _ => trivial
  assert := AnyHoistV2.assert branch hoist out fun _ => trivial
  discarded := AnyHoistV2.discarded branch hoist out fun _ => trivial
  requireMsg := AnyHoistV2.requireMsg branch hoist out fun _ _ => trivial
  revertReason := StatementCasesV2.revertReason
  revertReasonComputed := AnyHoistV2.revertReasonComputed branch hoist out fun _ computed => computed
  requireReason := AnyHoistV2.requireReason branch hoist out fun _ _ _ => trivial
  requireReasonComputed := AnyHoistV2.requireReasonComputed branch hoist out fun _ _ _ => trivial
  revertRaw := AnyHoistV2.revertRaw branch hoist out fun _ => trivial
  revertErr := StatementRevertErrorGeneralOrder.revertErr own.revertErr out
  requireErr := StatementRequireErrorGeneralOrder.requireErr out own.requireErr
  block ss sc st memo := block_below _ _ ss sc st memo fun t ht _ _ =>
    V2.under_branch rfl rfl rfl (nested.block ss sc t ht)
  unchecked ss sc st memo := unchecked_below _ _ ss sc st memo fun body lowered t ht _ _ =>
    V2.under_branch rfl rfl rfl (nested.unchecked ss body sc lowered t ht)
  checked o ss sc st memo := checked_below _ _ o ss sc st memo fun mode t ht _ _ =>
    V2.under_branch rfl rfl rfl (nested.checked o ss sc mode t ht)
  tryCall e g args rets ok err code pnc other sc st memo :=
    TryDecreases.tryCallV2 (own.tryCall e g args rets ok err code pnc other sc) out st memo
  send := AnyHoistV2.send branch hoist out fun _ _ _ _ => trivial
  sendAllGas T x r a sc st memo := StatementAllGasSendGeneralOrder.anyValueSendV2 out T x r a
    sc st memo (own.sendOperands T x r a sc) (own.sendBody T x r a sc) (own.sendWrite T x r a sc)
    (own.sendNested T x r a sc)
  tupleDecl := rest.tupleDecl
  tupleDeclSlice vs view more := StatementSliceTuplesGeneralOrder.tupleDeclSlice vs view more
    (own.declPrelude vs view more) (own.declResume vs view more)
  tupleAssign := rest.tupleAssign
  tupleAssignSlice ls view more := StatementSliceTuplesGeneralOrder.tupleAssignSlice ls view more
    (own.assignPrelude ls view more) (own.assignResume ls view more)
  loop s source sc st memo := sourceLoop_below s source sc st memo fun s' ss prep low t ht _ _ =>
    Prod.Lex.right _ (nested.loop s s' _ sc ss source prep low t ht)
  loweredLoop := AnyHoistV2.loweredLoop branch out own.loweredLoop

/-- **The Stmt arm's assumption** from the named inputs, for a potential in any well-founded
order. The inputs are hypotheses; the module's table says which step is to discharge each. -/
theorem selected (out : WithinV2 C R p) (branch : BranchBoundsV2 C p)
    (hoist : HoistBoundsV2 C R p Chosen) (nested : Nested C p) (own : Own C R p) (rest : Open C p) :
    StmtSelectedDecreases C p :=
  StatementCasesV2.selected (families out branch hoist nested own rest)

/-- **`selected` at a lexicographic pair**, for any first component `d`. The branch and hoist bounds
are asked as `Falls` at each site; the comparisons of `nested` and `own` are in the order of the
pair, which `StatementLexLift.rel_iff` states as `Falls`. -/
theorem selected_pair {β : Type} [WellFoundedRelation β]
    [DecidableRel (WellFoundedRelation.rel (α := β × Nat))]
    {d : Call → ElabScope → β} {q : Call → ElabScope → Nat} (out : WithinV2 C R (pair d q))
    (branch : BranchFalls C d q) (hoist : HoistFalls C R Chosen d q) (nested : Nested C (pair d q))
    (own : Own C R (pair d q)) (rest : Open C (pair d q)) : StmtSelectedDecreases C (pair d q) :=
  selected out (AnyHoistV2.branchBoundsV2_pair.mpr branch) (AnyHoistV2.hoistBoundsV2_pair.mpr hoist)
    nested own rest

end Assembly

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementClosed.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementClosed.selected_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected_pair

end Solidity.ElabKnotLaws.RankClosed.StatementClosed
