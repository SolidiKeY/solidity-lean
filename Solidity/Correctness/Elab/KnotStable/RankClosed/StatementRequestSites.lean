import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementInit
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushPopReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushPaymentCharges

/-!
# The comparison inputs of a statement, as relations of parent and requested child

`StatementClosed.selected` takes its comparisons as many fields. Here each comparison is a pair: a
statement with its scope, and a child `Call` with its scope. Three relations hold the pairs, and
`Drops p Rel` says that `p` drops strictly at every pair of `Rel`.

**The drops are hypotheses.** No comparison is proved at a concrete rank, no rank is defined, and
`Solidity.Goals.elabKernelTotal` is not proved here.

| relation | inputs | from the drops | back |
|---|---|---|---|
| `Core` | `CoreInputs`: `BranchBoundsV2`, `HoistBoundsV2` at `Chosen`, `Nested`; of `Own`: `transfer`, `loweredLoop`, `tryCall`, the four `send…`, `revertErr`, `requireErr` | `core_iff` | `core_iff` |
| `Writes` | `WriteInputs`, of `Own`: `declInit…`, `assign…`, `storage…`, `memory…`, `opAssignOther`, `pushOpAssign`, `pushIncDec`, `sliceBase`, `receiverPush`, `pushValue`, `pushMany…` | `writes_iff` | `writes_iff` |
| `Calls` | `CallInputs`, of `Own`: `callName`, `callMember`, `callValue`, `declPrelude`, `assignPrelude`, `declResume`, `assignResume` | `calls_inputs`, given `ResumeScoped` | `calls_drop`, but for the two resume fields |

`selected_of_drops` puts them together with `WithinV2`, `Open` and `ResumeScoped`.

The relations take a knot `k`, because some guards speak of runs: of the custom-error encoder, of the
getter of `pushValue`, of the preparation of a computed call, and of an opened slice. The inputs of `p`
are the relations at the knot measured by `p`.

**Fields that are no plain comparison of `p`:**

* `revertErr` and the two prelude fields compare the weighted rank. The child has the scope of the
  parent there (`revertSite_scope`; by definition for a prelude), so the weighted rank drops exactly
  if `p` does (`under_iff`).
* The two resume fields ask for one trace of the resumed `abi.decode` tuple whose sites all have a lower
  weighted rank. A trace exists (`knotF_stmt_trace_exists_v2`), and `Resumed` holds at the sites of every
  trace unless their scope part already drops. That the scope part does not rise is the hypothesis
  `ResumeScoped`: nothing landed says at which scopes an arbitrary `abi.decode` tuple makes requests, and
  a drop of `p` cannot make up for a rise there. The converse is not proved: the field speaks of one
  trace, and that all traces with caught failures have the same sites is not known.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementRequestSites
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreases)
open ElabAgree.StmtDecreases
open ElabAgree.StmtTraceExistence (DecodeReachedV2 DecodeTraceV2 knotF_stmt_trace_exists_v2)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.HoistBuiltinDecreases.EncoderStatements (standard_covered bytes_shape)
open AnyHoistV2 (WithinV2 BranchBoundsV2 HoistBoundsV2)
open StatementClosed (Chosen Lower Nested Own Open)
open RaisedStatementErrors (RequireSite RevertSite)
open RaisedStatementInit (InitializerRequest MemoryRequest SliceBaseRequest StorageRequest)
open TryPushPaymentCharges (TryRequest PushAsked)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall Received hoistedFirst StorageArray)
open StatementPushPopReserve (Asks)
open EntryStatementCalls (NamedSite)
open StatementComputedCallGeneralOrder (PreparedCall)
open StatementSliceTuplesGeneralOrder (resumed)

variable [FreshNames]

/-! ## The relations -/
section Relations
variable (C : Contract) (R : RawExpr → RawExpr → Prop) (k : DecodeKnot C)

/-- The pairs of the branch and hoist bounds, the nested statements, transfers, sends, lowered loops,
`try` and custom errors. -/
inductive Core : RawStmt → ElabScope → Call → ElabScope → Prop
  | branch {c t e sc s} : s ∈ t ∨ s ∈ e → Core (.ite c t e) sc (.stmt s) {sc with top := false}
  | body {a c ss sc t} : t ∈ ss → Core (.loop a c ss) sc (.stmt t) {sc with top := false}
  | message {c m sc} : Core (.requireMsg c m) sc (.stmt (.revertMsg m)) {sc with top := false}
  | reason {c c' m m' Γ sc} : Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
      m'.bytesLit?.isSome = true →
      Core (.requireReason c m) sc (.stmt (.revertReason m')) {sc with top := false}
  | own {s s' Γ sc e i} : Chosen s → hoistOnly sc s = true → Prepared C sc Γ s s' → e ∈ s'.exprs →
      Requests C R e i → Core s sc i sc
  | reasonData {m m' v Γ sc} (x : String) : Chosen (.revertReason m) →
      Prepared C sc Γ (.revertReason m) (.revertReason m') → R m' v →
      Core (.revertReason m) sc (.stmt (holder "bytes" x v)) sc
  | rawData {m m' v Γ sc} (x : String) : Prepared C sc Γ (.revertRaw m) (.revertRaw m') → R m' v →
      Core (.revertRaw m) sc (.stmt (holder "bytes" x v)) sc
  | held {c c' m m' v Γ sc} (x : String) :
      Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
      Core (.requireReason c m) sc (.stmt (holder "string" x v)) sc
  | read {c m sc} (x : String) :
      Core (.requireReason c m) sc (.stmt (.revertReason (.name x))) {sc with top := false}
  | block {ss sc t} : t ∈ ss → Core (.block ss) sc (.stmt t) {sc with top := false}
  | unchecked {ss body sc t} : uncheckStmts ss = .ok body → t ∈ body →
      Core (.unchecked ss) sc (.stmt t) {sc with unchecked := true, top := false}
  | checked {o ss sc t} : sc.overflow = none ∨ sc.overflow = some o → t ∈ ss →
      Core (.checked o ss) sc (.stmt t) {sc with overflow := some o, top := false}
  | loop {s s' Γ sc ss t} : sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      t ∈ ss → Core s sc (.stmt t) sc
  | transfer {e as Γ e' as' sc i} :
      Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) → Core (.call (.field e "transfer") as) sc i sc
  | loweredLoop {a c ss Γ a' c' sc e i} : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      e ∈ loopHoists a' c' → Requests C R e i → Core (.loop a c ss) sc i sc
  | sendOperand {T x r a Γ x' r' a' sc e i} :
      Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → e = r' ∨ e = a' →
      Requests C R e i → Core (.send T x r a true) sc i sc
  | sendBody {T x r a Γ x' r' a' sc v d} :
      Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → R a' v →
      sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      Core (.send T x r a true) sc (.callRet "receive" [v] none 256 true false false true)
        (receiveReader d sc)
  | sendWrite {T x r a Γ x' r' a' sc} (b : Bool) :
      Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      Core (.send T x r a true) sc (.stmt (.assign x' (.bool b))) sc
  | sendNested {T x r a Γ x' r' a' sc} :
      Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      Core (.send T x r a true) sc (.stmt (.assign x' (.bool false))) {sc with top := false}
  | tryCall {e g args rets ok err code pnc other sc i sc'} :
      TryRequest C R e g args rets ok err code pnc other sc i sc' →
      Core (.tryCall e g args rets ok err code pnc other) sc i sc'
  | revertErr {e args sc i sc'} : RevertSite C R k e args sc i sc' → Core (.revertErr e args) sc i sc'
  | requireErr {c e args sc st i sc'} : RequireSite C R c e args sc st i sc' →
      Core (.requireErr c e args) sc i sc'

/-- The pairs of the statements that write. -/
inductive Writes : RawStmt → ElabScope → Call → ElabScope → Prop
  /-- `declInit…`, `assign…`, `opAssignOther`, `pushOpAssign` and `pushIncDec`. -/
  | site {s sc i} : RaisedStatementWrites.Site C R sc s i → Writes s sc i sc
  | storage {T x e sc i} : StorageRequest C R T x e sc i → Writes (.declStorage T x (some e)) sc i sc
  | memory {T x e sc i} : T ≠ .named "#sliceBase" → MemoryRequest C R T x e sc i →
      Writes (.declMemory T x (some e)) sc i sc
  | sliceBase {x e sc i} : SliceBaseRequest C R x e sc i →
      Writes (.declMemory (.named "#sliceBase") x (some e)) sc i sc
  | receiverPush {f args a sc i} : PushAsked C R f args a sc i → Writes (pushOn (.call f args) a) sc i sc
  /-- `pushValue`, in four constructors: the landed relations of a push do not keep the run of `pushed`
  (`PushRequest`) or tie the getter call to the argument (`Asks`). -/
  | pushFirst {b a Γ r x sc e i} : (∀ f args, b ≠ .call f args) →
      Prepared C sc Γ (pushOn b a) (pushOn r x) → e ∈ hoistedFirst x r → Requests C R e i →
      Writes (pushOn b a) sc i sc
  | pushCopy {b a Γ g as x sc} (T y z) : (∀ f args, b ≠ .call f args) →
      Prepared C sc Γ (pushOn b a) (pushOn (.call g as) x) → C.evalOrder.binaryLeftToRight = true →
      (g = "constructor" ∨ sc.funs.any (·.1 == g) = true) →
      Writes (pushOn b a) sc (.stmt (.declMemory T y (some (.name z)))) sc
  | pushGetter {b a Γ r x g as x' sc} : (∀ f args, b ≠ .call f args) →
      Prepared C sc Γ (pushOn b a) (pushOn r x) → Received R x r g as x' →
      Writes (pushOn b a) sc (getterCall g as) sc
  | pushArgument {b a Γ r x g as x' st memo result next nextMemo sc i} : (∀ f args, b ≠ .call f args) →
      Prepared C sc Γ (pushOn b a) (pushOn r x) → Received R x r g as x' →
      k (getterCall g as) sc st memo = .ok ((result, next), nextMemo) → StorageArray result.1 →
      Requests C R x' i → Writes (pushOn b a) sc i sc
  | pushMany {b a a' args Γ r x x' xs sc i} :
      Prepared C sc Γ (.call (.field b "push") (a :: a' :: args))
        (.call (.field r "push") (x :: x' :: xs)) →
      Asks C R sc (fun _ _ => False) "push" r (x :: x' :: xs) i →
      Writes (.call (.field b "push") (a :: a' :: args)) sc i sc

/-- The pairs of `StatementComputedCallGeneralOrder.Comparisons`, with its premises. -/
inductive ComputedSite (s : RawStmt) (sc : ElabScope) : Call → Prop
  | builtin {Γ es es' e i st memo next nextMemo} : PreparedCall C sc Γ s (.eval es) (.eval es') →
      e ∈ es' → Requests C R e i →
      DecodeReachedV2 k (fun K => eagerArgsWith C (callBodyRec C K).hoist es' true) sc st memo
        ⟨i, sc, next, nextMemo⟩ → ComputedSite s sc i
  | argument {Γ as as' e i st memo next nextMemo} :
      PreparedCall C sc Γ s (.call (.name callValueName) as) (.call (.name callValueName) as') →
      e ∈ as' → Requests C R e i →
      DecodeReached k (fun K => (callBodyRec C K).hoistCallArgs callValueName as') sc st memo
        ⟨i, sc, next, nextMemo⟩ → ComputedSite s sc i
  | lateCopy {Γ as as' T y x st memo next nextMemo} :
      PreparedCall C sc Γ s (.call (.name callValueName) as) (.call (.name callValueName) as') →
      DecodeReached k (fun K => (callBodyRec C K).hoistCallArgs callValueName as') sc st memo
        ⟨.stmt (.declMemory T y (some (.name x))), sc, next, nextMemo⟩ →
      ComputedSite s sc (.stmt (.declMemory T y (some (.name x))))
  | dispatch {Γ as as' st memo P actual next nextMemo} :
      PreparedCall C sc Γ s (.call (.name callValueName) as) (.call (.name callValueName) as') →
      (callBodyRec C k).hoistCallArgs callValueName as' sc st memo =
        .ok (((P, actual), next), nextMemo) →
      ComputedSite s sc (.callRet callValueName actual none 256 false false false false)

/-- `s` is the tuple form `tuple` at `#sliceDecode(view, rest…)`. -/
inductive SliceTuple : RawStmt → (RawExpr → RawStmt) → RawExpr → List RawExpr → Prop
  | decl (vs view rest) :
      SliceTuple (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) (.tupleDecl vs) view rest
  | assign (ls view rest) :
      SliceTuple (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) (.tupleAssign ls) view rest

/-- The scope part of the weighted rank, at any potential. -/
abbrev scopePart (i : Call) (sc : ElabScope) : Nat × Nat × Nat :=
  (ElabV3.weightedRank C (fun _ _ => 0) i sc).1

/-- `i` at `sc'` is a site of a trace of the resumed `abi.decode` tuple, after the opening and its
statements have run at `k`. -/
def ResumedSite (s : RawStmt) (sc : ElabScope) (i : Call) (sc' : ElabScope) : Prop :=
  ∃ tuple view rest st memo opened mid mm P next nm st' memo', SliceTuple s tuple view rest ∧
    sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) ∧
    (callBodyRec C k).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm) ∧
    DecodeReachedV2 k (fun K => knotF C K (.stmt (resumed tuple rest opened.1))) sc next nm
      ⟨i, sc', st', memo'⟩

/-- The sites of the resumed tuple at which `p` has to drop: the scope part does not already. -/
def Resumed (s : RawStmt) (sc : ElabScope) (i : Call) (sc' : ElabScope) : Prop :=
  ResumedSite C k s sc i sc' ∧
    ¬ WellFoundedRelation.rel (scopePart C i sc') (scopePart C (.stmt s) sc)

/-- **The named hypothesis of the resume fields**: no site of the resumed tuple has a higher scope part
than the statement. It speaks of no potential but through `k`. -/
def ResumeScoped : Prop := ∀ s sc i sc', Resumed C k s sc i sc' →
  scopePart C i sc' = scopePart C (.stmt s) sc

/-- The pairs of call statements and of tuples decoded from a slice. -/
inductive Calls : RawStmt → ElabScope → Call → ElabScope → Prop
  | callName {f args sc Γ i} : NamedSite C R f args sc Γ i → Calls (.call (.name f) args) sc i sc
  | callMember {b m args sc i} : m ≠ "push" → m ≠ "pop" → m ≠ "transfer" →
      ComputedSite C R k (.call (.field b m) args) sc i → Calls (.call (.field b m) args) sc i sc
  | callValue {f args sc i} : (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) →
      ComputedSite C R k (.call f args) sc i → Calls (.call f args) sc i sc
  | opened {s tuple view rest sc st memo opened mid mm t st' memo'} : SliceTuple s tuple view rest →
      sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) →
      DecodeStmtReached C k sc opened.2 mid mm t st' memo' → Calls s sc (.stmt t) sc
  | resume {s sc i sc'} : Resumed C k s sc i sc' → Calls s sc i sc'

end Relations

/-! ## The inputs of each relation -/
section Inputs
variable (C : Contract) (R : RawExpr → RawExpr → Prop) {α : Type} [WellFoundedRelation α]
  (p : Call → ElabScope → α)

/-- `p` drops strictly from the parent to the child at every pair of `Rel`. -/
abbrev Drops (Rel : RawStmt → ElabScope → Call → ElabScope → Prop) : Prop :=
  ∀ ⦃s sc i sc'⦄, Rel s sc i sc' → Lower p i sc' s sc

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

set_option hygiene false in
/-- The type of a field of `Own C R p`, so that no field is written a second time. -/
local macro "own% " f:ident : term => `(type_of% (@$f _ C R _ _ p _ ?_))

/-- The inputs of `StatementClosed.selected` that `Core` covers. Each `own%` is that field of `Own`. -/
structure CoreInputs : Prop where
  (branch : BranchBoundsV2 C p) (hoist : HoistBoundsV2 C R p Chosen) (nested : Nested C p)
  (transfer : own% Own.transfer) (loweredLoop : own% Own.loweredLoop) (tryCall : own% Own.tryCall)
  (sendOperands : own% Own.sendOperands) (sendBody : own% Own.sendBody)
  (sendWrite : own% Own.sendWrite) (sendNested : own% Own.sendNested)
  (revertErr : own% Own.revertErr) (requireErr : own% Own.requireErr)

/-- The fields of `StatementClosed.Own` that `Writes` covers. -/
structure WriteInputs : Prop where
  (declInitLow : own% Own.declInitLow) (declInitCalled : own% Own.declInitCalled)
  (assignLow : own% Own.assignLow) (assignCalled : own% Own.assignCalled)
  (storageWhole : own% Own.storageWhole) (storageArgument : own% Own.storageArgument)
  (storageLateCopy : own% Own.storageLateCopy) (storageResult : own% Own.storageResult)
  (memoryLow : own% Own.memoryLow) (memoryCalled : own% Own.memoryCalled)
  (opAssignOther : own% Own.opAssignOther) (sliceBase : own% Own.sliceBase)
  (pushOpAssign : own% Own.pushOpAssign) (pushIncDec : own% Own.pushIncDec)
  (receiverPush : own% Own.receiverPush) (pushValue : own% Own.pushValue)
  (pushManyGetter : own% Own.pushManyGetter) (pushManyLateCopy : own% Own.pushManyLateCopy)
  (pushManyOrdinary : own% Own.pushManyOrdinary)

/-- The fields of `StatementClosed.Own` that `Calls` covers. -/
structure CallInputs : Prop where
  (callName : own% Own.callName) (callMember : own% Own.callMember) (callValue : own% Own.callValue)
  (declPrelude : own% Own.declPrelude) (declResume : own% Own.declResume)
  (assignPrelude : own% Own.assignPrelude) (assignResume : own% Own.assignResume)

end Inputs

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C} {α : Type}
  [WellFoundedRelation α] {p : Call → ElabScope → α} {s : RawStmt} {sc sc' : ElabScope} {i : Call}

local notation "knot" => knotWith (ElabV3.weightedRank C p) C

/-! ## The weighted rank at a kept scope part -/

omit [FreshNames] in
/-- Where the scope part is that of the statement, the weighted rank drops exactly if `p` does. -/
theorem under_iff (same : scopePart C i sc' = scopePart C (.stmt s) sc) {st memo} :
    Under C p s sc ⟨i, sc', st, memo⟩ ↔ Lower p i sc' s sc := by
  change Prod.Lex _ _ (scopePart C i sc', _) (scopePart C (.stmt s) sc, _) ↔ _
  rw [same]
  refine ⟨fun h => ?_, .right _⟩
  cases h with
  | left _ _ h => exact absurd h fun h =>
      WellFoundedRelation.wf.fix (C := fun a => ¬ WellFoundedRelation.rel a a) (fun a ih h => ih a h h) _ h
  | right _ h => exact h

omit [FreshNames] in
theorem under_stmt {t st memo} : Under C p s sc ⟨.stmt t, sc, st, memo⟩ ↔ Lower p (.stmt t) sc s sc :=
  under_iff (i := .stmt t) (s := s) (sc' := sc) (show scopePart C _ _ = scopePart C _ _ from rfl)

/-- Every request of `revert e(args);` is made at the scope of the statement, and by no constructor. -/
theorem revertSite_scope {e args} (h : RevertSite C R k e args sc i sc') :
    scopePart C i sc' = scopePart C (.stmt (.revertErr e args)) sc ∧ sc' = sc := by
  cases h with
  | argument _ ha q =>
    clear ha
    refine ⟨?_, rfl⟩
    induction q with
    | operand _ _ ih => exact ih
    | _ => rfl
  | encode _ _ reached =>
    obtain rfl := ((standard_covered (V := fun _ => True) false _ _ _ (fun _ _ => trivial)
      (fun _ _ => trivial) _ sc _ _).1 _ _ _ _ _ reached).1
    exact ⟨rfl, rfl⟩
  | memory _ _ _ _ reached =>
    obtain rfl := ((bytes_shape (V := fun _ => True) trivial _ sc _ _).1 _ _ _ _ _ reached).1
    exact ⟨rfl, rfl⟩

/-- Close a comparison by the hypothesis whose guards are in the context. -/
local macro "asked" : tactic => `(tactic| solve_by_elim (maxDepth := 12))

section Equivalences
variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-! ## Core -/

/-- **The core inputs are the drops at `Core`**, at any potential. -/
theorem core_iff : Drops p (Core C R knot) ↔ CoreInputs C R p := by
  constructor
  · intro h
    have low {e args sc i sc' st memo} (site : RevertSite C R knot e args sc i sc') :
        Under C p (.revertErr e args) sc ⟨i, sc', st, memo⟩ :=
      (under_iff (revertSite_scope site).1).mpr (h (.revertErr site))
    exact {
      branch := ⟨fun _ _ _ _ _ hs => h (.branch hs), fun _ _ _ _ _ ht => h (.body ht),
        fun _ _ _ => h .message, fun _ _ _ _ _ _ prep lit => h (.reason prep lit)⟩
      hoist := ⟨fun _ _ _ _ chosen one prep _ he _ q => h (.own chosen one prep he q),
        fun _ form _ _ _ x _ _ chosen prep out => by
          rcases form with rfl | rfl
          · exact h (.reasonData x chosen prep out)
          · exact h (.rawData x prep out),
        fun _ _ _ _ _ x _ _ _ prep out => h (.held x prep out), fun _ _ x _ _ => h (.read x)⟩
      nested := ⟨fun _ _ _ ht => h (.block ht), fun _ _ _ lowered _ ht => h (.unchecked lowered ht),
        fun _ _ _ mode _ ht => h (.checked mode ht),
        fun _ _ _ _ _ source prep low _ ht => h (.loop source prep low ht)⟩
      transfer := fun _ _ _ _ _ _ prep _ q => h (.transfer prep q)
      loweredLoop := fun _ _ _ _ _ _ _ prep _ he _ q => h (.loweredLoop prep he q)
      sendOperands := fun _ _ _ _ _ _ _ _ _ prep _ he _ q => h (.sendOperand prep he q)
      sendBody := fun _ _ _ _ _ _ _ _ _ prep _ out _ found plain => h (.sendBody prep out found plain)
      sendWrite := fun _ _ _ _ _ _ _ _ _ prep b => h (.sendWrite b prep)
      sendNested := fun _ _ _ _ _ _ _ _ _ prep => h (.sendNested prep)
      revertErr := ⟨fun _ _ _ _ _ run _ ha _ q => h (.revertErr (.argument run ha q)),
        fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ st memo reached =>
          low (st := st) (memo := memo) (.encode run ready reached),
        fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached =>
          low (.memory run ready encoded shape reached)⟩
      requireErr := fun _ _ _ _ _ => ⟨fun l q m r => h (.requireErr (.hoist ⟨_, l, q⟩ m r)),
        fun l q m => h (.requireErr (.branch ⟨_, l, q⟩ m)),
        fun l q m => h (.requireErr (.literal ⟨_, l, q⟩ m)),
        fun x l q m r => h (.requireErr (.holder x ⟨_, l, q⟩ m r)),
        fun x l q m => h (.requireErr (.read x ⟨_, l, q⟩ m))⟩
      tryCall := fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ prep _ ha _ q => h (.tryCall (.operand prep ha q)),
        fun declared entry _ targets len simple => h (.tryCall (.attempt targets declared entry len simple)),
        fun _ ht => h (.tryCall (.check ht)), fun _ ht => h (.tryCall (.own ht)),
        fun _ ht => h (.tryCall (.clause ht)), fun _ _ _ hk => h (.tryCall (.binder hk))⟩ }
  · intro h s sc i sc' q
    cases q with
    | branch hs => exact h.branch.branch _ _ _ _ _ hs
    | body ht => exact h.branch.body _ _ _ _ _ ht
    | message => exact h.branch.message _ _ _
    | reason prep lit => exact h.branch.reason _ _ _ _ _ _ prep lit
    | own chosen one prep he q => exact h.hoist.own _ _ _ _ chosen one prep _ he _ q
    | reasonData x chosen prep out => exact h.hoist.data _ (.inl rfl) _ _ _ x _ _ chosen prep out
    | rawData x prep out => exact h.hoist.data _ (.inr rfl) _ _ _ x _ _ trivial prep out
    | held x prep out => exact h.hoist.held _ _ _ _ _ x _ _ trivial prep out
    | read x => exact h.hoist.read _ _ x _ trivial
    | block ht => exact h.nested.block _ _ _ ht
    | unchecked lowered ht => exact h.nested.unchecked _ _ _ lowered _ ht
    | checked mode ht => exact h.nested.checked _ _ _ mode _ ht
    | loop source prep low ht => exact h.nested.loop _ _ _ _ _ source prep low _ ht
    | transfer prep q => exact h.transfer _ _ _ _ _ _ prep _ q
    | loweredLoop prep he q => exact h.loweredLoop _ _ _ _ _ _ _ prep _ he _ q
    | sendOperand prep he q => exact h.sendOperands _ _ _ _ _ _ _ _ _ prep _ he _ q
    | sendBody prep out found plain => exact h.sendBody _ _ _ _ _ _ _ _ _ prep _ out _ found plain
    | sendWrite b prep => exact h.sendWrite _ _ _ _ _ _ _ _ _ prep b
    | sendNested prep => exact h.sendNested _ _ _ _ _ _ _ _ _ prep
    | tryCall q =>
      cases q with
      | operand prep ha q => exact (h.tryCall ..).operand _ _ prep _ ha _ q
      | attempt targets declared entry len simple =>
        exact (h.tryCall ..).attempt declared entry _ targets len simple
      | check ht => exact (h.tryCall ..).check _ ht
      | own ht => exact (h.tryCall ..).own _ ht
      | clause ht => exact (h.tryCall ..).clause _ ht
      | binder hk => exact (h.tryCall ..).binder _ _ _ hk
    | requireErr q =>
      cases q with
      | hoist l m r => obtain ⟨_, l, q⟩ := l; exact (h.requireErr ..).hoist l q m r
      | branch l m => obtain ⟨_, l, q⟩ := l; exact (h.requireErr ..).branch l q m
      | literal l m => obtain ⟨_, l, q⟩ := l; exact (h.requireErr ..).literal l q m
      | holder x l m r => obtain ⟨_, l, q⟩ := l; exact (h.requireErr ..).holder x l q m r
      | read x l m => obtain ⟨_, l, q⟩ := l; exact (h.requireErr ..).read x l q m
    | revertErr q =>
      have same := (revertSite_scope q).1
      cases q with
      | argument run ha q => exact h.revertErr.argument _ _ _ _ _ run _ ha _ q
      | @encode _ _ _ _ _ st memo _ _ _ _ _ run ready reached =>
        exact (under_iff (st := st) (memo := memo) same).mp
          (h.revertErr.encode _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ _ reached)
      | memory run ready encoded shape reached =>
        exact (under_iff same).mp
          (h.revertErr.memory _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached)

/-! ## Writes -/

/-- **The write inputs are the drops at `Writes`**, at any potential. -/
theorem writes_iff : Drops p (Writes C R knot) ↔ WriteInputs C R p := by
  constructor
  · intro h
    exact {
      declInitLow := fun _ _ _ _ _ _ prep _ q => h (.site (.declLow prep q))
      declInitCalled := fun _ _ _ _ _ _ prep _ _ left res w => h (.site (.declCalled res w prep left))
      assignLow := fun _ _ _ _ _ _ prep _ q => h (.site (.assignLow prep q))
      assignCalled := fun _ _ _ _ _ _ prep _ _ left =>
        have low {i} (q) := h (i := i) (.site (.assignCalled prep left q))
        ⟨fun _ _ => low fun _ b => b.result _ _,
          fun _ _ callee _ _ _ _ he hs => low fun _ b => b.capture _ _ callee _ _ _ _ he hs,
          fun _ _ callee _ _ _ _ _ ht len count scope fail =>
            low fun _ b => b.tree _ _ callee _ _ _ _ _ ht len count scope fail⟩
      storageWhole := fun _ _ _ _ _ _ prep no _ q => h (.storage (.whole prep no q))
      storageArgument := fun _ _ _ _ _ _ _ prep known _ ha _ q => h (.storage (.argument prep known ha q))
      storageLateCopy := fun _ _ _ _ _ _ _ prep known order U y z =>
        h (.storage (.lateCopy U y z prep known order))
      storageResult := fun _ _ _ _ _ _ prep _ _ result _ _ _ typed shape =>
        h (.storage (.result prep result typed shape))
      memoryLow := fun _ _ _ other _ _ r prep =>
        have low {i} (q) := h (i := i) (.memory other ⟨_, _, prep, q⟩)
        ⟨fun _ _ eq _ q => low (.hoist (by rw [eq]; rfl) q),
          fun whole _ q => low (.hoist (a := r) (by
            cases r <;> first | rfl | exact whole.elim | exact if_neg (Bool.eq_false_iff.mp whole)) q),
          fun _ _ eq known _ ha _ q => low (.argument eq known ha q),
          fun _ _ eq known order declared T y z => low (.lateCopy T y z eq known order declared)⟩
      memoryCalled := fun _ _ _ other _ _ _ prep _ _ left =>
        have low {i} (q) := h (i := i) (.memory other ⟨_, _, prep, .called left q⟩)
        ⟨fun _ _ empty wide => low fun _ b => b.result _ _ empty wide,
          fun _ _ callee _ _ _ _ he hs => low fun _ b => b.capture _ _ callee _ _ _ _ he hs,
          fun _ _ callee _ _ _ _ _ ht len count scope fail =>
            low fun _ b => b.tree _ _ callee _ _ _ _ _ ht len count scope fail⟩
      opAssignOther := ⟨fun _ _ _ _ _ _ _ other prep _ q => h (.site (.operand other prep (.inl q))),
        fun _ _ _ _ _ _ _ other prep _ q => h (.site (.operand other prep (.inr q))),
        fun _ _ _ _ _ _ _ other rw prep _ _ _ _ hl hr run called =>
          h (.site (.rewritten other rw prep hl hr run called))⟩
      pushOpAssign := fun _ _ _ _ wraps _ _ _ prep _ ht => h (.site (.push wraps prep ht))
      pushIncDec := fun _ _ _ wraps _ _ prep _ ht => h (.site (.step wraps prep ht))
      sliceBase := ⟨fun _ _ _ _ q => h (.sliceBase (.base q)), fun _ _ _ _ _ out _ path typed _ prep =>
        have low {i} (q) := h (i := i) (.sliceBase (.declared path out typed prep q))
        ⟨fun _ reach _ q => low (.hoist reach q),
          fun _ _ eq known _ ha _ q => low (.argument eq known ha q),
          fun _ _ eq known order declared T y z => low (.lateCopy T y z eq known order declared),
          fun _ _ left => ⟨fun _ _ reached => low (.called left fun _ b => by
              rcases reached with same | ⟨_, same⟩ <;> cases same
              exact b.result none 256 rfl rfl),
            fun _ _ callee _ _ _ _ he hs _ =>
              low (.called left fun _ b => b.capture _ _ callee _ _ _ _ he hs),
            fun _ _ callee _ _ _ _ _ ht len count scope fail _ =>
              low (.called left fun _ b => b.tree _ _ callee _ _ _ _ _ ht len count scope fail)⟩⟩⟩
      receiverPush := ⟨fun _ _ _ _ _ _ _ prep _ he _ q => h (.receiverPush (.request prep (.first he q))),
        fun _ _ _ _ T y x => h (.receiverPush (.late T y x)),
        fun _ _ _ _ _ _ _ _ _ _ prep got => h (.receiverPush (.request prep (.getter got))),
        fun _ _ _ _ _ _ _ _ _ _ prep got _ q => h (.receiverPush (.request prep (.pushed got q)))⟩
      pushValue := fun _ _ plain => ⟨fun _ _ _ _ prep _ he _ q => h (.pushFirst plain prep he q),
        fun _ _ _ _ _ prep order known T y z => h (.pushCopy T y z plain prep order known),
        fun _ _ _ _ _ _ _ prep got => h (.pushGetter plain prep got),
        fun _ _ _ _ _ _ _ prep got _ _ _ _ _ run array _ q => h (.pushArgument plain prep got run array q)⟩
      pushManyGetter := fun _ _ _ _ _ _ _ _ _ _ _ prep _ ha _ q => h (.pushMany prep (.argument rfl ha q))
      pushManyLateCopy := fun _ _ _ _ _ _ _ _ _ _ _ prep order known T y x =>
        h (.pushMany prep (.late T y x rfl order known))
      pushManyOrdinary := fun _ _ _ _ _ _ _ _ _ _ plain prep _ hx _ q =>
        h (.pushMany prep (.operand plain hx q)) }
  · intro h s sc i sc' q
    cases q with
    | site q =>
      cases q with
      | declLow prep q => exact h.declInitLow _ _ _ _ _ _ prep _ q
      | declCalled res w prep left => exact h.declInitCalled _ _ _ _ _ _ prep _ _ left res w
      | assignLow prep q => exact h.assignLow _ _ _ _ _ _ prep _ q
      | assignCalled prep left q => exact q _ (h.assignCalled _ _ _ _ _ _ prep _ _ left)
      | operand other prep q => 
        exact q.elim (h.opAssignOther.left _ _ _ _ _ _ _ other prep _)
          (h.opAssignOther.right _ _ _ _ _ _ _ other prep _)
      | rewritten other rw prep hl hr run called =>
        exact h.opAssignOther.rewritten _ _ _ _ _ _ _ other rw prep _ _ _ _ hl hr run called
      | push wraps prep ht => exact h.pushOpAssign _ _ _ _ wraps _ _ _ prep _ ht
      | step wraps prep ht => exact h.pushIncDec _ _ _ wraps _ _ prep _ ht
    | storage q =>
      cases q with
      | whole prep no q => exact h.storageWhole _ _ _ _ _ _ prep no _ q
      | argument prep known ha q => exact h.storageArgument _ _ _ _ _ _ _ prep known _ ha _ q
      | lateCopy U y z prep known order => exact h.storageLateCopy _ _ _ _ _ _ _ prep known order U y z
      | result prep out typed shape => exact h.storageResult _ _ _ _ _ _ prep _ _ out _ _ _ typed shape
    | memory other q =>
      obtain ⟨_, r, prep, q⟩ := q
      have low := h.memoryLow _ _ _ other _ _ _ prep
      cases q with
      | hoist reach q =>
        cases r with
        | newArr U n => cases reach; exact low.size _ _ rfl _ q
        | call f as =>
          simp only [StatementSliceBaseGeneralOrder.initializerHoist] at reach
          split at reach <;> cases reach
          exact low.whole (Bool.eq_false_iff.mpr ‹_›) _ q
        | _ => cases reach; exact low.whole trivial _ q
      | argument eq known ha q => exact low.argument _ _ eq known _ ha _ q
      | lateCopy T y z eq known order declared => exact low.lateCopy _ _ eq known order declared T y z
      | called left q => exact q _ (h.memoryCalled _ _ _ other _ _ _ prep _ _ left)
    | sliceBase q =>
      cases q with
      | base q => exact h.sliceBase.base _ _ _ _ q
      | declared path out typed prep q =>
        have low := h.sliceBase.initializer _ _ _ _ _ out _ path typed _ prep
        cases q with
        | hoist reach q => exact low.hoist _ reach _ q
        | argument eq known ha q => exact low.argument _ _ eq known _ ha _ q
        | lateCopy T y z eq known order declared => exact low.lateCopy _ _ eq known order declared T y z
        | called left q =>
          have b := low.result _ _ left
          exact q (Lower p · sc _ sc) ⟨fun _ _ empty wide => by subst empty wide; exact b.result _ _ (.inl rfl),
            fun _ _ callee _ _ _ _ he hs => b.capture _ _ callee _ _ _ _ he hs (.inr ⟨_, rfl⟩),
            fun _ _ callee _ _ _ _ _ ht len count scope fail =>
              b.tree _ _ callee _ _ _ _ _ ht len count scope fail (.inr ⟨_, rfl⟩)⟩
    | receiverPush q =>
      obtain ⟨_, _, _, _⟩ := h.receiverPush
      clear h; rcases q with _ | ⟨_, _ | _ | _⟩ <;> asked
    | pushFirst plain prep he q => exact (h.pushValue _ _ plain).first _ _ _ _ prep _ he _ q
    | pushCopy T y z plain prep order known =>
      exact (h.pushValue _ _ plain).lateCopy _ _ _ _ _ prep order known T y z
    | pushGetter plain prep got => exact (h.pushValue _ _ plain).getter _ _ _ _ _ _ _ prep got
    | pushArgument plain prep got run array q =>
      exact (h.pushValue _ _ plain).pushed _ _ _ _ _ _ _ prep got _ _ _ _ _ run array _ q
    | pushMany prep q =>
      cases q with
      | argument eq ha q => subst eq; exact h.pushManyGetter _ _ _ _ _ _ _ _ _ _ _ prep _ ha _ q
      | late T y z eq order known =>
        subst eq; exact h.pushManyLateCopy _ _ _ _ _ _ _ _ _ _ _ prep order known T y z
      | operand other he q => exact h.pushManyOrdinary _ _ _ _ _ _ _ _ _ _ other prep _ he _ q
      | result one => simp at one
      | pushed _ eq => cases eq

/-! ## Calls -/

/-- The comparisons of a computed call are the drops at `ComputedSite`. -/
theorem computed_iff : (∀ i, ComputedSite C R knot s sc i → Lower p i sc s sc) ↔
    ∀ Γ, StatementComputedCallGeneralOrder.Comparisons C R p s sc Γ := by
  constructor
  · exact fun h Γ => ⟨fun _ _ prep _ he _ q _ _ _ _ reached => h _ (.builtin prep he q reached),
      fun _ _ prep _ he _ q _ _ _ _ reached => h _ (.argument prep he q reached),
      fun _ _ prep _ _ _ _ _ _ _ reached => h _ (.lateCopy prep reached),
      fun _ _ prep _ _ _ _ _ _ run => h _ (.dispatch prep run)⟩
  · intro h i q
    cases q with
    | builtin prep he q reached => exact (h _).builtin _ _ prep _ he _ q _ _ _ _ reached
    | argument prep he q reached => exact (h _).argument _ _ prep _ he _ q _ _ _ _ reached
    | lateCopy prep reached => exact (h _).lateCopy _ _ prep _ _ _ _ _ _ _ reached
    | dispatch prep run => exact (h _).dispatch _ _ prep _ _ _ _ _ _ run

/-- **The call inputs from the drops at `Calls`**, at any potential, given `ResumeScoped`. -/
theorem calls_inputs (kept : ResumeScoped C knot) (h : Drops p (Calls C R knot)) :
    CallInputs C R p := by
  have first {s tuple view rest} (form : SliceTuple s tuple view rest) (sc st memo) :
      StatementSliceTuplesGeneralOrder.PreludeDecrease C p s view sc st memo :=
    fun _ _ _ opening _ st' memo' reached => (under_stmt (C := C) (st := st') (memo := memo')).mpr
      (h (.opened form opening reached))
  have resume {s tuple view rest sc st memo opened mid mm P next nm} (form : SliceTuple s tuple view rest)
      (opening : sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm))
      (run : (callBodyRec C knot).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm)) :
      Below C knot (Under C p s sc) (fun K => knotF C K (.stmt (resumed tuple rest opened.1))) sc next nm := by
    obtain ⟨sites, trace⟩ := knotF_stmt_trace_exists_v2 C knot (resumed tuple rest opened.1) sc next nm
    refine ⟨sites, trace, fun ⟨i, sc', st', memo'⟩ mem => ?_⟩
    by_cases lower : WellFoundedRelation.rel (scopePart C i sc') (scopePart C (.stmt s) sc)
    · exact .left _ _ lower
    · have site : Resumed C knot s sc i sc' :=
        ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, form, opening, run, sites, trace, mem⟩, lower⟩
      exact (under_iff (kept _ _ _ _ site)).mpr (h (.resume site))
  exact {
    callName := fun f _ _ _ => ⟨fun _ prep _ q => h (.callName (.discard prep q)),
      fun _ prep free whole _ q => h (.callName (.builtin prep free whole q)),
      fun _ _ _ _ prep free part op _ q => h (.callName (.modular prep free part op q)),
      fun _ prep guard _ ha _ q => h (.callName (.argument prep guard ha q)),
      fun _ prep guard order known _ _ _ => h (.callName (.lateCopy prep guard order known)),
      fun _ prep guard no _ out len => h (.callName (.callRet (t := false) prep guard no out len)),
      fun _ prep guard name top _ out len => by
        subst name; exact h (.callName (.callRet (t := true) prep guard ⟨rfl, top⟩ out len))⟩
    callMember := fun _ _ _ push pop transfer _ =>
      computed_iff.mp fun _ q => h (.callMember push pop transfer q)
    callValue := fun _ _ name member _ => computed_iff.mp fun _ q => h (.callValue name member q)
    declPrelude := fun vs view rest => first (.decl vs view rest)
    declResume := fun vs view rest _ _ _ _ _ _ opening _ _ _ => resume (.decl vs view rest) opening
    assignPrelude := fun ls view rest => first (.assign ls view rest)
    assignResume := fun ls view rest _ _ _ _ _ _ opening _ _ _ => resume (.assign ls view rest) opening }

/-- **`Calls` asks for no more than the call inputs give**, but at the sites of a resumed tuple: these
belong to `declResume` and `assignResume`, whose converse is not proved. -/
theorem calls_drop (h : CallInputs C R p) (q : Calls C R knot s sc i sc') :
    Lower p i sc' s sc ∨ Resumed C knot s sc i sc' := by
  cases q with
  | callName q =>
    left
    cases q with
    | discard prep q => exact (h.callName _ _ _ _).discard _ prep _ q
    | builtin prep free whole q => exact (h.callName _ _ _ _).builtin _ prep free whole _ q
    | modular prep free part op q => exact (h.callName _ _ _ _).modular _ _ _ _ prep free part op _ q
    | argument prep guard ha q => exact (h.callName _ _ _ _).argument _ prep guard _ ha _ q
    | lateCopy prep guard order known => exact (h.callName _ _ _ _).lateCopy _ prep guard order known _ _ _
    | @callRet _ _ t prep guard name out len =>
      cases t with
      | false => exact (h.callName _ _ _ _).ordinary _ prep guard name _ out len
      | true => obtain ⟨rfl, top⟩ := name; exact (h.callName _ _ _ _).constructor _ prep guard rfl top _ out len
  | callMember push pop transfer q => exact .inl (computed_iff.mpr (h.callMember _ _ _ push pop transfer _) _ q)
  | callValue name member q => exact .inl (computed_iff.mpr (h.callValue _ _ name member _) _ q)
  | @opened _ _ _ _ _ _ _ _ _ _ _ st' memo' form opening reached =>
    refine .inl ((under_stmt (C := C) (st := st') (memo := memo')).mp ?_)
    cases form with
    | decl vs view rest => exact h.declPrelude vs _ _ _ _ _ _ _ _ opening _ _ _ reached
    | assign ls view rest => exact h.assignPrelude ls _ _ _ _ _ _ _ _ opening _ _ _ reached
  | resume q => exact .inr q

/-! ## The assembly -/

/-- `StatementClosed.Own` from the inputs of the three relations. -/
theorem own_of_inputs (core : CoreInputs C R p) (writes : WriteInputs C R p) (calls : CallInputs C R p) :
    Own C R p :=
  { core, writes, calls with }

/-- **The Stmt arm's assumption** from the drops at the three relations, for a potential in any
well-founded order. The drops, `WithinV2`, `Open` and `ResumeScoped` are hypotheses. -/
theorem selected_of_drops (out : WithinV2 C R p) (kept : ResumeScoped C knot)
    (core : Drops p (Core C R knot)) (writes : Drops p (Writes C R knot))
    (calls : Drops p (Calls C R knot)) (rest : Open C p) : StmtSelectedDecreases C p :=
  have core := core_iff.mp core
  StatementClosed.selected out core.branch core.hoist core.nested
    (own_of_inputs core (writes_iff.mp writes) (calls_inputs kept calls)) rest

end Equivalences

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.core_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms core_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.writes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writes_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.calls_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_drop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.selected_of_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected_of_drops

end Solidity.ElabKnotLaws.RankClosed.StatementRequestSites
