import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2.Stratified

/-!
# The comparison inputs of a statement, as three relations

`StatementAnyRank` lists the plain comparisons of `StatementClosed.selected` field by field, as pairs of a
requested child and its parent statement, each at its scope (`Edges`). The fields that speak of runs of the
measured knot stay whole there, in `Runs`. Here the pairs of `Runs` are added, and all pairs but those of
`Open` are sorted into three relations. `Holds Rel p` says that `p` drops strictly from the parent to the child at
every pair. The theorems on inputs hold for any `p` in a type with a decidable well-founded relation.

**The drops are hypotheses.** No comparison is proved at a concrete rank, no rank is defined, and
`Solidity.Goals.elabKernelTotal` is not proved here.

| relation | pairs | from the drops | back |
|---|---|---|---|
| `Core` | `BranchBoundsV2`, `HoistBoundsV2` at `Chosen`, `Nested`; of `Own`: `transfer`, `loweredLoop`, `tryCall`, the four `send…`, `revertErr`, `requireErr` | `core_iff` | `core_iff` |
| `Writes` | of `Own`: `declInit…`, `assign…`, `storage…`, `memory…`, `opAssignOther`, `pushOpAssign`, `pushIncDec`, `sliceBase`, `receiverPush`, `pushValue`, `pushMany…` | `writes_iff` | `writes_iff` |
| `Calls` | of `Own`: `callName`, `callMember`, `callValue`, `declPrelude`, `assignPrelude`, `declResume`, `assignResume` | `calls_inputs`, given `ResumeScoped` | `calls_drop`, but for the two resume fields |

`own_of_inputs` gives `Own`, and `selected_of_drops` the assumption of the Stmt arm, with `WithinV2`, `Open` and
`ResumeScoped` as further hypotheses. The relations take a knot `k`, since guards speak of its runs; the
inputs of `p` are the relations at the knot measured by `p`.

**Fields that compare the weighted rank, not `p` itself:**

* `encode` and `memory` of `revertErr`, and the two prelude fields. The child has
  the scope part of the parent there (`revertSite_scope`; by definition for a prelude), so the weighted rank
  drops exactly if `p` does (`under_iff`).
* The two resume fields ask for one trace of the resumed `abi.decode` tuple whose sites all have a lower
  weighted rank. A trace exists (`knotF_stmt_trace_exists_v2`), and `Resumed` holds at the sites of every
  trace unless their scope part already drops. That the scope part does not rise is the hypothesis
  `ResumeScoped`; a drop of `p` cannot make up for a rise there. The converse is not proved: the field speaks
  of one trace, and that all traces have the same sites is not shown here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementRequestSites
open Semantics ElabV2 ElabAgree ElabAgree.StmtDecreases StatementAnyRank
open ElabAgree.StmtArmConditional (StmtSelectedDecreases)
open ElabAgree.StmtTraceExistence (DecodeReachedV2 knotF_stmt_trace_exists_v2)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.HoistBuiltinDecreases.EncoderStatements (standard_covered bytes_shape)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall Received StorageArray)
open AnyHoistV2 (WithinV2 BranchBoundsV2 HoistBoundsV2)
open StatementClosed (Chosen Lower Nested Own Open)
open RaisedStatementErrors (RevertSite)
open StatementComputedCallGeneralOrder (PreparedCall)
open StatementSliceTuplesGeneralOrder (PreludeDecrease resumed)

variable [FreshNames]

/-! ## The relations -/

/-- The three parts of the statement inputs. -/
inductive Part | core | writes | calls

/-- The part of a field of `Own`. -/
def part : OwnField → Part
  | .transfer | .loweredLoop | .sendOperands | .sendBody | .sendWrite | .sendNested | .revertErrArgument
  | .requireErrHoist | .requireErrBranch | .requireErrLiteral | .requireErrHolder | .requireErrRead
  | .tryOperand | .tryAttempt | .tryCheck | .tryOwn | .tryClause | .tryBinder => .core
  | .callNameDiscard | .callNameBuiltin | .callNameModular | .callNameArgument | .callNameLateCopy
  | .callNameOrdinary | .callNameConstructor => .calls
  | _ => .writes

section Relations
variable (C : Contract) (R : RawExpr → RawExpr → Prop) (k : DecodeKnot C)

/-- The pairs of the branch and hoist bounds, the nested statements, transfers, sends, lowered loops, `try`
and custom errors. -/
inductive Core : Edges
  | branch {f i sc' s sc} : BranchEdge C f i sc' s sc → Core i sc' s sc
  | hoist {f i sc' s sc} : HoistEdge C R Chosen f i sc' s sc → Core i sc' s sc
  | nested {f i sc' s sc} : NestedEdge C f i sc' s sc → Core i sc' s sc
  | own {f i sc' s sc} : part f = .core → OwnEdge C R f i sc' s sc → Core i sc' s sc
  | revertErr {e args i sc' sc} : RevertSite C R k e args sc i sc' → Core i sc' (.revertErr e args) sc

/-- The pairs of the statements that write. -/
inductive Writes : Edges
  | own {f i sc' s sc} : part f = .writes → OwnEdge C R f i sc' s sc → Writes i sc' s sc
  /-- The field `pushed` of `pushValue`: its getter has run at `k`. -/
  | pushed {b a sc Γ r x g as x' st memo result next nextMemo i} : (∀ f args, b ≠ .call f args) →
      Prepared C sc Γ (pushOn b a) (pushOn r x) → Received R x r g as x' →
      k (getterCall g as) sc st memo = .ok ((result, next), nextMemo) → StorageArray result.1 →
      Requests C R x' i → Writes i sc (pushOn b a) sc

/-- The pairs of `StatementComputedCallGeneralOrder.Comparisons`, with its premises. -/
inductive ComputedSite : Edges
  | builtin {s sc Γ es es' e i st memo next nextMemo} : PreparedCall C sc Γ s (.eval es) (.eval es') →
      e ∈ es' → Requests C R e i →
      DecodeReachedV2 k (fun K => eagerArgsWith C (callBodyRec C K).hoist es' true) sc st memo
        ⟨i, sc, next, nextMemo⟩ → ComputedSite i sc s sc
  | argument {s sc Γ as as' e i st memo next nextMemo} :
      PreparedCall C sc Γ s (.call (.name callValueName) as) (.call (.name callValueName) as') →
      e ∈ as' → Requests C R e i →
      DecodeReached k (fun K => (callBodyRec C K).hoistCallArgs callValueName as') sc st memo
        ⟨i, sc, next, nextMemo⟩ → ComputedSite i sc s sc
  | lateCopy {s sc Γ as as' T y x st memo next nextMemo} :
      PreparedCall C sc Γ s (.call (.name callValueName) as) (.call (.name callValueName) as') →
      DecodeReached k (fun K => (callBodyRec C K).hoistCallArgs callValueName as') sc st memo
        ⟨.stmt (.declMemory T y (some (.name x))), sc, next, nextMemo⟩ →
      ComputedSite (.stmt (.declMemory T y (some (.name x)))) sc s sc
  | dispatch {s sc Γ as as' st memo P actual next nextMemo} :
      PreparedCall C sc Γ s (.call (.name callValueName) as) (.call (.name callValueName) as') →
      (callBodyRec C k).hoistCallArgs callValueName as' sc st memo =
        .ok (((P, actual), next), nextMemo) →
      ComputedSite (.callRet callValueName actual none 256 false false false false) sc s sc

/-- `s` is the tuple form `tuple` at `#sliceDecode(view, rest…)`. -/
inductive SliceTuple : RawStmt → (RawExpr → RawStmt) → RawExpr → List RawExpr → Prop
  | decl (vs view rest) :
      SliceTuple (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) (.tupleDecl vs) view rest
  | assign (ls view rest) :
      SliceTuple (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) (.tupleAssign ls) view rest

/-- The scope part of the weighted rank, at any potential. -/
abbrev scopePart (i : Call) (sc : ElabScope) : Nat × Nat × Nat :=
  (ElabV3.weightedRank C (fun _ _ => 0) i sc).1

/-- The sites at which `p` has to drop when the `abi.decode` tuple is resumed: `i` at `sc'` is a site of a
trace of it, after the opening and its statements have run at `k`, and the scope part does not drop. -/
def Resumed : Edges := fun i sc' s sc =>
  (∃ tuple view rest st memo opened mid mm P next nm st' memo', SliceTuple s tuple view rest ∧
    sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) ∧
    (callBodyRec C k).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm) ∧
    DecodeReachedV2 k (fun K => knotF C K (.stmt (resumed tuple rest opened.1))) sc next nm
      ⟨i, sc', st', memo'⟩) ∧
  ¬ WellFoundedRelation.rel (scopePart C i sc') (scopePart C (.stmt s) sc)

/-- **The named hypothesis of the resume fields**: no site of the resumed tuple has a higher scope part
than the statement. It speaks of no potential but through `k`. -/
def ResumeScoped : Prop := ∀ i sc' s sc, Resumed C k i sc' s sc →
  scopePart C i sc' = scopePart C (.stmt s) sc

/-- The pairs of call statements and of tuples decoded from a slice. -/
inductive Calls : Edges
  | own {f i sc' s sc} : part f = .calls → OwnEdge C R f i sc' s sc → Calls i sc' s sc
  | callMember {b m args i sc' sc} : m ≠ "push" → m ≠ "pop" → m ≠ "transfer" →
      ComputedSite C R k i sc' (.call (.field b m) args) sc → Calls i sc' (.call (.field b m) args) sc
  | callValue {f args i sc' sc} : (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) →
      ComputedSite C R k i sc' (.call f args) sc → Calls i sc' (.call f args) sc
  | opened {s tuple view rest sc st memo opened mid mm t st' memo'} : SliceTuple s tuple view rest →
      sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) →
      DecodeStmtReached C k sc opened.2 mid mm t st' memo' → Calls (.stmt t) sc s sc
  | resume {i sc' s sc} : Resumed C k i sc' s sc → Calls i sc' s sc

end Relations

/-! ## The inputs of each relation -/
section Inputs
variable (C : Contract) (R : RawExpr → RawExpr → Prop) {α : Type} [WellFoundedRelation α]
  (p : Call → ElabScope → α) [DecidableRel (WellFoundedRelation.rel (α := α))]

set_option hygiene false in
/-- The type of a field of `Runs C R p`, so that no field is written a second time. -/
local macro "runs% " f:ident : term => `(type_of% (@$f _ _ _ _ C R p ?_))

/-- The inputs of `StatementClosed.selected` that `Core` covers; `own_iff` reads `own` as fields of `Own`. -/
structure CoreInputs : Prop where
  (branch : BranchBoundsV2 C p) (hoist : HoistBoundsV2 C R p Chosen) (nested : Nested C p)
  (own : ∀ f, part f = .core → Holds (OwnEdge C R f) p)
  (encode : runs% Runs.encode) (memory : runs% Runs.memory)

/-- The inputs that `Writes` covers. -/
structure WriteInputs : Prop where
  (own : ∀ f, part f = .writes → Holds (OwnEdge C R f) p) (pushed : runs% Runs.pushed)

/-- The inputs that `Calls` covers. -/
structure CallInputs : Prop where
  (own : ∀ f, part f = .calls → Holds (OwnEdge C R f) p)
  (callMember : runs% Runs.callMember) (callValue : runs% Runs.callValue)
  (declPrelude : runs% Runs.declPrelude) (declResume : runs% Runs.declResume)
  (assignPrelude : runs% Runs.assignPrelude) (assignResume : runs% Runs.assignResume)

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
  | left _ _ h => exact absurd h (Stratified.irrefl _)
  | right _ h => exact h

/-- Every request of `revert e(args);` has the scope part of the statement. -/
theorem revertSite_scope {e args} (h : RevertSite C R k e args sc i sc') :
    scopePart C i sc' = scopePart C (.stmt (.revertErr e args)) sc := by
  cases h with
  | argument _ ha q =>
    clear ha
    induction q with
    | operand _ _ ih => exact ih
    | _ => rfl
  | encode _ _ reached =>
    obtain rfl := ((standard_covered (V := fun _ => True) false _ _ _ (fun _ _ => trivial)
      (fun _ _ => trivial) _ sc _ _).1 _ _ _ _ _ reached).1
    rfl
  | memory _ _ _ _ reached =>
    obtain rfl := ((bytes_shape (V := fun _ => True) trivial _ sc _ _).1 _ _ _ _ _ reached).1
    rfl

section Equivalences
variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-! ## Core and writes -/

/-- **The core inputs are the drops at `Core`**, at any potential. -/
theorem core_iff : Holds (Core C R knot) p ↔ CoreInputs C R p := by
  constructor
  · intro h
    have low {e args sc i sc' st memo} (site : RevertSite C R knot e args sc i sc') :
        Under C p (.revertErr e args) sc ⟨i, sc', st, memo⟩ :=
      (under_iff (revertSite_scope site)).mpr (h _ _ _ _ (.revertErr site))
    exact {
      branch := branch_iff.mpr fun _ _ _ _ _ q => h _ _ _ _ (.branch q)
      hoist := hoist_iff.mpr fun _ _ _ _ _ q => h _ _ _ _ (.hoist q)
      nested := nested_iff.mpr fun _ _ _ _ _ q => h _ _ _ _ (.nested q)
      own := fun _ core _ _ _ _ q => h _ _ _ _ (.own core q)
      encode := fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ st memo reached =>
        low (st := st) (memo := memo) (.encode run ready reached)
      memory := fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached =>
        low (.memory run ready encoded shape reached) }
  · intro h i sc' s sc q
    cases q with
    | branch q => exact branch_iff.mp h.branch _ _ _ _ _ q
    | hoist q => exact hoist_iff.mp h.hoist _ _ _ _ _ q
    | nested q => exact nested_iff.mp h.nested _ _ _ _ _ q
    | own core q => exact h.own _ core _ _ _ _ q
    | revertErr q =>
      have same := revertSite_scope q
      cases q with
      | argument run ha q => exact h.own .revertErrArgument rfl _ _ _ _ (.revertErrArgument run ha q)
      | @encode _ _ _ _ _ st memo _ _ _ _ _ run ready reached =>
        exact (under_iff (st := st) (memo := memo) same).mp
          (h.encode _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ _ reached)
      | memory run ready encoded shape reached =>
        exact (under_iff same).mp
          (h.memory _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached)

/-- **The write inputs are the drops at `Writes`**, at any potential. -/
theorem writes_iff : Holds (Writes C R knot) p ↔ WriteInputs C R p := by
  constructor
  · exact fun h => ⟨fun _ writes _ _ _ _ q => h _ _ _ _ (.own writes q),
      fun _ _ plain _ _ _ _ _ _ _ prep got _ _ _ _ _ run array _ q =>
        h _ _ _ _ (.pushed plain prep got run array q)⟩
  · intro h i sc' s sc q
    cases q with
    | own writes q => exact h.own _ writes _ _ _ _ q
    | pushed plain prep got run array q =>
      exact h.pushed _ _ plain _ _ _ _ _ _ _ prep got _ _ _ _ _ run array _ q

/-! ## Calls -/

/-- The comparisons of a computed call are the drops at `ComputedSite`. -/
theorem computed_iff : (∀ i sc' sc, ComputedSite C R knot i sc' s sc → Lower p i sc' s sc) ↔
    ∀ sc Γ, StatementComputedCallGeneralOrder.Comparisons C R p s sc Γ := by
  constructor
  · exact fun h _ Γ => ⟨fun _ _ prep _ he _ q _ _ _ _ reached => h _ _ _ (.builtin prep he q reached),
      fun _ _ prep _ he _ q _ _ _ _ reached => h _ _ _ (.argument prep he q reached),
      fun _ _ prep _ _ _ _ _ _ _ reached => h _ _ _ (.lateCopy prep reached),
      fun _ _ prep _ _ _ _ _ _ run => h _ _ _ (.dispatch prep run)⟩
  · intro h i sc' sc q
    cases q with
    | builtin prep he q reached => exact (h _ _).builtin _ _ prep _ he _ q _ _ _ _ reached
    | argument prep he q reached => exact (h _ _).argument _ _ prep _ he _ q _ _ _ _ reached
    | lateCopy prep reached => exact (h _ _).lateCopy _ _ prep _ _ _ _ _ _ _ reached
    | dispatch prep run => exact (h _ _).dispatch _ _ prep _ _ _ _ _ _ run

/-- **The call inputs from the drops at `Calls`**, at any potential, given `ResumeScoped`. -/
theorem calls_inputs (kept : ResumeScoped C knot) (h : Holds (Calls C R knot) p) :
    CallInputs C R p := by
  have first {s tuple view rest} (form : SliceTuple s tuple view rest) (sc st memo) :
      PreludeDecrease C p s view sc st memo :=
    fun _ _ _ opening _ _ _ reached => .right _ (h _ _ _ _ (.opened form opening reached))
  have resume {s tuple view rest sc st memo opened mid mm P next nm} (form : SliceTuple s tuple view rest)
      (opening : sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm))
      (run : (callBodyRec C knot).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm)) :
      Below C knot (Under C p s sc) (fun K => knotF C K (.stmt (resumed tuple rest opened.1))) sc next nm := by
    obtain ⟨sites, trace⟩ := knotF_stmt_trace_exists_v2 C knot (resumed tuple rest opened.1) sc next nm
    refine ⟨sites, trace, fun ⟨i, sc', st', memo'⟩ mem => ?_⟩
    by_cases lower : WellFoundedRelation.rel (scopePart C i sc') (scopePart C (.stmt s) sc)
    · exact .left _ _ lower
    · have site : Resumed C knot i sc' s sc :=
        ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, form, opening, run, sites, trace, mem⟩, lower⟩
      exact (under_iff (kept _ _ _ _ site)).mpr (h _ _ _ _ (.resume site))
  exact {
    own := fun _ calls _ _ _ _ q => h _ _ _ _ (.own calls q)
    callMember := fun _ _ _ push pop transfer =>
      computed_iff.mp fun _ _ _ q => h _ _ _ _ (.callMember push pop transfer q)
    callValue := fun _ _ name member => computed_iff.mp fun _ _ _ q => h _ _ _ _ (.callValue name member q)
    declPrelude := fun vs view rest => first (.decl vs view rest)
    declResume := fun vs view rest _ _ _ _ _ _ opening _ _ _ => resume (.decl vs view rest) opening
    assignPrelude := fun ls view rest => first (.assign ls view rest)
    assignResume := fun ls view rest _ _ _ _ _ _ opening _ _ _ => resume (.assign ls view rest) opening }

/-- **`Calls` asks for no more than the call inputs give**, but at the sites of a resumed tuple: these
belong to `declResume` and `assignResume`, whose converse is not proved. -/
theorem calls_drop (h : CallInputs C R p) (q : Calls C R knot i sc' s sc) :
    Lower p i sc' s sc ∨ Resumed C knot i sc' s sc := by
  cases q with
  | own calls q => exact .inl (h.own _ calls _ _ _ _ q)
  | callMember push pop transfer q =>
    exact .inl (computed_iff.mpr (h.callMember _ _ _ push pop transfer) _ _ _ q)
  | callValue name member q => exact .inl (computed_iff.mpr (h.callValue _ _ name member) _ _ _ q)
  | @opened _ _ _ _ _ _ _ _ _ _ t st' memo' form opening reached =>
    have same : scopePart C (.stmt t) sc = scopePart C (.stmt s) sc := rfl
    refine .inl ((under_iff (st := st') (memo := memo') same).mp ?_)
    cases form with
    | decl vs => exact h.declPrelude vs _ _ _ _ _ _ _ _ opening _ _ _ reached
    | assign ls => exact h.assignPrelude ls _ _ _ _ _ _ _ _ opening _ _ _ reached
  | resume q => exact .inr q

/-! ## The assembly -/

/-- `StatementClosed.Own` from the inputs of the three relations. -/
theorem own_of_inputs (core : CoreInputs C R p) (writes : WriteInputs C R p) (calls : CallInputs C R p) :
    Own C R p :=
  own_iff.mpr ⟨fun f => match e : part f with
    | .core => core.own f e
    | .writes => writes.own f e
    | .calls => calls.own f e, { core, writes, calls with }⟩

/-- **The Stmt arm's assumption** from the drops at the three relations, for a potential in any type
with a decidable well-founded relation. The drops, `WithinV2`, `Open` and `ResumeScoped` are hypotheses. -/
theorem selected_of_drops (out : WithinV2 C R p) (kept : ResumeScoped C knot)
    (core : Holds (Core C R knot) p) (writes : Holds (Writes C R knot) p)
    (calls : Holds (Calls C R knot) p) (rest : Open C p) : StmtSelectedDecreases C p :=
  have core := core_iff.mp core
  StatementClosed.selected out core.branch core.hoist core.nested
    (own_of_inputs core (writes_iff.mp writes) (calls_inputs kept calls)) rest

end Equivalences

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.core_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms core_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.writes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writes_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.computed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.calls_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_drop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequestSites.selected_of_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected_of_drops

end Solidity.ElabKnotLaws.RankClosed.StatementRequestSites
