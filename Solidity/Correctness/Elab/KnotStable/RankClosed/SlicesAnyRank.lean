import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySlices
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryClosed

/-!
# The slices field at any rank with the count of opened slices

The field `RankCompose.OpenRoutes.slices` for a rank that contains the component `EntryRawPrelude.depth d h`,
without a guard on the raw view. `bounds_iff` splits what the slice route takes into the opening preludes
(`EntrySlices.OpensRaw`, the local statements among them) and the other edges (`Edge`: the slice requests, the
held index, the copy loop). `Counts R d h D` is what is asked of the count `D`: charges `d` that meet
`EntryRawPrelude.Opens` and `SliceCodings.Charges`, outputs in `R` that do not raise it, and `D` read as `depth d h`
(`Reads`). `RawOpenAgrees`, the agreement of the two openers, is a hypothesis throughout and not proved.

* **The count first.** It drops at every opening prelude (`Counts.opening`) and rises at no other edge
  (`Counts.edge`), so there is no request to exempt. `ahead_bounds_iff`: what a rank `p` behind it owes is
  exactly a drop at each other edge where the count ties. `slices` is the field, for `p` in any transitive
  well-founded order, from `Below R p` (the comparisons of `p` at the constructors of `Edge`), `Counts`,
  `RawOpenAgrees`, `ScopedEntryRoute.MemberScoped` at the whole rank and `OutputsWithin R` at the knot.
* **The count behind components `a`.** `behind_bounds_iff`: the exact condition on `a` at an opening prelude is
  that it drops or is equal; for two components in `Nat`, that the first drops or neither rises (example).
  `slices_behind` is the field, from this condition, a transitive well-founded order for `a` as well as `p`,
  `Below R (TailLexLift.pair a p)` (at each other edge `a` drops, or is equal and `p` drops; a drop of `p` alone
  does not do), `Counts`, `RawOpenAgrees`, `MemberScoped` at the whole rank with `a`, and `OutputsWithin R`.
  `front_of_nodes`: a count at charges that meet the conditions of the opener meets the condition at the
  preludes, such as the leading count with a reserve at `#callValue` only.
* **The raised leading count does not.** `leading_rises`: `EntryRank.leading` rises at a prelude of a view with
  three nested reads, in each scope that declares neither `#sliceAt` nor `#sliceRaw`. So the slice bounds
  fail for every rank whose drops do not let it rise (`leading_front_fails`), such as `EntryRank.rank q`: a component
  that drops there, as the count does, has to come before it. That the field itself fails at such a rank, or that
  a checked source opens such a view, is not shown.
* **The statement value.** No statement of the route is or holds an error statement (`route_errorless`), nor a call,
  `try` or send (`route_quiet`). So `EntryStatementValue.entryValue` reads the same there (`Reads.of_entry`), and
  each component may be either value.
* **The entry schemes behind the count.** `entry_bounds_iff`: for outputs `R` that keep the two entry charges
  (`EntrySlices.Keeps`) and lie in `Within C`, all that is left is a drop of the last component `q` at each other
  edge where the three components before it tie. `last_of_transfers` gives that from `SliceCodings.Transfers`, again
  for `R` in `Within C`, so for `refined C`. `entry_slices` is the field at every measured knot for the count
  `nesting` and the landed output relation `Calm C`, from `MemberScoped` at the whole rank, `RawOpenAgrees` and
  these drops of `q`.

**Open**: `RawOpenAgrees`, `MemberScoped` at the rank, and the drops of a last component other than one with
`Transfers`. No final rank is defined, and `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional RankCompose SliceOpenDepth
open DispatchReserve (Scheme roots scheme value)
open EntryRawPrelude (Opens ahead depth depth_hoist nesting nesting_opens nesting_routes)
open EntrySlices (Keeps OpensRaw)
open EntryStatementValue (Base Quiet entryValue errorRoots)
open FreshCallValue (refined)
open OutputCodings (Silent callWeights count)
open RankPotential (Within)
open RankPotential.LexLift (lex_trans)
open ScopedEntryClosed (Calm)
open ScopedEntryRoute (MemberScoped)
open SliceRawOpenTransfer (RawOpenAgrees)
open StatementLexLift (Falls Stays rel_iff stays_nat_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {d h : ElabScope → String → Nat}
  {D : Call → ElabScope → Nat} {sc : ElabScope} {e : RawExpr} {s : RawStmt} {i : Call}
  {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
  {p : Call → ElabScope → α} {a : Call → ElabScope → β}

/-! ## The edges -/

/-- **The edges of the slice route other than an opening prelude**: the slice requests, the held index
and the copy loop. -/
inductive Edge (R : RawExpr → RawExpr → Prop) : RawExpr → Call → Prop
  | request {e a : RawExpr} (h : SliceRequest R e a) : Edge R e (.hoist a)
  | held {ix ix' : RawExpr} (off len past : RawExpr) (x : String) (h : R ix ix') :
      Edge R (.call "#sliceIndex" [off, len, ix, past]) (.stmt (.decl (.named "uint") x (some ix')))
  | copy {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt} {s : RawStmt}
      (T : RawTy) (L j r : String) (h : inlineSliceOpen t view = .ok (v, pre))
      (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
        (.index (.name r) (.name j)) copy)
      (hs : s ∈ sliceCopyBody v T L j r copy) : Edge R (.call "#sliceCopy" [view]) (.stmt s)

/-- **The comparisons of `p` at these edges**, in every scope. -/
def Below (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) : Prop :=
  ∀ sc e i, Edge R e i → WellFoundedRelation.rel (p i sc) (p (.hoist e) sc)

/-- **All that the slice route takes**: the comparisons at the edges and at the opening preludes. -/
theorem bounds_iff : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p ↔ Below R p ∧
    ∀ sc e s, OpensRaw e s → WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc) := by
  refine ⟨fun B => ⟨fun sc e i edge => ?_, ?_⟩, fun ⟨low, opened⟩ => ⟨fun sc e a h =>
    low sc e _ (.request h), fun sc e s gen => ?_⟩⟩
  · cases edge with
    | request h => exact B.request _ _ _ h
    | held off len past x h => exact B.statement _ _ _ (.held off len past x h)
    | copy T L j r h hc hs => exact B.statement _ _ _ (.copy T L j r h hc hs)
  · rintro sc _ s ⟨f, t, b, i, j, v, pre, rest, rfl, hf, run, hs⟩
    exact B.statement _ _ _ (.prelude rest hf run hs)
  · cases gen with
    | held off len past x h => exact low _ _ _ (.held off len past x h)
    | copy T L j r h hc hs => exact low _ _ _ (.copy T L j r h hc hs)
    | prelude rest hf run hs =>
      rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
      · cases hs
      · exact opened _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, hf, run, hs⟩

/-! ## The statements of the route -/

/-- **No statement at these edges is a call, a `try`, a send or an error statement**, nor holds one. -/
theorem Edge.quiet (edge : Edge R e (.stmt s)) : Quiet s := by
  intro q none
  cases edge with
  | held => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]
  | copy T L j r _ hc hs =>
    revert s
    cases hc <;>
      simp only [sliceCopyBody, List.cons_append, List.nil_append, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true] <;>
      simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]

/-- **Nor is one that the slice route writes**, the opening prelude included. -/
theorem route_quiet (agrees : RawOpenAgrees) (gen : SliceGenerated R e s) : Quiet s := by
  cases gen with
  | held off len past x h => exact (Edge.held off len past x h).quiet
  | copy T L j r h hc hs => exact (Edge.copy (R := R) T L j r h hc hs).quiet
  | prelude rest hf run hs =>
    intro q none
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases hs
    · cases EntryRawPrelude.parts_writes (SliceOpenBoundsV2.flat_count _) nesting_opens.nodes
        nesting_opens.plain (agrees _ _ _ _ _ _ run) s hs <;>
        simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]

/-- **So the route writes no error statement**, and `paid_of_none` and `entryValue_eq` apply. -/
theorem route_errorless (agrees : RawOpenAgrees) (gen : SliceGenerated R e s) :
    s.flatMapDeep errorRoots = [] :=
  route_quiet agrees gen _ fun t ht => by cases t <;> first | rfl | cases ht

/-- `D` is `DispatchReserve.value S` on hoists and on quiet statements. -/
structure Reads (D : Call → ElabScope → Nat) (S : ElabScope → Scheme) : Prop where
  hoist : ∀ e sc, D (.hoist e) sc = value S (.hoist e) sc
  stmt : ∀ s sc, Quiet s → D (.stmt s) sc = value S (.stmt s) sc

theorem Reads.of_value (S : ElabScope → Scheme) : Reads (value S) S := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The statement value of the common rank reads the same**, over any base calls. -/
theorem Reads.of_entry {r : RawStmt → List RawExpr} (base : Base r) (S : ElabScope → Scheme) :
    Reads (entryValue r S) S := by
  refine ⟨fun _ _ => rfl, fun s sc quiet => ?_⟩
  have own (r' : RawStmt → List RawExpr) (base : Base r') : s.flatMapDeep r' = [] :=
    quiet _ fun t ht => base t (by cases t <;> first | rfl | cases ht)
  rw [EntryStatementValue.entryValue_eq fun t eq => by
    cases eq; exact quiet _ fun t ht => by cases t <;> first | rfl | cases ht]
  simp only [EntryStatementValue.valueAt, value, Scheme.weight, own r base,
    own roots EntryStatementValue.base_roots.2.1]

theorem Reads.edge {S : ElabScope → Scheme} (r : Reads D S) (edge : Edge R e i) :
    D i sc = value S i sc := by
  cases i with
  | hoist => exact r.hoist _ _
  | stmt => exact r.stmt _ _ edge.quiet
  | callRet => cases edge

/-! ## The count -/

/-- **What is asked of the count `D`**, at charges `d` and heads `h`. -/
structure Counts (R : RawExpr → RawExpr → Prop) (d h : ElabScope → String → Nat)
    (D : Call → ElabScope → Nat) : Prop where
  opens : ∀ sc, Opens (d sc)
  charges : ∀ sc, SliceCodings.Charges (d sc)
  output : ∀ sc e a, R e a → count (d sc) a ≤ count (d sc) e
  reads : Reads D fun sc => scheme (d sc) (h sc) .leading

/-- **It drops at every opening prelude.** -/
theorem Counts.opening (c : Counts R d h D) (agrees : RawOpenAgrees) (o : OpensRaw e s) :
    D (.stmt s) sc < D (.hoist e) sc := by
  obtain ⟨f, t, b, i, j, v, pre, rest, rfl, hf, run, hs⟩ := o
  rw [c.reads.hoist, c.reads.stmt _ _ (route_quiet (R := R) agrees (.prelude rest hf run hs))]
  exact depth_hoist (c.opens sc) agrees run hs

/-- **It rises at no other edge**, for any heads and without the agreement of the openers. -/
theorem Counts.edge (c : Counts R d h D) (edge : Edge R e i) : D i sc ≤ D (.hoist e) sc := by
  rw [c.reads.edge edge, c.reads.hoist]
  cases edge with
  | request h => exact SliceCodings.request_count (c.charges sc) (c.output sc) h
  | @held ix ix' off len past x out =>
    rw [SliceGeneratedReserve.leading_eq (SliceGeneratedReserve.held_roots ..)]
    simp only [LoopCodings.peak, RawStmt.exprs, Option.toList, LoopCodings.most, Nat.max_zero]
    exact Nat.le_trans (c.output sc _ _ out) (Nat.le_trans
      (argument_le (callWeights (d sc)) (args := [off, len, ix, past]) (by simp)) (Nat.le_add_left _ _))
  | copy T L j r run hc hs =>
    exact (SliceGeneratedReserve.copy_le (u := fun _ _ => 2) (k := h) (Nat.le_refl _) run T L j r
      hc hs).1

/-! ## The count first -/

/-- **What `p` owes behind the count**: a drop at each edge other than an opening prelude, where the count
ties. -/
theorem ahead_bounds_iff (c : Counts R d h D) (agrees : RawOpenAgrees) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (ahead D p) ↔ ∀ sc e i, Edge R e i →
      D i sc = D (.hoist e) sc → WellFoundedRelation.rel (p i sc) (p (.hoist e) sc) := by
  refine bounds_iff.trans ⟨fun B sc e i edge tie => ?_, fun low => ⟨fun sc e i edge => ?_,
    fun sc e s o => .left _ _ (c.opening agrees o)⟩⟩
  · exact ((Prod.lex_def.mp (B.1 sc e i edge)).resolve_left (Nat.not_lt.mpr (Nat.le_of_eq tie.symm))).2
  · exact Prod.lex_def.mpr ((Nat.lt_or_eq_of_le (c.edge edge)).imp_right fun tie =>
      ⟨tie, low sc e i edge tie⟩)

/-- The field `RankCompose.OpenRoutes.slices` at the rank `p`, in any order (`SliceCodings.SlicesBelow` is the case
of two components in `Nat`). -/
abbrev Field [FreshNames] (C : Contract) (p : Call → ElabScope → α) (k : DecodeKnot C) : Prop :=
  ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
    SliceEntryBelow (weightedRank C p) (weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo

/-- It is the field, word for word. -/
example [FreshNames] {k : DecodeKnot C} (routes : OpenRoutes C p k) (slices : Field C p k) :
    OpenRoutes C p k := { routes with slices }

/-- **The field with the count before any rank `p`**, from the comparisons of `p` at the other edges. -/
theorem slices [FreshNames] {k : DecodeKnot C} (trans : Transitive α)
    (members : MemberScoped C R (ahead D p)) (out : OutputsWithin R k) (c : Counts R d h D)
    (agrees : RawOpenAgrees) (low : Below R p) : Field C (ahead D p) k :=
  ScopedEntryRoute.sliceEntry_below (lex_trans Nat.lt_trans trans) members
    ((ahead_bounds_iff c agrees).mpr fun sc e i edge _ => low sc e i edge) out

/-- The rank `ahead (depth d h) p` of `EntryRawPrelude` itself. -/
example [FreshNames] {k : DecodeKnot C} (trans : Transitive α)
    (members : MemberScoped C R (ahead (depth d h) p)) (out : OutputsWithin R k)
    (opens : ∀ sc, Opens (d sc)) (charges : ∀ sc, SliceCodings.Charges (d sc))
    (output : ∀ sc e a, R e a → count (d sc) a ≤ count (d sc) e) (agrees : RawOpenAgrees)
    (low : Below R p) : Field C (ahead (depth d h) p) k :=
  slices trans members out ⟨opens, charges, output, .of_value _⟩ agrees low

/-! ## The count behind other components -/

/-- **The exact condition on the components `a` before the count**: at every opening prelude `a` drops or
is equal. The second part is what `a` and `p` owe at the other edges. -/
theorem behind_bounds_iff (c : Counts R d h D) (agrees : RawOpenAgrees) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (TailLexLift.pair a (ahead D p)) ↔
      (∀ sc e s, OpensRaw e s → Stays a (.stmt s) sc (a (.hoist e) sc)) ∧
      ∀ sc e i, Edge R e i → WellFoundedRelation.rel (a i sc) (a (.hoist e) sc) ∨
        a i sc = a (.hoist e) sc ∧ (D i sc = D (.hoist e) sc →
          WellFoundedRelation.rel (p i sc) (p (.hoist e) sc)) := by
  refine bounds_iff.trans ⟨fun B => ⟨fun sc e s o => ?_, fun sc e i edge => ?_⟩, fun ⟨front, low⟩ =>
    ⟨fun sc e i edge => ?_, fun sc e s o => ?_⟩⟩
  · exact (Prod.lex_def.mp (B.2 sc e s o)).imp_right (·.1)
  · refine (Prod.lex_def.mp (B.1 sc e i edge)).imp_right fun ⟨same, h⟩ => ⟨same, fun tie => ?_⟩
    exact ((Prod.lex_def.mp h).resolve_left (Nat.not_lt.mpr (Nat.le_of_eq tie.symm))).2
  · exact Prod.lex_def.mpr ((low sc e i edge).imp_right fun ⟨same, h⟩ => ⟨same, Prod.lex_def.mpr
      ((Nat.lt_or_eq_of_le (c.edge edge)).imp_right fun tie => ⟨tie, h tie⟩)⟩)
  · exact Prod.lex_def.mpr ((front sc e s o).imp_right (⟨·, .left _ _ (c.opening agrees o)⟩))

/-- **The field with components `a` before the count**, which drop or are equal at every opening prelude, from
the comparisons of the pair of `a` and `p`, not of `p` alone, at the other edges. -/
theorem slices_behind [FreshNames] {k : DecodeKnot C} (first : Transitive β) (trans : Transitive α)
    (members : MemberScoped C R (TailLexLift.pair a (ahead D p))) (out : OutputsWithin R k)
    (c : Counts R d h D) (agrees : RawOpenAgrees)
    (front : ∀ sc e s, OpensRaw e s → Stays a (.stmt s) sc (a (.hoist e) sc))
    (low : Below R (TailLexLift.pair a p)) : Field C (TailLexLift.pair a (ahead D p)) k :=
  ScopedEntryRoute.sliceEntry_below (lex_trans first (lex_trans Nat.lt_trans trans)) members
    ((behind_bounds_iff c agrees).mpr ⟨front, fun sc e i edge =>
      (Prod.lex_def.mp (low sc e i edge)).imp_right fun ⟨same, h⟩ => ⟨same, fun _ => h⟩⟩) out

/-- For two components in `Nat` the condition is that the first drops, or that neither rises. -/
example {a b : Call → ElabScope → Nat} : Stays (StatementLexLift.pair a b) (.stmt s) sc
      (StatementLexLift.pair a b (.hoist e) sc) ↔ a (.stmt s) sc < a (.hoist e) sc ∨
        a (.stmt s) sc ≤ a (.hoist e) sc ∧ b (.stmt s) sc ≤ b (.hoist e) sc :=
  NestedOrdinaryOutside.stays_pair_iff

/-- **A component whose charges meet the conditions of the opener meets it**, for any heads. -/
theorem front_of_nodes {c k : ElabScope → String → Nat} {part : DispatchReserve.Part}
    (nodes : SliceOpenBoundsV2.NodeCharges (c sc) ∧ SliceOpenBoundsV2.Plain (c sc))
    (agrees : RawOpenAgrees) (o : OpensRaw e s) : let a := value fun sc => scheme (c sc) (k sc) part
    Stays a (.stmt s) sc (a (.hoist e) sc) := by
  obtain ⟨f, t, b, i, j, v, pre, rest, rfl, -, run, hs⟩ := o
  exact stays_nat_iff.mpr (Nat.le_trans (Nat.le_add_right _ _)
    (SliceRawBoundsReserved.earlier (agrees _ _ _ _ _ _ run) hs rfl nodes.1 (.inl nodes.2)))

/-- For instance the leading count with a reserve at `#callValue` only. -/
example (agrees : RawOpenAgrees) (o : OpensRaw e s) : Stays (value DecodeDeclaredSlice.leadingV2)
    (.stmt s) sc (value DecodeDeclaredSlice.leadingV2 (.hoist e) sc) :=
  front_of_nodes (EntryRawPrelude.leadV2_nodes sc (by decide)) agrees o

/-- A view whose start reads through a slice of `b` three times, one inside the other. -/
private def nested : RawExpr :=
  let z : RawExpr := .call "#slice" [.name "b", .num 0, .num 0]
  SlicePayment.startAt (.index z (.index z (.index z (.num 0))))

/-- **The leading count of the entry rank does not meet it**: it rises at an opening prelude, in every
scope that declares neither `#sliceAt` nor `#sliceRaw`. -/
theorem leading_rises (agrees : RawOpenAgrees) (at_ : RaisedEntry.Undeclared sc "#sliceAt")
    (view : RaisedEntry.Undeclared sc "#sliceRaw") : ∃ e s, OpensRaw e s ∧
      value EntryRank.leading (.hoist e) sc < value EntryRank.leading (.stmt s) sc := by
  let r : RawExpr := .call "#sliceRaw" [.name "b", .num 0, .num 0]
  let s : RawStmt := .decl (.named "uint") "#slice$t$view$s" (some
    (.call "#sliceAt" [r, .call "#sliceAt" [r, .call "#sliceAt" [r, .num 0]]]))
  obtain ⟨v, pre, total, hs⟩ : ∃ v pre, inlineSliceOpenV2 "t" nested = .ok (v, pre) ∧ s ∈ pre :=
    ⟨_, _, rfl, .head _⟩
  obtain ⟨⟨v', pre'⟩, run⟩ : ∃ out, inlineSliceOpen "t" nested = .ok out := ⟨_, rfl⟩
  cases total.symm.trans (agrees _ _ _ _ _ _ run)
  refine ⟨.call "#sliceLength" [nested], s, ⟨_, _, _, _, _, _, _, [], rfl, rfl, run, hs⟩, ?_⟩
  have low f := (EntryRank.bounded sc f).1
  have one {f} (free : RaisedEntry.Undeclared sc f) (h : ¬ TryPushCodings.Written f ∧ f ≠ sliceViewName) :=
    (EntryRank.raised_reserve (.inr ⟨⟨f, .head _, free⟩, h⟩)).1
  have charged := one at_ ⟨RaisedEntry.unwritten rfl (by decide), by decide⟩
  have charged' := one view ⟨RaisedEntry.unwritten rfl (by decide), by decide⟩
  have := low "#sliceLength"; have := low "#sliceDesc"; have := low "#sliceEnd"; have := low "#slice"
  rw [(SliceRawBoundsReserved.value_prelude total hs).2]
  simp only [s, r, value, nested, SlicePayment.startAt, LoopCodings.peak, LoopCodings.most,
    RawStmt.exprs, Option.toList, exprPotential, exprPotentials, charged, charged',
    (EntryRank.light sc).1.atom]
  have unary : (EntryRank.leading sc).w.unary = 0 := rfl
  omega

/-- **So no rank whose drops do not let that count rise has the slice bounds.** -/
theorem leading_front_fails (agrees : RawOpenAgrees) (front : ∀ i j sc,
      WellFoundedRelation.rel (p i sc) (p j sc) → value EntryRank.leading i sc ≤ value EntryRank.leading j sc) :
    ¬ BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p := fun B => by
  obtain ⟨e, s, o, rise⟩ := leading_rises (sc := { funs := [] }) agrees rfl rfl
  exact Nat.not_le.mpr rise (front _ _ _ ((bounds_iff.mp B).2 _ e s o))

/-- That count before any rank, one with the count of opened slices included, and the entry rank without it. -/
example (agrees : RawOpenAgrees) {q : Call → ElabScope → Nat} :
    ¬ BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (TailLexLift.pair (value EntryRank.leading) p) ∧
      ¬ BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (EntryRank.rank q) :=
  ⟨leading_front_fails agrees fun _ _ _ low =>
      (Prod.lex_def.mp low).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1,
    leading_front_fails agrees fun _ _ _ low =>
      (NestedOrdinaryOutside.stays_pair_iff.mp (rel_iff.mp low).stays).elim Nat.le_of_lt (·.1)⟩

/-! ## The entry schemes behind the count -/

/-- **The entry rank behind the count**, with the two components `l` and `m` and a last one `q`.
`EntryRank.frontRank D q` is the case of `DispatchReserve.value`. -/
abbrev entryRank (D l m q : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (StatementLexLift.pair D l) m) q

section Entry
variable {l m q : Call → ElabScope → Nat}

example : entryRank D (value EntryRank.leading) (value RaisedEntry.payment) q = EntryRank.frontRank D q := rfl

/-- **The comparisons of the first two entry components**, those of `EntrySlices` at `refined C`: the
leading count drops, or neither rises. -/
theorem entry_low (first : Reads l EntryRank.leading) (second : Reads m RaisedEntry.payment)
    (keep : Keeps (EntrySlices.lead RaisedEntry.Raised) (EntrySlices.paid RaisedEntry.Raised) R)
    (within : ∀ e a, R e a → Within C e a) (edge : Edge R e i) :
    l i sc < l (.hoist e) sc ∨ l i sc ≤ l (.hoist e) sc ∧ m i sc ≤ m (.hoist e) sc := by
  have tr := EntrySlices.transfers_of_refined (C := C) (R := R) fun _ _ _ low => low
  have low : WellFoundedRelation.rel (EntrySlices.entryRank C i sc)
      (EntrySlices.entryRank C (.hoist e) sc) := by
    cases edge with
    | request h => exact (EntrySlices.entry_bounds keep within).1 _ _ _ h
    | held off len past x out => exact EntrySlices.held keep within tr off len past x out
    | copy T L j r run hc hs =>
      exact EntrySlices.copy
        (Nat.le_trans (show 2 ≤ SlicePayment.sliced LoopPayment.hoistWeights.call "#sliceCopy" by decide)
          (DispatchReserve.charge_le _ "#sliceCopy").1) tr T run hc hs
  rw [first.edge edge, first.hoist, second.edge edge, second.hoist]
  exact NestedOrdinaryOutside.stays_pair_iff.mp (rel_iff.mp low).stays

/-- **All that is left at the entry schemes**: the last component drops at each edge other than an opening
prelude, where the count and both entry components tie. The outputs keep the entry charges and lie in `Within C`. -/
theorem entry_bounds_iff (c : Counts R d h D) (agrees : RawOpenAgrees)
    (first : Reads l EntryRank.leading) (second : Reads m RaisedEntry.payment)
    (keep : Keeps (EntrySlices.lead RaisedEntry.Raised) (EntrySlices.paid RaisedEntry.Raised) R)
    (within : ∀ e a, R e a → Within C e a) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (entryRank D l m q) ↔
      ∀ sc e i, Edge R e i → D i sc = D (.hoist e) sc → l i sc = l (.hoist e) sc →
        m i sc = m (.hoist e) sc → q i sc < q (.hoist e) sc := by
  have order (i e sc) : WellFoundedRelation.rel (entryRank D l m q i sc) (entryRank D l m q (.hoist e) sc) ↔
      D i sc < D (.hoist e) sc ∨ D i sc = D (.hoist e) sc ∧ (l i sc < l (.hoist e) sc ∨
        l i sc = l (.hoist e) sc ∧ (m i sc < m (.hoist e) sc ∨
          m i sc = m (.hoist e) sc ∧ q i sc < q (.hoist e) sc)) := by
    have nat (a b : Nat) : WellFoundedRelation.rel a b ↔ a < b := .rfl
    simp only [rel_iff, Falls, Prod.mk.injEq, nat]
    omega
  refine bounds_iff.trans ⟨fun B sc e i edge => ?_, fun low => ⟨fun sc e i edge => ?_, fun sc e s o =>
    (order ..).mpr (.inl (c.opening agrees o))⟩⟩
  · have := (order ..).mp (B.1 sc e i edge); omega
  · have := low sc e i edge; have := c.edge (sc := sc) edge
    have := entry_low (sc := sc) first second keep within edge
    exact (order ..).mpr (by omega)

/-- **What a last component owes, from its transfers**, for outputs in `Within C`; `refined C` has them. -/
theorem last_of_transfers (within : ∀ e a, R e a → Within C e a) (tr : SliceCodings.Transfers C R q)
    (edge : Edge R e i) : q i sc < q (.hoist e) sc := by
  cases edge with
  | request h => exact tr.request _ _ _ h (SliceCodings.request_strict within h)
  | held off len past x out =>
    exact tr.statement _ _ _ (.held off len past x out)
      (SliceDecodeCosts.sliceIndex_held x (within _ _ out))
  | copy T L j r run hc hs => exact EntrySlices.copy_last tr T run hc hs

/-- **Every measured knot keeps the entry charges**, by the landed relation `Calm C`. -/
theorem calm_keeps (C : Contract) :
    ScopedEntryClosed.Keeps C (EntrySlices.lead RaisedEntry.Raised) (EntrySlices.paid RaisedEntry.Raised)
      (Calm C) := by
  have loud sc f (silent : Silent f) := (EntrySlices.raised_reserves sc).2 f silent
  refine Calm.keeps ⟨fun sc f silent => (if_neg (loud sc f silent)).trans (Nat.le_zero.mp <|
      Nat.le_trans (DispatchReserve.charge_le _ f).1
        (Nat.le_of_eq (DecodeDeclaredSlice.reservedV2_silent sc f silent))),
    fun sc f silent => (if_neg (loud sc f silent)).trans ?_,
    fun _ f => Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (DispatchReserve.charge_le _ f).1⟩
  have zero := OutputsPaymentCharges.sliced_silent f silent
  exact zero.trans (Nat.le_zero.mp (zero ▸ OutputsPaymentCharges.sliced_landed f)).symm

/-- **The count meets its conditions at `Calm C`**, if its charges are free at the silent names. -/
theorem Counts.of_calm (opens : ∀ sc, Opens (d sc)) (charges : ∀ sc, SliceCodings.Charges (d sc))
    (free : ∀ sc f, Silent f → d sc f = 0) (reads : Reads D fun sc => scheme (d sc) (h sc) .leading) :
    Counts (Calm C) d h D :=
  ⟨opens, charges, fun sc _ _ calm => calm.count (free sc), reads⟩

/-- **The field at the entry schemes behind the count of nested slices**, at every measured knot. What is
left are `members`, the agreement of the openers, and the drops of `q` where the three components tie. -/
theorem entry_slices [FreshNames] {γ : Type} [WellFoundedRelation γ]
    [DecidableRel (WellFoundedRelation.rel (α := γ))] (μ : Call → ElabScope → γ)
    (count : Reads D fun sc => scheme nesting (h sc) .leading)
    (first : Reads l EntryRank.leading) (second : Reads m RaisedEntry.payment)
    (members : MemberScoped C (Calm C) (entryRank D l m q)) (agrees : RawOpenAgrees)
    (last : ∀ sc e i, Edge (Calm C) e i → D i sc = D (.hoist e) sc → l i sc = l (.hoist e) sc →
      m i sc = m (.hoist e) sc → q i sc < q (.hoist e) sc) :
    Field C (entryRank D l m q) (knotWith μ C) :=
  have c : Counts (Calm C) (fun _ => nesting) h D := .of_calm (fun _ => nesting_opens)
    (fun _ => nesting_routes.1) (fun _ => nesting_routes.2.2.1) count
  have keep := calm_keeps C
  ScopedEntryRoute.sliceEntry_below (lex_trans NestedBuiltinLift.nested_trans Nat.lt_trans) members
    ((entry_bounds_iff c agrees first second ⟨keep.count, keep.payment⟩ keep.within).mpr last)
    (ScopedEntryClosed.outputsWithin_calm μ C)

/-- With the statement value `entryValue` in all three components, and `refined C` last. -/
example [FreshNames] {r : RawStmt → List RawExpr} (base : Base r) (agrees : RawOpenAgrees) :
    let ρ := entryRank (entryValue r fun _ => scheme nesting nesting .leading)
      (entryValue r EntryRank.leading) (entryValue r RaisedEntry.payment) (refined C)
    MemberScoped C (Calm C) ρ → Field C ρ (knotWith (weightedRank C ρ) C) := fun members =>
  entry_slices _ (h := fun _ => nesting) (.of_entry base _) (.of_entry base _) (.of_entry base _) members
    agrees fun _ _ _ edge _ _ _ => last_of_transfers (calm_keeps C).within
      (EntrySlices.transfers_of_refined fun _ _ _ low => low) edge

end Entry

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.bounds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.route_quiet' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.route_errorless' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_errorless
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.Reads.of_entry' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reads.of_entry
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.Counts.opening' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Counts.opening
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.Counts.edge' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Counts.edge
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.ahead_bounds_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ahead_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.slices' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.behind_bounds_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms behind_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.slices_behind' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices_behind
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.front_of_nodes' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_of_nodes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.leading_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.leading_front_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_front_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.entry_bounds_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.last_of_transfers' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_of_transfers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.calm_keeps' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calm_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank.entry_slices' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_slices

end Solidity.ElabKnotLaws.RankClosed.SlicesAnyRank
