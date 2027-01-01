import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinTailClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTail
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryClosed

/-!
# The comparisons of the call tail and of the scoped entry, carried from one rank to another

`p` and `p'` are ranks in any two well-founded orders. An `Edge` relates a request to the expression whose
hoist makes it. `Drops E p` says that `p` drops at each edge of `E`, and `Transfer E p p'` that `p'` drops
at each edge of `E` at which `p` does. So `Drops E p` and `Transfer E p p'` give `Drops E p'`
(`Drops.carry`).

**The call tail.** `TailEdge C R Y` has the requests of `TailLexLift.TailRequest` with `Placed` arguments
that are in the set `Y`; with every request, `Drops` is `AlignedTailBounds` (`drops_tail_iff`).

* `aligned_carry` gives `AlignedTailBounds C R p'` from the bounds at `p` and the transfer. `aligned_split`
  asks both only outside a set `X`, and asks for the drop of `p'` directly at the requests in `X`.
* `tailRoute_carry` and `tailRoute_split` give `TailRoute C p'` at the measured knot of `p'`. They take
  `OutputsWithin R` **at that knot**; nothing here carries it from the knot of `p`. For the relation
  `ScopedEntryClosed.Calm C`, `tailRoute_calm` needs no such hypothesis.
* `comparisons_drop`: `BuiltinTailClosed.TailComparisons` gives the bounds outside any `X` at its rank.
* `entry_outside`: at `EntryTail.rank A B q`, for schemes that satisfy `EntryTail.Meets` and a `q` with the
  bounds of the call tail, the bounds hold outside `EntryTail.OpenTree`, without `EntryTail.OpenDispatch`.
  The request of `EntryTail.dispatchTree_fails`, by which `EntryTail.not_aligned` refutes the full bounds
  for some contract, is in that set. So `entry_split` asks `p'` for it directly.

**The scoped entry.** `MemberRequestEdge`, `MemberStatementEdge`, `EarlyRequestEdge` and `EarlyStatementEdge`
are the edges of the four comparisons of `ScopedEntryClosed`; the relation of a statement edge meets
`Keeps C u v`. `memberRequests_carry`, `memberStatements_carry`, `earlyRequests_carry` and
`earlyStatements_carry` carry them, each by the transfer at its own edges. `memberScoped_carry` and
`earlyScoped_carry` give `MemberScoped` and `EarlyScoped` at `p'` for every relation that meets
`Keeps C u v`, such as `Outputs C u v` and, under `OutputCharges u v`, `Calm C`. There is no set of
exceptions here: the four comparisons are asked at `p` in full.

**A component in front.** At `EntryRawPrelude.ahead D p` a transfer is the claim `Level E D`, that `D` does
not rise at the edges (`Level.transfer`; exactly so where `p` drops, `transfer_ahead_iff`).

The bounds at `p` (or `Meets` and the bounds of `q`), each transfer or `Level`, the drops at the requests
in `X`, and `OutputsWithin` for a relation other than `Calm C` are hypotheses. No component, charge or final rank is chosen, and
`Solidity.Goals.elabKernelTotal` is not proved. The steps `et3r-rank-closed-final-tail` and
`et3r-rank-closed-final-entry` are to discharge the hypotheses at the final rank.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank
open Semantics ElabV2 ElabAgree ElabAgree.HoistCallTailDecreases
open BuiltinTailClosed (TailComparisons)
open EntryRawPrelude (ahead ahead_iff)
open EntryTail (OpenTree)
open HoistBuiltinDecreases (OutputsWithin)
open HoistBuiltinDecreases.CallEntry (TailRoute)
open ScopedEntryClosed (Calm EarlyRequests EarlyStatements Keeps MemberRequests MemberStatements
  OutputCharges Outputs)
open ScopedEntryRoute (EarlyScoped MemberScoped ScopedGenerated ScopedRequest Undeclared)
open TailAlignedRoute (AlignedTailBounds Placed)
open TailLexLift (TailRequest)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {α β : Type} [WellFoundedRelation α]
  [WellFoundedRelation β] {p : Call → ElabScope → α} {p' : Call → ElabScope → β}
  {D : Call → ElabScope → Nat}

/-! ## Edges and transfers -/

/-- A request that the hoist of an expression makes in a scope. -/
abbrev Edge := ElabScope → Call → RawExpr → Prop

/-- `p` drops at each edge of `E`. -/
def Drops (E : Edge) (p : Call → ElabScope → α) : Prop :=
  ∀ sc i e, E sc i e → WellFoundedRelation.rel (p i sc) (p (.hoist e) sc)

/-- **The transfer**: at each edge of `E`, a drop of `p` is a drop of `p'`. -/
def Transfer (E : Edge) (p : Call → ElabScope → α) (p' : Call → ElabScope → β) : Prop :=
  ∀ sc i e, E sc i e → WellFoundedRelation.rel (p i sc) (p (.hoist e) sc) →
    WellFoundedRelation.rel (p' i sc) (p' (.hoist e) sc)

/-- **The claim on a component in front**: `D` does not rise at an edge of `E`. -/
def Level (E : Edge) (D : Call → ElabScope → Nat) : Prop :=
  ∀ sc i e, E sc i e → D i sc ≤ D (.hoist e) sc

variable {E : Edge}

theorem Drops.carry (b : Drops E p) (t : Transfer E p p') : Drops E p' :=
  fun sc i e h => t sc i e h (b sc i e h)

/-- **The transfer to `ahead D p`**, where `D` does not rise. -/
theorem Level.transfer (l : Level E D) : Transfer E p (ahead D p) :=
  fun sc i e h low => (ahead_iff low).mpr (l sc i e h)

/-- Where `p` drops at the edges, the claim on `D` is all that the transfer asks. -/
theorem transfer_ahead_iff (b : Drops E p) : Transfer E p (ahead D p) ↔ Level E D :=
  ⟨fun t sc i e h => (ahead_iff (b sc i e h)).mp (t sc i e h (b sc i e h)), Level.transfer⟩

/-! ## The call tail -/

/-- A set of requests of a call `f(args…)`. -/
abbrev TailSet := ElabScope → String → List RawExpr → Call → Prop

/-- **The requests of the call tail in `Y`**, where the arguments of a result call are `Aligned`. -/
inductive TailEdge (C : Contract) (R : RawExpr → RawExpr → Prop) (Y : TailSet) : Edge
  | mk {sc f args i} (request : TailRequest C R sc f args i) (placed : Placed R args i)
      (mem : Y sc f args i) : TailEdge C R Y sc i (.call f args)

/-- Every request of the call tail. -/
abbrev TailAll (C : Contract) (R : RawExpr → RawExpr → Prop) : Edge :=
  TailEdge C R fun _ _ _ _ => True

/-- The requests of the call tail that are not in `X`. -/
abbrev TailOutside (C : Contract) (R : RawExpr → RawExpr → Prop) (X : TailSet) : Edge :=
  TailEdge C R fun sc f args i => ¬ X sc f args i

theorem drops_tail_iff : Drops (TailAll C R) p ↔ AlignedTailBounds C R p :=
  ⟨fun b sc _ _ _ r placed => b sc _ _ ⟨r, placed, trivial⟩, fun b sc _ _ h => by
    cases h with | mk r placed => exact b sc _ _ _ r placed⟩

/-- **The aligned bounds pass from `p` to `p'`** by the transfer at the requests of the call tail. -/
theorem aligned_carry (b : AlignedTailBounds C R p) (t : Transfer (TailAll C R) p p') :
    AlignedTailBounds C R p' :=
  Iff.mp drops_tail_iff ((Iff.mpr drops_tail_iff b).carry t)

variable {X : TailSet}

/-- **The same with exceptions**: at the requests in `X` nothing is asked of `p`, and `p'` drops. -/
theorem aligned_split (b : Drops (TailOutside C R X) p) (t : Transfer (TailOutside C R X) p p')
    (direct : Drops (TailEdge C R X) p') : AlignedTailBounds C R p' := fun sc f args i r placed => by
  by_cases x : X sc f args i
  · exact direct sc _ _ ⟨r, placed, x⟩
  · exact b.carry t sc _ _ ⟨r, placed, x⟩

/-- **`TailComparisons` gives the bounds outside any set** at `pair (pair leading payment) q`. With
`TailComparisons.aligned` they are the first hypothesis of `aligned_split` and of `aligned_carry`. -/
theorem comparisons_drop {γ δ : Type} [WellFoundedRelation γ] [WellFoundedRelation δ]
    {leading : Call → ElabScope → α} {payment : Call → ElabScope → γ} {q : Call → ElabScope → δ}
    (b : TailComparisons C R leading payment q) :
    Drops (TailOutside C R X) (TailLexLift.pair (TailLexLift.pair leading payment) q) :=
  fun sc _ _ h => by cases h with | mk r placed => exact b.aligned sc _ _ _ r placed

section Route
variable [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := β))]

/-- **The field `OpenRoutes.tail` at `p'` and its measured knot**, with exceptions. `outputs` is asked
at the knot of `p'`. -/
theorem tailRoute_split (b : Drops (TailOutside C R X) p) (t : Transfer (TailOutside C R X) p p')
    (direct : Drops (TailEdge C R X) p')
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p') C)) :
    TailRoute C p' (knotWith (ElabV3.weightedRank C p') C) :=
  TailAlignedRoute.alignedCallTailBelow (aligned_split b t direct) _
    (HoistBuiltinDecreases.Encodings.outputs_obs outputs)

/-- **The same without exceptions.** -/
theorem tailRoute_carry (b : AlignedTailBounds C R p) (t : Transfer (TailAll C R) p p')
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p') C)) :
    TailRoute C p' (knotWith (ElabV3.weightedRank C p') C) :=
  TailAlignedRoute.alignedCallTailBelow (aligned_carry b t) _
    (HoistBuiltinDecreases.Encodings.outputs_obs outputs)

/-- **For `Calm C` nothing is asked of the outputs.** -/
theorem tailRoute_calm (b : Drops (TailOutside C (Calm C) X) p)
    (t : Transfer (TailOutside C (Calm C) X) p p') (direct : Drops (TailEdge C (Calm C) X) p') :
    TailRoute C p' (knotWith (ElabV3.weightedRank C p') C) :=
  tailRoute_split b t direct (ScopedEntryClosed.outputsWithin_calm _ C)

/-- From `TailComparisons` to its rank with a component in front. -/
example {γ δ : Type} [WellFoundedRelation γ] [WellFoundedRelation δ]
    {leading : Call → ElabScope → α} {payment : Call → ElabScope → γ} {q : Call → ElabScope → δ}
    [DecidableRel (WellFoundedRelation.rel (α := Nat × (α × γ) × δ))]
    (b : TailComparisons C R leading payment q) (level : Level (TailAll C R) D) :
    let r := ahead D (TailLexLift.pair (TailLexLift.pair leading payment) q)
    OutputsWithin R (knotWith (ElabV3.weightedRank C r) C) →
      TailRoute C r (knotWith (ElabV3.weightedRank C r) C) :=
  tailRoute_carry b.aligned level.transfer
end Route

/-! ### At the entry rank -/
section Entry
variable {A B : ElabScope → DispatchReserve.Scheme} {q : Call → ElabScope → α}

/-- **At `EntryTail.rank A B q` the bounds hold outside `OpenTree`**, without `OpenDispatch`. -/
theorem entry_outside (FA : ∀ sc, EntryTail.Meets C R A sc) (FB : ∀ sc, EntryTail.Meets C R B sc)
    (last : CallTailBoundsV2 C R q) :
    Drops (TailOutside C R (OpenTree C)) (EntryTail.rank A B q) := fun sc _ _ h => by
  cases h with
  | mk r _ closed =>
    have a := EntryTail.component (FA sc) r closed
    have b := EntryTail.component (FB sc) r closed
    have low := TailLexLift.boundsV2_iff_requests.mp last _ _ _ _ r
    simp only [EntryTail.rank, WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq] at *
    rcases Nat.lt_or_eq_of_le a with a | a
    · exact .inl (.inl a)
    rcases Nat.lt_or_eq_of_le b with b | b
    · exact .inl (.inr ⟨a, b⟩)
    · exact .inr ⟨⟨a, b⟩, low⟩

/-- **So the entry rank carries over**, under the same premises on `A`, `B` and `q`, where the transfer
holds outside `OpenTree` and `p'` drops at the chains of tests in it. -/
theorem entry_split (FA : ∀ sc, EntryTail.Meets C R A sc) (FB : ∀ sc, EntryTail.Meets C R B sc)
    (last : CallTailBoundsV2 C R q)
    (t : Transfer (TailOutside C R (OpenTree C)) (EntryTail.rank A B q) p')
    (direct : Drops (TailEdge C R (OpenTree C)) p') : AlignedTailBounds C R p' :=
  aligned_split (entry_outside FA FB last) t direct
end Entry

/-! ## The scoped entry -/

/-- The edges to the hoists that `Q` requests. -/
inductive HoistEdge (Q : ElabScope → RawExpr → RawExpr → Prop) : Edge
  | mk {sc e a} (h : Q sc e a) : HoistEdge Q sc (.hoist a) e

/-- The edges to the statements that `G` generates. -/
inductive StmtEdge (G : ElabScope → RawExpr → RawStmt → Prop) : Edge
  | mk {sc e s} (h : G sc e s) : StmtEdge G sc (.stmt s) e

theorem drops_hoist_iff {Q : ElabScope → RawExpr → RawExpr → Prop} : Drops (HoistEdge Q) p ↔
    ∀ sc e a, Q sc e a → WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc) :=
  ⟨fun b sc _ _ h => b sc _ _ ⟨h⟩, fun b sc _ _ h => by cases h with | mk h => exact b sc _ _ h⟩

theorem drops_stmt_iff {G : ElabScope → RawExpr → RawStmt → Prop} : Drops (StmtEdge G) p ↔
    ∀ sc e s, G sc e s → WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc) :=
  ⟨fun b sc _ _ h => b sc _ _ ⟨h⟩, fun b sc _ _ h => by cases h with | mk h => exact b sc _ _ h⟩

/-- The edges of `MemberRequests C`. -/
abbrev MemberRequestEdge (C : Contract) : Edge := HoistEdge (ScopedRequest C)

/-- The edges of `EarlyRequests`: the called name is undeclared. -/
abbrev EarlyRequestEdge : Edge :=
  HoistEdge fun sc e a => Undeclared (fun _ => true) sc e ∧ HoistBuiltinDecreases.EarlyRequest e a

/-- The edges to the statements that `G R` generates, for some relation `R` that meets `Keeps C u v`. -/
abbrev KeptEdge (C : Contract) (u v : ElabScope → String → Nat)
    (G : (RawExpr → RawExpr → Prop) → ElabScope → RawExpr → RawStmt → Prop) : Edge :=
  StmtEdge fun sc e s => ∃ R, Keeps C u v R ∧ G R sc e s

/-- The edges of `MemberStatements C u v`. -/
abbrev MemberStatementEdge (C : Contract) (u v : ElabScope → String → Nat) : Edge :=
  KeptEdge C u v ScopedGenerated

/-- The edges of `EarlyStatements C u v`: the called name is undeclared. -/
abbrev EarlyStatementEdge (C : Contract) (u v : ElabScope → String → Nat) : Edge :=
  KeptEdge C u v fun R sc e s =>
    Undeclared (fun _ => true) sc e ∧ HoistBuiltinDecreases.EarlyGenerated R e s

variable {u v : ElabScope → String → Nat}

theorem memberRequests_carry (b : MemberRequests C p) (t : Transfer (MemberRequestEdge C) p p') :
    MemberRequests C p' :=
  Iff.mp drops_hoist_iff ((Iff.mpr drops_hoist_iff b).carry t)

theorem earlyRequests_carry (b : EarlyRequests p) (t : Transfer EarlyRequestEdge p p') :
    EarlyRequests p' :=
  Iff.mp drops_hoist_iff ((Iff.mpr drops_hoist_iff b).carry t)

theorem drops_kept_iff {G : (RawExpr → RawExpr → Prop) → ElabScope → RawExpr → RawStmt → Prop} :
    Drops (KeptEdge C u v G) p ↔ ∀ R, Keeps C u v R → ∀ sc e s, G R sc e s →
      WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc) :=
  Iff.trans drops_stmt_iff ⟨fun b R keeps sc e s h => b sc e s ⟨R, keeps, h⟩,
    fun b sc e s ⟨R, keeps, h⟩ => b R keeps sc e s h⟩

theorem memberStatements_carry (b : MemberStatements C u v p)
    (t : Transfer (MemberStatementEdge C u v) p p') : MemberStatements C u v p' :=
  Iff.mp drops_kept_iff ((Iff.mpr drops_kept_iff b).carry t)

theorem earlyStatements_carry (b : EarlyStatements C u v p)
    (t : Transfer (EarlyStatementEdge C u v) p p') : EarlyStatements C u v p' :=
  Iff.mp drops_kept_iff ((Iff.mpr drops_kept_iff b).carry t)

/-- **`MemberScoped` at `p'`**, for every relation that meets the three bounds on outputs. -/
theorem memberScoped_carry (keeps : Keeps C u v R) (requests : MemberRequests C p)
    (statements : MemberStatements C u v p) (t : Transfer (MemberRequestEdge C) p p')
    (t' : Transfer (MemberStatementEdge C u v) p p') : MemberScoped C R p' :=
  ⟨memberRequests_carry requests t, memberStatements_carry statements t' R keeps⟩

/-- **`EarlyScoped` at `p'`**, for every relation that meets the three bounds on outputs. -/
theorem earlyScoped_carry (keeps : Keeps C u v R) (requests : EarlyRequests p)
    (statements : EarlyStatements C u v p) (t : Transfer EarlyRequestEdge p p')
    (t' : Transfer (EarlyStatementEdge C u v) p p') : EarlyScoped R p' :=
  ⟨earlyRequests_carry requests t, earlyStatements_carry statements t' R keeps⟩

/-- Both at `ahead D p` for `Outputs C u v`, where `D` does not rise at the four kinds of edges. -/
example (requests : MemberRequests C p) (statements : MemberStatements C u v p)
    (early : EarlyRequests p) (generated : EarlyStatements C u v p)
    (l₁ : Level (MemberRequestEdge C) D) (l₂ : Level (MemberStatementEdge C u v) D)
    (l₃ : Level EarlyRequestEdge D) (l₄ : Level (EarlyStatementEdge C u v) D) :
    MemberScoped C (Outputs C u v) (ahead D p) ∧ EarlyScoped (Outputs C u v) (ahead D p) :=
  have keeps := ScopedEntryClosed.keeps_iff.mpr fun _ _ h => h
  ⟨memberScoped_carry keeps requests statements l₁.transfer l₂.transfer,
    earlyScoped_carry keeps early generated l₃.transfer l₄.transfer⟩

/-- `Calm C` is such a relation under the conditions on the charges. -/
example (charges : OutputCharges u v) (requests : MemberRequests C p)
    (statements : MemberStatements C u v p) (t : Transfer (MemberRequestEdge C) p p')
    (t' : Transfer (MemberStatementEdge C u v) p p') : MemberScoped C (Calm C) p' :=
  memberScoped_carry (Calm.keeps charges) requests statements t t'

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.transfer_ahead_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_ahead_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.aligned_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms aligned_split
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.tailRoute_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tailRoute_split
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.tailRoute_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tailRoute_carry
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.tailRoute_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tailRoute_calm
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.entry_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_split
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.comparisons_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms comparisons_drop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.memberScoped_carry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms memberScoped_carry
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank.earlyScoped_carry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms earlyScoped_carry

end Solidity.ElabKnotLaws.RankClosed.TailEntryAnyRank
