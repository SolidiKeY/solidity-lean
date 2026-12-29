import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute

/-!
# The output relation and the scoped entry bounds at the reserved rank

`rank C` is `pair (pair (value leading) (value payment)) (refined C)`, with the two components of
`DispatchReserve` that hold a reserve at `#callValue`. This file fixes one output relation for it and
assembles three fields of `ScopedEntryRoute.ScopedOpen`: `outputs`, `bounds` and `early`.

* `Outputs C u v` is the relation of `OutputRelation.outputsWithin_scoped` at charges `u` of the
  leading count and `v` of the payment, which may read the scope. `Outputs.within`, `Outputs.count`
  and `Outputs.payment` are its projections, `Outputs.value_le` the last two at the hoists of the two
  components, whatever heads cost. `Reserved C` is the relation at the charges of `rank C`.
* `outputsWithin`, `memberScoped` and `earlyScoped` are the fields at any `u` and `v`, the first at any
  measured knot and the others at any potential, so another leading charge can use them.
  `outputsWithin_rank`, `memberScoped_rank` and `earlyScoped_rank` are the fields at `rank C`.

**The comparisons are hypotheses, and none is proved here.** `et3r-rank-open-discharge` is to supply
them from these plan steps:

* `OutputCharges`, the three conditions on the charges: `et3r-rank-closed-reserved-output-charges`;
* `MemberRequests` and `EarlyRequests`: `et3r-rank-closed-scoped-reserved-requests`;
* `MemberStatements`: `et3r-rank-closed-scoped-generated-reserve`;
* `EarlyStatements`: `et3r-rank-closed-early-generated-reserve`.

The two statement hypotheses range over every relation that meets `Keeps C u v`, that is, over the
relations within `Outputs C u v` (`keeps_iff`). So their proofs may use the weight, count and payment
bounds on outputs, and no other property of the relation.

`Outputs` bounds the count along a path at the charge `u`, and the payment at the charge `v`. It does not
state the bounds at the charges without the reserve, nor any for the summed count `TailCodings.count`.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases RankPotential
open DispatchReserve (charge leading payment scheme value)
open LoopPayment (hoistWeights)
open OutputCodings (Silent count)
open ScopedEntryRoute (EarlyScoped MemberScoped ScopedGenerated ScopedRequest Undeclared)
open SlicePayment (cost sliced)
open StatementLexLift (pair)

/-! ## The output relation -/

/-- **What a hoisted value `a` keeps of its source `e`**: no more weight and, at every observation
scope, no more of the leading count at `u` and of the payment at `v`. -/
def Outputs (C : Contract) (u v : ElabScope → String → Nat) (e a : RawExpr) : Prop :=
  Within C e a ∧ ∀ sc, count (u sc) a ≤ count (u sc) e ∧ cost (v sc) a ≤ cost (v sc) e

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {u v : ElabScope → String → Nat}
  {e a : RawExpr}

theorem Outputs.within (h : Outputs C u v e a) : Within C e a := h.1

theorem Outputs.count (h : Outputs C u v e a) (sc : ElabScope) :
    count (u sc) a ≤ count (u sc) e := (h.2 sc).1

theorem Outputs.payment (h : Outputs C u v e a) (sc : ElabScope) :
    cost (v sc) a ≤ cost (v sc) e := (h.2 sc).2

/-- The two components do not rise from the hoist of `e` to that of `a`, whatever their heads cost. -/
theorem Outputs.value_le (h : Outputs C u v e a) (k l : ElabScope → String → Nat) (sc : ElabScope) :
    value (fun sc => scheme (u sc) (k sc) .leading) (.hoist a) sc ≤
        value (fun sc => scheme (u sc) (k sc) .leading) (.hoist e) sc ∧
      value (fun sc => scheme (v sc) (l sc) .payment) (.hoist a) sc ≤
        value (fun sc => scheme (v sc) (l sc) .payment) (.hoist e) sc := h.2 sc

/-- The three bounds, asked of any relation `R`. -/
structure Keeps (C : Contract) (u v : ElabScope → String → Nat) (R : RawExpr → RawExpr → Prop) :
    Prop where
  within : ∀ e a, R e a → Within C e a
  count : ∀ sc e a, R e a → count (u sc) a ≤ count (u sc) e
  payment : ∀ sc e a, R e a → cost (v sc) a ≤ cost (v sc) e

/-- `Outputs C u v` is the largest relation that meets them. -/
theorem keeps_iff : Keeps C u v R ↔ ∀ e a, R e a → Outputs C u v e a :=
  ⟨fun k e a h => ⟨k.within e a h, fun sc => ⟨k.count sc e a h, k.payment sc e a h⟩⟩,
    fun k => ⟨fun e a h => (k e a h).within, fun sc e a h => (k e a h).count sc,
      fun sc e a h => (k e a h).payment sc⟩⟩

/-! ## The comparisons that are assumed -/

/-- **The conditions on the charges** under which every measured knot keeps `Outputs C u v`. -/
structure OutputCharges (u v : ElabScope → String → Nat) : Prop where
  silent : ∀ sc f, Silent f → u sc f = 0
  agree : ∀ sc f, Silent f → v sc f = hoistWeights.call f
  dominates : ∀ sc f, hoistWeights.call f ≤ v sc f

section Comparisons
variable {α : Type} [WellFoundedRelation α]

/-- **The field `request` of `MemberScoped`** at `p`. -/
abbrev MemberRequests (C : Contract) (p : Call → ElabScope → α) : Prop :=
  ∀ sc e a, ScopedRequest C sc e a → WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)

/-- **The field `request` of `EarlyScoped`** at `p`. -/
abbrev EarlyRequests (p : Call → ElabScope → α) : Prop :=
  ∀ sc e a, Undeclared (fun _ => true) sc e ∧ EarlyRequest e a →
    WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)

/-- **The field `statement` of `MemberScoped`** at `p`, from the three bounds on outputs. -/
abbrev MemberStatements (C : Contract) (u v : ElabScope → String → Nat)
    (p : Call → ElabScope → α) : Prop :=
  ∀ R, Keeps C u v R → ∀ sc e s, ScopedGenerated R sc e s →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-- **The field `statement` of `EarlyScoped`** at `p`, from the three bounds on outputs. -/
abbrev EarlyStatements (C : Contract) (u v : ElabScope → String → Nat)
    (p : Call → ElabScope → α) : Prop :=
  ∀ R, Keeps C u v R → ∀ sc e s, Undeclared (fun _ => true) sc e ∧ EarlyGenerated R e s →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-! ## The three fields, at any charges -/

/-- **Every measured knot keeps `Outputs C u v`**, under the conditions on the charges. -/
theorem outputsWithin [DecidableRel (WellFoundedRelation.rel (α := α))] [FreshNames]
    (μ : Call → ElabScope → α) (C : Contract) (charges : OutputCharges u v) :
    OutputsWithin (Outputs C u v) (knotWith μ C) :=
  OutputRelation.outputsWithin_scoped μ C u v charges.silent charges.agree charges.dominates

variable {p : Call → ElabScope → α}

/-- **`MemberScoped` for `Outputs C u v`**, from its two comparisons. -/
theorem memberScoped (requests : MemberRequests C p) (statements : MemberStatements C u v p) :
    MemberScoped C (Outputs C u v) p :=
  ⟨requests, statements _ (keeps_iff.mpr fun _ _ h => h)⟩

/-- **`EarlyScoped` for `Outputs C u v`**, from its two comparisons. -/
theorem earlyScoped (requests : EarlyRequests p) (statements : EarlyStatements C u v p) :
    EarlyScoped (Outputs C u v) p :=
  ⟨requests, statements _ (keeps_iff.mpr fun _ _ h => h)⟩

end Comparisons

/-! ## At the reserved rank -/

/-- **The common reserved rank**: leading count, payment, `refined C`. -/
noncomputable abbrev rank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value leading) (value payment)) (FreshCallValue.refined C)

/-- What `DispatchReserve.leading` charges a call in an expression. -/
noncomputable abbrev leadCharge (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (LeadingCount.lead sc)

/-- What `DispatchReserve.payment` charges a call in an expression, in every scope. -/
noncomputable abbrev payCharge (_ : ElabScope) : String → Nat :=
  charge (· = callValueName) 3 (sliced hoistWeights.call)

/-- **The output relation of the reserved rank.** -/
abbrev Reserved (C : Contract) : RawExpr → RawExpr → Prop := Outputs C leadCharge payCharge

/-- Neither reserved component rises from the hoist of a source to that of its output. -/
theorem reserved_value_le (h : Reserved C e a) (sc : ElabScope) :
    value leading (.hoist a) sc ≤ value leading (.hoist e) sc ∧
      value payment (.hoist a) sc ≤ value payment (.hoist e) sc :=
  h.value_le (fun sc => (leading sc).head) (fun sc => (payment sc).head) sc

variable [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- **The field `outputs` of `ScopedOpen`** at the reserved rank. -/
theorem outputsWithin_rank (C : Contract) (charges : OutputCharges leadCharge payCharge) :
    OutputsWithin (Reserved C) (knotWith (ElabV3.weightedRank C (rank C)) C) :=
  outputsWithin _ C charges

omit [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- **The field `bounds` of `ScopedOpen`** at the reserved rank. -/
theorem memberScoped_rank (requests : MemberRequests C (rank C))
    (statements : MemberStatements C leadCharge payCharge (rank C)) :
    MemberScoped C (Reserved C) (rank C) := memberScoped requests statements

/-- **The field `early` of `ScopedOpen`** at the reserved rank. -/
theorem earlyScoped_rank (requests : EarlyRequests (rank C))
    (statements : EarlyStatements C leadCharge payCharge (rank C)) :
    EarlyScoped (Reserved C) (rank C) := earlyScoped requests statements

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.reserved_value_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_value_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.outputsWithin_rank' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_rank
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.memberScoped_rank' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memberScoped_rank
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.earlyScoped_rank' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms earlyScoped_rank

end Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed
