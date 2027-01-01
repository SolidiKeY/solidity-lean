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
* `Calm C` names no charge: the weight, the landed payment, and an output without effects. Every
  measured knot keeps it (`outputsWithin_calm`), without a premise. It bounds the count along a path and
  the summed count at any charge that is zero on the silent names (`Calm.count`, `Calm.summed`), and the
  payment at any charge that agrees with the landed one there and dominates it (`Calm.payment`, with
  `Calm.sliced` and `Calm.landed`). So it implies `Outputs C u v` under `OutputCharges u v`.
* `raisedRank K C` is the common rank in the form `DispatchReserve.raised`. `outputsWithin_raised`,
  `memberScoped_raised` and `earlyScoped_raised` are the fields there for `Calm C`, the last two where `K`
  holds no silent name, as for `Callable` (`silent_not_callable`).

**The request and statement comparisons are hypotheses, and none is proved here.** The conditions on the
charges are proved at the raised form (`raised_charges`, `callable_outputCharges`) and assumed at `rank C`.
`et3r-rank-open-discharge` is to supply what is assumed from these plan steps:

* `OutputCharges` at `rank C`: `et3r-rank-closed-reserved-output-charges`;
* `MemberRequests` and `EarlyRequests`: `et3r-rank-closed-scoped-reserved-requests`;
* `MemberStatements`: `et3r-rank-closed-scoped-generated-reserve`;
* `EarlyStatements`: `et3r-rank-closed-early-generated-reserve`.

The two statement hypotheses range over every relation that meets `Keeps C u v`, that is, over the
relations within `Outputs C u v` (`keeps_iff`). So their proofs may use the weight, count and payment
bounds on outputs, and no other property of the relation.

`Outputs` bounds the count along a path at the charge `u`, and the payment at the charge `v`. It does not
state the bounds at the charges without the reserve, nor any for the summed count `TailCodings.count`;
`Calm C` gives those.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases RankPotential
open DispatchReserve (Callable charge leading payment raised scheme value)
open LoopPayment (hoistLoops hoistWeights)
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

/-! ## The conditions and the comparisons -/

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

/-! ## A relation without charges -/

/-- **What every measured knot gives, at no charge**: no more weight, no more of the landed payment,
and an output without effects. -/
def Calm (C : Contract) (e a : RawExpr) : Prop :=
  Within C e a ∧ hoistLoops a ≤ hoistLoops e ∧ a.hasIncDec = false

mutual
/-- `OutputCodings.count_silent` for the summed count: without effects only silent calls are made. -/
theorem summed_silent {c : String → Nat} (zero : ∀ f, Silent f → c f = 0) (e : RawExpr)
    (calm : e.hasIncDec = false) : TailCodings.count c e = 0 := by
  cases e with
  | num | name | bool | env => rfl
  | field a | unop _ a | newArr _ a =>
    exact summed_silent zero a (by simpa [RawExpr.hasIncDec, RawExpr.any] using calm)
  | index a b | binop _ a b =>
    simp only [OutputCodings.node_effects, Bool.or_eq_false_iff] at calm
    simp only [TailCodings.count, summed_silent zero _ calm.1, summed_silent zero _ calm.2]
  | ternary a b c | modular _ a b c =>
    simp only [OutputCodings.node_effects, Bool.or_eq_false_iff] at calm
    simp only [TailCodings.count, summed_silent zero _ calm.1.1, summed_silent zero _ calm.1.2,
      summed_silent zero _ calm.2]
  | incDec | named | assign | opAssign => simp [RawExpr.hasIncDec, RawExpr.any] at calm
  | tuple args =>
    exact summeds_silent zero args (by simpa [RawExpr.hasIncDec, RawExpr.any] using calm)
  | call f args =>
    simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at calm
    have none := zero f (by
      unfold Silent; cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all)
    simp only [TailCodings.count, none, summeds_silent zero args (by simpa using calm.2)]
private theorem summeds_silent {c : String → Nat} (zero : ∀ f, Silent f → c f = 0)
    (args : List RawExpr) (calm : ∀ a ∈ args, a.hasIncDec = false) :
    TailCodings.counts c args = 0 := by
  cases args with
  | nil => rfl
  | cons a args =>
    simp only [TailCodings.counts, summed_silent zero a (calm a (List.mem_cons_self ..)),
      summeds_silent zero args fun b hb => calm b (List.mem_cons_of_mem _ hb)]
end

/-- **Every measured knot keeps `Calm C`**, without a condition. -/
theorem outputsWithin_calm {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] [FreshNames] (μ : Call → ElabScope → α)
    (C : Contract) : OutputsWithin (Calm C) (knotWith μ C) := fun e sc out run =>
  ⟨outputsWithin_knotWith μ C e sc out run, OutputsPayment.outputsWithin_hoistLoops μ C e sc out run,
    OutputCodings.hoisted_calm μ C e sc out run⟩

section Calm
variable {c : String → Nat}

/-- The largest count along a path does not rise, at any charge that is zero on the silent names. -/
theorem Calm.count (h : Calm C e a) (zero : ∀ f, Silent f → c f = 0) :
    OutputCodings.count c a ≤ OutputCodings.count c e :=
  Nat.le_trans (Nat.le_of_eq (OutputCodings.count_silent zero a h.2.2)) (Nat.zero_le _)

/-- **Nor does the summed count**: at `LeadingCount.lead sc` this is `Kept.total` of the
tail preparation. -/
theorem Calm.summed (zero : ∀ f, Silent f → c f = 0) :
    TailCodings.Keeps (TailCodings.count c) (Calm C) := fun _ a h =>
  Nat.le_trans (Nat.le_of_eq (summed_silent zero a h.2.2)) (Nat.zero_le _)

/-- **Nor does the payment**, at any charge that agrees with the landed one on the silent names and is
nowhere below it. -/
theorem Calm.payment (agree : ∀ f, Silent f → c f = hoistWeights.call f)
    (dominates : ∀ f, hoistWeights.call f ≤ c f) :
    LoopPaymentCharges.OutputsKeep c (Calm C) := fun e a h =>
  Nat.le_trans (Nat.le_of_eq (OutputRelation.calm_cost_eq agree a h.2.2)) <|
    Nat.le_trans h.2.1 (OutputsPaymentCharges.cost_mono dominates e)

/-- The landed payment: `OutputBounds.landed` of the tail dispatch. -/
theorem Calm.landed : LoopPayment.OutputsKeep (Calm C) := fun _ _ h => h.2.1

/-- The sliced payment agrees with the landed one on the silent names: both are zero there. -/
theorem sliced_agree (f : String) (h : Silent f) :
    sliced hoistWeights.call f = hoistWeights.call f := by
  have := OutputsPaymentCharges.sliced_silent f h
  have := OutputsPaymentCharges.sliced_landed f
  omega

/-- The sliced payment: `Kept.sliced` of the tail preparation. -/
theorem Calm.sliced : LoopPaymentCharges.OutputsKeep (sliced hoistWeights.call) (Calm C) :=
  Calm.payment sliced_agree OutputsPaymentCharges.sliced_landed

/-- **`Calm C` meets the three bounds** at all charges with the conditions of `OutputCharges`. -/
theorem Calm.keeps (charges : OutputCharges u v) : Keeps C u v (Calm C) where
  within _ _ h := h.1
  count sc _ _ h := h.count (charges.silent sc)
  payment sc := Calm.payment (charges.agree sc) (charges.dominates sc)

/-- So it implies `Outputs C u v` there. -/
theorem Calm.outputs (charges : OutputCharges u v) (h : Calm C e a) : Outputs C u v e a :=
  keeps_iff.mp (Calm.keeps charges) e a h

variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- **`MemberScoped` for `Calm C`**, from the same two comparisons. -/
theorem memberScoped_calm (charges : OutputCharges u v) (requests : MemberRequests C p)
    (statements : MemberStatements C u v p) : MemberScoped C (Calm C) p :=
  ⟨requests, statements _ (Calm.keeps charges)⟩

/-- **`EarlyScoped` for `Calm C`**, from the same two comparisons. -/
theorem earlyScoped_calm (charges : OutputCharges u v) (requests : EarlyRequests p)
    (statements : EarlyStatements C u v p) : EarlyScoped (Calm C) p :=
  ⟨requests, statements _ (Calm.keeps charges)⟩
end Calm

/-! ## At the raised rank -/

section Raised
variable (K : String → Prop)

/-- **The common rank in the raised form**: every head pays the reserve, and so does a call of a name
in `K`. The working instance of `K` is `DispatchReserve.Callable`. -/
noncomputable abbrev raisedRank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value (raised K 1 LeadingCount.lead .leading))
    (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment))) (FreshCallValue.refined C)

/-- What the leading component of `raisedRank K` charges a call in an expression. -/
noncomputable abbrev raisedLead (sc : ElabScope) : String → Nat := charge K 1 (LeadingCount.lead sc)

/-- What its payment charges a call in an expression, in every scope. -/
noncomputable abbrev raisedPay (_ : ElabScope) : String → Nat :=
  charge K 3 (sliced hoistWeights.call)

variable {K}

/-- **The charges of the raised rank meet the conditions** where `K` holds no silent name. -/
theorem raised_charges (out : ∀ f, Silent f → ¬ K f) : OutputCharges (raisedLead K) (raisedPay K) where
  silent sc f h := (if_neg (out f h)).trans (LeadingCount.lead_silent sc f h)
  agree _ f h := (if_neg (out f h)).trans (sliced_agree f h)
  dominates _ f := Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (DispatchReserve.charge_le _ f).1

/-- **No silent name is `Callable`**: the passes write casts and `bytesN`, and the marker of byte
literals is internal. -/
theorem silent_not_callable (f : String) (h : Silent f) : ¬ Callable f := by
  rcases h with h | rfl | h
  · exact DispatchReserve.callable_written f (.primitive (.inr (.inl h)))
  · exact fun callable => callable.elim (by decide) fun h => h.1 (by decide)
  · exact DispatchReserve.callable_written f (.primitive (.inl h))

/-- **At `Callable` both charges meet them**, without a premise. -/
theorem callable_outputCharges : OutputCharges (raisedLead Callable) (raisedPay Callable) :=
  raised_charges silent_not_callable

/-- Neither component of the raised rank rises from the hoist of a source to that of its output. -/
theorem raised_value_le (h : Outputs C (raisedLead K) (raisedPay K) e a) (sc : ElabScope) :
    value (raised K 1 LeadingCount.lead .leading) (.hoist a) sc ≤
        value (raised K 1 LeadingCount.lead .leading) (.hoist e) sc ∧
      value (raised K 3 (fun _ => sliced hoistWeights.call) .payment) (.hoist a) sc ≤
        value (raised K 3 (fun _ => sliced hoistWeights.call) .payment) (.hoist e) sc :=
  h.value_le (fun sc f => max (LeadingCount.lead sc f) 1)
    (fun _ f => max (sliced hoistWeights.call f) 3) sc

/-- **The field `outputs` of `ScopedOpen`** at the raised rank, for `Calm C` and for every `K`. -/
theorem outputsWithin_raised [FreshNames]
    [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))] (C : Contract) :
    OutputsWithin (Calm C) (knotWith (ElabV3.weightedRank C (raisedRank K C)) C) :=
  outputsWithin_calm _ C

/-- **The field `bounds` of `ScopedOpen`** at the raised rank, for `Calm C`. -/
theorem memberScoped_raised (out : ∀ f, Silent f → ¬ K f)
    (requests : MemberRequests C (raisedRank K C))
    (statements : MemberStatements C (raisedLead K) (raisedPay K) (raisedRank K C)) :
    MemberScoped C (Calm C) (raisedRank K C) :=
  memberScoped_calm (raised_charges out) requests statements

/-- **The field `early` of `ScopedOpen`** at the raised rank, for `Calm C`. -/
theorem earlyScoped_raised (out : ∀ f, Silent f → ¬ K f)
    (requests : EarlyRequests (raisedRank K C))
    (statements : EarlyStatements C (raisedLead K) (raisedPay K) (raisedRank K C)) :
    EarlyScoped (Calm C) (raisedRank K C) :=
  earlyScoped_calm (raised_charges out) requests statements
end Raised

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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.outputsWithin_raised' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.memberScoped_raised' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memberScoped_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.earlyScoped_raised' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms earlyScoped_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.Calm.outputs' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Calm.outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.Calm.summed' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Calm.summed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed.callable_outputCharges' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_outputCharges

end Solidity.ElabKnotLaws.RankClosed.ScopedEntryClosed
