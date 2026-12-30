import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceNested

/-!
# Slice requests and generated statements at the raised rank

The rank is `pair (pair leading payment) (FreshCallValue.refined C)`, where the first two components
are `DispatchReserve.value` at the charges of `DispatchReserve.raised K`, with reserves one and three.
The heads `h` and `h'` of the two schemes are arbitrary: every parent here is a hoist, and no
`Unopened` statement makes a call of its own (`Unopened.rootless`), so the comparisons read no head
(`value_rootless`). `K` is any set of names without the three in `SliceFree`, and `u` any charge of
calls that meets `SliceCodings.Charges`; `charges_raised` keeps these charges under a reserve.

* `request`: the field `request` of `BuiltinBoundsV2` for `SliceRequest R`.
* `transfers`: `SliceNested.TieTransfers` at the last component `refined C`, for any two components
  before it. `request`, `held` and `localPrelude` use only the landed drop that each field assumes;
  `copy` is `copy_trailing`.
* `Unopened R`: the held index declaration and the statements of `sliceCopyBody`, that is
  `SliceGenerated R` without its constructor `prelude`. `leading_noRise` and `payment_noRise`
  compare the first two components at these statements and at the requests, `trailing` the last
  one, and `bounds` the rank. `copy_payment_drops`: at a copy the payment alone is already strict.
* `callable_request`, `callable_bounds`: the instances at `Callable`, `LeadingCount.lead` and the
  heads of `raised`.

**Hypotheses.** `Outputs` collects what is asked of the output relation `R`: an output raises
neither charge and stays `Within C`. `Kept C` meets it at `Callable` (`kept_outputs`) and holds the
outputs of every measured knot (`outputsWithin_kept`).

**Not treated**: the statements that open a view, which `generated_iff` separates. For a raw slice,
`transfers` gives only the last component, and only at a `LocalStmt`; the landed drop it assumes
there is `SliceCodings.local_bounds`. `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedSlices
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional RankPotential
open DispatchReserve (Scheme Callable value scheme raised charge_le callable_written)
open FreshCallValue (refined)
open LoopCodings (most peak peaks)
open LoopPayment (hoistWeights)
open OutputCodings (count callWeights Silent)
open SliceCodings (Charges)
open SlicePayment (cost sliced)
open StatementLexLift (pair)
open NestedOrdinaryOutside (stays_pair_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {K : String → Prop}
  {u : ElabScope → String → Nat} {h h' : ElabScope → String → Nat} {sc : ElabScope}
  {e : RawExpr} {s : RawStmt}

/-! ## The components -/

/-- The payment charge before the reserve. -/
abbrev paid : String → Nat := sliced hoistWeights.call

/-- The leading component: the count at `u`, with a reserve of one at the calls in `K`. -/
noncomputable abbrev leading (K : String → Prop) (u h : ElabScope → String → Nat) :
    Call → ElabScope → Nat :=
  value fun sc => scheme (DispatchReserve.charge K 1 (u sc)) (h sc) .leading

/-- The payment component, with a reserve of three at the calls in `K`. -/
noncomputable abbrev payment (K : String → Prop) (h : ElabScope → String → Nat) :
    Call → ElabScope → Nat :=
  value fun sc => scheme (DispatchReserve.charge K 3 paid) (h sc) .payment

/-- **The raised rank**, at any heads `h` and `h'`. -/
noncomputable abbrev rank (C : Contract) (K : String → Prop) (u h h' : ElabScope → String → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (leading K u h) (payment K h')) (refined C)

/-- The names that `K` must not hold: those that a slice call requests and that `Charges` bounds
from above. -/
structure SliceFree (K : String → Prop) : Prop where
  index : ¬ K "#sliceIndex"
  decode : ¬ K "abi.decode"
  view : ¬ K sliceViewName

/-- **A reserve at `K` keeps the slice charges.** -/
theorem charges_raised {r : Nat} {c : String → Nat} (free : SliceFree K) (low : Charges c) :
    Charges (DispatchReserve.charge K r c) where
  element := Nat.le_trans (Nat.le_of_eq (if_neg free.index))
    (Nat.le_trans low.element (charge_le c _).1)
  decode := by
    rw [show DispatchReserve.charge K r c "abi.decode" = _ from if_neg free.decode,
      show DispatchReserve.charge K r c sliceViewName = _ from if_neg free.view]
    exact Nat.le_trans low.decode (charge_le c _).1

private theorem paid_charges (free : SliceFree K) : Charges (DispatchReserve.charge K 3 paid) :=
  charges_raised free ⟨by decide, by decide⟩

/-- **What is asked of an output** `a` of `e`: it raises neither charge and stays `Within C`. -/
structure Outputs (C : Contract) (K : String → Prop) (u : ElabScope → String → Nat)
    (R : RawExpr → RawExpr → Prop) : Prop where
  count : ∀ sc e a, R e a → count (DispatchReserve.charge K 1 (u sc)) a ≤
    count (DispatchReserve.charge K 1 (u sc)) e
  cost : ∀ e a, R e a → cost (DispatchReserve.charge K 3 paid) a ≤
    cost (DispatchReserve.charge K 3 paid) e
  within : ∀ e a, R e a → Within C e a

/-! ## The generated statements that open nothing -/

/-- The constructors `held` and `copy` of `SliceGenerated R`, with their premises. -/
inductive Unopened (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | held {ix ix' : RawExpr} (off len past : RawExpr) (x : String) (h : R ix ix') :
      Unopened R (.call "#sliceIndex" [off, len, ix, past]) (.decl (.named "uint") x (some ix'))
  | copy {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt} {s : RawStmt}
      (T : RawTy) (L j r : String) (h : inlineSliceOpen t view = .ok (v, pre))
      (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
        (.index (.name r) (.name j)) copy)
      (hs : s ∈ sliceCopyBody v T L j r copy) : Unopened R (.call "#sliceCopy" [view]) s

/-- **A generated statement is `Unopened` or opens a view.** -/
theorem generated_iff : SliceGenerated R e s ↔ Unopened R e s ∨
    ∃ f t view v pre rest, e = .call f (view :: rest) ∧ opensView f = true ∧
      inlineSliceOpen t view = .ok (v, pre) ∧ s ∈ pre := by
  constructor
  · intro g
    cases g with
    | held off len past x h => exact .inl (.held off len past x h)
    | copy T L j r h hc hs => exact .inl (.copy T L j r h hc hs)
    | prelude rest hf h hs => exact .inr ⟨_, _, _, _, _, _, rfl, hf, h, hs⟩
  · rintro (g | ⟨_, _, _, _, _, rest, rfl, hf, h, hs⟩)
    · cases g with
      | held off len past x h => exact .held off len past x h
      | copy T L j r h hc hs => exact .copy T L j r h hc hs
    · exact .prelude rest hf h hs

private theorem rootless_of (own : DispatchReserve.roots s = [])
    (nested : ∀ b ∈ s.blocks, ∀ t ∈ b, t.flatMapDeep DispatchReserve.roots = []) :
    s.flatMapDeep DispatchReserve.roots = [] := by
  rw [RawStmt.flatMapDeep_eq, own, List.nil_append]
  exact List.flatMap_eq_nil_iff.mpr fun b hb => List.flatMap_eq_nil_iff.mpr (nested b hb)

/-- **They make no call that a statement makes**, at any depth. -/
theorem Unopened.rootless (g : Unopened R e s) : s.flatMapDeep DispatchReserve.roots = [] := by
  cases g with
  | held => exact rootless_of rfl nofun
  | copy T L j r _ hc hs =>
    revert s
    cases hc <;>
      simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, List.cons_append, List.nil_append] <;>
      repeat' first
        | apply And.intro
        | (refine rootless_of rfl ?_
           simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
             implies_true, and_true])

/-- Without such a call the value of a statement reads no head. -/
theorem value_rootless {S : ElabScope → Scheme} (none : s.flatMapDeep DispatchReserve.roots = []) :
    value S (.stmt s) sc =
      peak (exprPotential (S sc).w) s + (S sc).unit * ElabLoopMeasure.stmtCount s := by
  simp only [value, Scheme.weight, none, most, Nat.max_zero]

/-! ## The first two components -/

/-- The count of a statement that copies a view is at most that of the view. -/
private theorem copy_count {c : String → Nat} {t : String} {view : RawExpr} {v : SliceView}
    {pre copy : List RawStmt} (T : RawTy) (L j r : String)
    (run : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy, peak (count c) s ≤ count c view := by
  have opened := SliceCodings.open_count (u := c) run
  have add : count c (sliceAdd v.off (.name j)) = max (count c v.off) (count c (.name j)) :=
    sliceAdd_potential_max (callWeights c) rfl rfl _ _
  cases hc <;>
    simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.cons_append, List.nil_append, peak, peaks, most, RawStmt.exprs,
      RawLoopSpec.exprs, Option.toList, List.flatMap_nil, count, exprPotential, callWeights] at * <;>
    omega

/-- **The leading component does not rise** at a slice request or at an `Unopened` statement. -/
theorem leading_noRise (free : SliceFree K) (charges : ∀ sc, Charges (u sc))
    (out : Outputs C K u R) : LexLift.NoRise (SliceRequest R) (Unopened R) (leading K u h) where
  request sc _ _ := SliceCodings.request_count (charges_raised free (charges sc)) (out.count sc)
  statement sc e s g := by
    refine Nat.le_trans (Nat.le_of_eq (value_rootless g.rootless)) ?_
    change peak (count (DispatchReserve.charge K 1 (u sc))) s + 0 * _ ≤
      count (DispatchReserve.charge K 1 (u sc)) e
    rw [Nat.zero_mul, Nat.add_zero]
    cases g with
    | held off len past x h =>
      have := out.count sc _ _ h
      simp only [peak, most, RawStmt.exprs, Option.toList, count, exprPotential,
        exprPotentials] at this ⊢
      omega
    | copy T L j r run hc hs =>
      refine Nat.le_trans (copy_count T L j r run hc _ hs) ?_
      simp only [count, exprPotential, exprPotentials]; omega

/-- **At a copy the payment drops**: the call is charged at least three, its loops at
most two. -/
theorem copy_payment_drops {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt}
    (T : RawTy) (L j r : String) (run : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy,
      payment K h' (.stmt s) sc < payment K h' (.hoist (.call "#sliceCopy" [view])) sc := by
  intro s hs
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (value_rootless
    (Unopened.copy (R := fun _ _ => False) T L j r run hc hs).rootless)) ?_
  have low := SlicePayment.copyBody_cost (u := DispatchReserve.charge K 3 paid) run T L j r hc s hs
  have three : 3 ≤ DispatchReserve.charge K 3 paid "#sliceCopy" :=
    Nat.le_trans (by decide) (charge_le paid _).1
  change peak (cost (DispatchReserve.charge K 3 paid)) s + 1 * _ <
    DispatchReserve.charge K 3 paid "#sliceCopy" + max (cost (DispatchReserve.charge K 3 paid) view) 0
  simp only [SlicePayment.stmtCost] at low
  omega

/-- **The payment does not rise** at a slice request or at an `Unopened` statement. -/
theorem payment_noRise (free : SliceFree K) (out : Outputs C K u R) :
    LexLift.NoRise (SliceRequest R) (Unopened R) (payment K h') where
  request _ _ _ := SlicePayment.request_cost (paid_charges free) out.cost
  statement sc e s g := by
    cases g with
    | held off len past x h =>
      refine Nat.le_trans (Nat.le_of_eq (value_rootless (Unopened.held off len past x h).rootless)) ?_
      have := out.cost _ _ h
      change max (cost (DispatchReserve.charge K 3 paid) _) 0 + 1 * 0 ≤
        DispatchReserve.charge K 3 paid "#sliceIndex" + max _ (max _ (max (cost _ _) _))
      omega
    | copy T L j r run hc hs => exact Nat.le_of_lt (copy_payment_drops T L j r run hc _ hs)

/-! ## The last component -/

section Copy
open scoped RankPotential

/-- **The last component drops at a copy**, at every element copy of the shape `ElementCopy`.
`SliceDecodeCosts.sliceCopy_body` asks for a run of `sliceElementCopy` instead. -/
theorem copy_trailing {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt}
    (T : RawTy) (L j r : String) (run : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy,
      refined C (.stmt s) sc < refined C (.hoist (.call "#sliceCopy" [view])) sc := by
  suffices low : ∀ s ∈ sliceCopyBody v T L j r copy,
      stmtCost C sc s < hoistCost C (.call "#sliceCopy" [view]) from
    fun s hs => RefinedPotential.transfer_hoist (low s hs)
  have := slice_open_weight (C := C) run
  have := sliceAdd_weight (C := C) v.off (.name j)
  rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
  simp only [weights, weight, unit] at *
  cases hc <;>
    simp only [sliceCopyBody, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true] <;>
    exact ⟨by statement_cost, by statement_cost, by statement_cost, by statement_cost⟩

end Copy

/-- **The last component drops** at every slice request and `Unopened` statement. -/
theorem trailing (within : ∀ e a, R e a → Within C e a) :
    BuiltinBoundsV2 (SliceRequest R) (Unopened R) (refined C) where
  request _ _ _ h := RefinedPotential.transfer_hoist (SliceCodings.request_strict within h)
  statement _ _ _ g := by
    cases g with
    | held off len past x h =>
      exact RefinedPotential.transfer_hoist (SliceDecodeCosts.sliceIndex_held x (within _ _ h))
    | copy T L j r run hc hs => exact copy_trailing T L j r run hc _ hs

/-- **`TieTransfers` at `refined C`**, behind any two components. No field uses the ties. -/
theorem transfers (d p : Call → ElabScope → Nat) : SliceNested.TieTransfers C R d p (refined C) where
  request _ _ _ _ low _ _ := RefinedPotential.transfer_hoist low
  held _ _ _ _ _ _ _ _ low _ _ := RefinedPotential.transfer_hoist low
  copy _ _ _ _ _ _ T L j r _ run hc hs _ _ := copy_trailing T L j r run hc _ hs
  localPrelude _ _ _ _ _ _ _ _ _ _ _ _ _ _ low _ _ := RefinedPotential.transfer_hoist low

/-! ## The rank -/

/-- **The raised rank drops** at every slice request and `Unopened` statement. -/
theorem bounds (free : SliceFree K) (charges : ∀ sc, Charges (u sc)) (out : Outputs C K u R) :
    BuiltinBoundsV2 (SliceRequest R) (Unopened R) (rank C K u h h') :=
  have first := leading_noRise (h := h) free charges out
  have second := payment_noRise (h' := h') free out
  NestedBuiltinLift.bounds_of_steady
    ⟨fun sc e a g => stays_pair_iff.mpr (.inr ⟨first.request sc e a g, second.request sc e a g⟩),
      fun sc e s g => stays_pair_iff.mpr (.inr ⟨first.statement sc e s g, second.statement sc e s g⟩)⟩
    (trailing out.within)

/-- **The field `request` of `BuiltinBoundsV2`** for `SliceRequest R` at the raised rank. -/
theorem request (free : SliceFree K) (charges : ∀ sc, Charges (u sc)) (out : Outputs C K u R) :
    ∀ sc e a, SliceRequest R e a →
      WellFoundedRelation.rel (rank C K u h h' (.hoist a) sc) (rank C K u h h' (.hoist e) sc) :=
  (bounds free charges out).request

/-! ## At `Callable` -/

private theorem callable_out {f : String} (hash : f.get 0 = '#' ∨ byteBuiltin f = true)
    (other : f ≠ callValueName) : ¬ Callable f := by
  rintro (eq | ⟨plain, bytes, _⟩) <;> simp_all

/-- `Callable` holds none of the three names. -/
theorem callable_free : SliceFree Callable :=
  ⟨callable_out (.inl (by decide)) (by decide), callable_out (.inr (by decide)) (by decide),
    callable_out (.inl (by decide)) (by decide)⟩

/-- **The request field at `Callable`**, at the raised schemes. -/
theorem callable_request (out : Outputs C Callable LeadingCount.lead R) :
    ∀ sc e a, SliceRequest R e a → WellFoundedRelation.rel
      (pair (pair (value (raised Callable 1 LeadingCount.lead .leading))
        (value (raised Callable 3 (fun _ => paid) .payment))) (refined C) (.hoist a) sc)
      (pair (pair (value (raised Callable 1 LeadingCount.lead .leading))
        (value (raised Callable 3 (fun _ => paid) .payment))) (refined C) (.hoist e) sc) :=
  request callable_free LeadingCount.slice_charges out

/-- **The bounds at `Callable`**, at the raised schemes. -/
theorem callable_bounds (out : Outputs C Callable LeadingCount.lead R) :
    BuiltinBoundsV2 (SliceRequest R) (Unopened R)
      (pair (pair (value (raised Callable 1 LeadingCount.lead .leading))
        (value (raised Callable 3 (fun _ => paid) .payment))) (refined C)) :=
  bounds callable_free LeadingCount.slice_charges out

/-- No name that hoisting writes by itself is `Callable`. -/
theorem silent_out {f : String} (silent : Silent f) : ¬ Callable f := by
  rcases silent with cast | rfl | bytes
  · exact callable_written f (.primitive (.inr (.inl cast)))
  · exact callable_out (.inl (by decide)) (by decide)
  · exact callable_written f (.primitive (.inl bytes))

/-- An output stays `Within C` and raises neither charge at `Callable`, in every scope. -/
def Kept (C : Contract) (e a : RawExpr) : Prop :=
  Within C e a ∧ ∀ sc : ElabScope,
    count (DispatchReserve.charge Callable 1 (LeadingCount.lead sc)) a ≤
      count (DispatchReserve.charge Callable 1 (LeadingCount.lead sc)) e ∧
    cost (DispatchReserve.charge Callable 3 paid) a ≤ cost (DispatchReserve.charge Callable 3 paid) e

/-- **`Kept C` meets the hypothesis** of `callable_request` and `callable_bounds`. -/
theorem kept_outputs (C : Contract) : Outputs C Callable LeadingCount.lead (Kept C) :=
  ⟨fun sc _ _ h => (h.2 sc).1, fun _ _ h => (h.2 { funs := [] }).2, fun _ _ h => h.1⟩

/-- **The outputs of every measured knot are `Kept`.** -/
theorem outputsWithin_kept [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (Kept C) (knotWith μ C) :=
  OutputRelation.outputsWithin_scoped μ C
    (fun sc => DispatchReserve.charge Callable 1 (LeadingCount.lead sc))
    (fun _ => DispatchReserve.charge Callable 3 paid)
    (fun sc f silent => (if_neg (silent_out silent)).trans (LeadingCount.lead_silent sc f silent))
    (fun _ f silent => (if_neg (silent_out silent)).trans <|
      (OutputsPaymentCharges.sliced_silent f silent).trans (Nat.le_zero.mp <|
        OutputsPaymentCharges.sliced_silent f silent ▸ OutputsPaymentCharges.sliced_landed f).symm)
    (fun _ f => Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (charge_le _ f).1)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.Unopened.rootless' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Unopened.rootless
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.leading_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.payment_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.copy_payment_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_payment_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.trailing' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.transfers' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.request' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.callable_request' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.callable_bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedSlices.outputsWithin_kept' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_kept

end Solidity.ElabKnotLaws.RankClosed.RaisedSlices
