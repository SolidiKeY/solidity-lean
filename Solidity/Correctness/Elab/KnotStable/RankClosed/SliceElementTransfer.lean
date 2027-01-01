import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRankLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# Transfer of the slice element request

The slice resume in `EntrySlicesField.sliceEntry_guarded` supplies the successful opener
and keeps the original index. `raw_request_value` and `descriptor_values` compute the
two opening cases in the original reader. `landed_stays` and `pays_at_scheme` give the
weak and strict comparisons at the landed charges. `inserted_iff` identifies the
remaining comparisons for the inserted rank. The old level rises in
`descriptor_obstruction`, even though both landed schemes tie. On all four ties,
the repaired last component must strictly decrease on this same request.
-/

namespace Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer
open Semantics ElabV2 ElabV3 ElabAgree.HoistBuiltinDecreases
open DispatchReserve (Scheme Light scheme value)
open EntryRank (leading)
open RaisedEntry (payment Raised Undeclared)
open RankInsert (Low inserted)
open StatementLexLift (stays_nat_iff)

variable {C : Contract} {sc : ElabScope} {t : String}
  {view : RawExpr} {v : SliceView} {pre : List RawStmt}

/-- The original slice element read. -/
abbrev parent (view ix : RawExpr) : Call := .hoist (.call "#sliceAt" [view, ix])

/-- The request from the actual opened view, retaining the original index. -/
abbrev request (v : SliceView) (ix : RawExpr) : Call :=
  .hoist (.index (.name v.base) (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"]))

/-- The values at a reader with free atoms and unary nodes. -/
theorem values (S : ElabScope → Scheme) (light : Light (S sc))
    (unary : (S sc).w.unary = 0) (ix : RawExpr) :
    let w := (S sc).w
    value S (parent view ix) sc = w.call "#sliceAt" + max (exprPotential w view) (exprPotential w ix) ∧
    value S (request v ix) sc = w.call "#sliceIndex" +
      max (exprPotential w v.off) (max (exprPotential w v.len) (exprPotential w ix)) := by
  simp only [value, exprPotential, exprPotentials, light.atom, unary, Nat.max_zero, Nat.zero_max,
    Nat.zero_add, and_self]

/-- At each successful raw opening, the translated offset and length are free.
The emitted request retains the charge of the original index. -/
theorem raw_request_value (S : ElabScope → Scheme) (light : Light (S sc))
    (unary : (S sc).w.unary = 0) {b lo hi : RawExpr} (ix : RawExpr)
    (openRun : inlineSliceOpen t (.call "#sliceRaw" [b, lo, hi]) = .ok (v, pre)) :
    value S (request v ix) sc = (S sc).w.call "#sliceIndex" + exprPotential (S sc).w ix := by
  obtain ⟨off, _, len⟩ := inlineSliceOpen_raw_potential_zero (S sc).w light.atom unary
    (light.binary .sub (by decide)) t b lo hi v pre openRun
  rw [(values (view := .call "#sliceRaw" [b, lo, hi]) S light unary ix).2, off, len,
    Nat.zero_max, Nat.zero_max]

/-- At a successful descriptor opening the parent counts the descriptor marker and
the larger recorded bound. The request keeps the larger bound and the original index. -/
theorem descriptor_values (S : ElabScope → Scheme) (light : Light (S sc))
    (unary : (S sc).w.unary = 0) (ix : RawExpr)
    (descriptor : view = .call "#sliceDesc" [.name v.base, v.off, v.fin]) :
    let w := (S sc).w
    let bounds := max (exprPotential w v.off) (exprPotential w v.fin)
    value S (parent view ix) sc =
      w.call "#sliceAt" + max (w.call "#sliceDesc" + bounds) (exprPotential w ix) ∧
    value S (request v ix) sc = w.call "#sliceIndex" + max bounds (exprPotential w ix) := by
  have ⟨src, dst⟩ := values (v := v) (view := view) S light unary ix
  rw [descriptor] at src
  simp only [exprPotential, exprPotentials, light.atom, Nat.max_zero, Nat.zero_max] at src
  have len := sliceSub_potential_max (S sc).w light.atom (light.binary .sub (by decide)) v.fin v.off
  change exprPotential (S sc).w v.len = _ at len
  rw [len] at dst
  refine ⟨by simpa only [descriptor] using src, ?_⟩
  omega

private theorem stays_at_scheme (c h : ElabScope → String → Nat) (p)
    (charges : SliceCodings.Charges (c sc)) (ix : RawExpr)
    (openRun : inlineSliceOpen t view = .ok (v, pre)) :
    value (fun sc => scheme (c sc) (h sc) p) (request v ix) sc ≤
      value (fun sc => scheme (c sc) (h sc) p) (parent view ix) sc := by
  cases p with
  | leading =>
    exact SliceCodings.request_count charges (R := fun _ _ => False) (fun _ _ h => h.elim)
      (.element ix openRun)
  | payment =>
    exact SlicePayment.request_cost charges (R := fun _ _ => False) (fun _ _ h => h.elim)
      (.element ix openRun)

/-- The landed leading and payment schemes stay at each element request in any reader. -/
theorem landed_stays (ix : RawExpr) (openRun : inlineSliceOpen t view = .ok (v, pre)) :
    value leading (request v ix) sc ≤ value leading (parent view ix) sc ∧
    value payment (request v ix) sc ≤ value payment (parent view ix) sc := by
  have charges := EntrySlices.reserved_charges (fun sc => (EntrySlices.raised_reserves sc).1) sc
  exact ⟨stays_at_scheme _ _ .leading charges.1 ix openRun,
    stays_at_scheme _ _ .payment charges.2 ix openRun⟩

/-- At either kind of scheme, the marker charge or the maximum operand charge
must drop strictly. The landed instances take the element inequality from
`EntrySlices.reserved_charges`, at every scope. -/
theorem pays_at_scheme (c h : ElabScope → String → Nat) (p)
    (marker : c sc "#sliceIndex" ≤ c sc "#sliceAt") (ix : RawExpr)
    (openRun : inlineSliceOpen t view = .ok (v, pre)) :
    let S := fun sc => scheme (c sc) (h sc) p
    let w := (S sc).w
    value S (request v ix) sc < value S (parent view ix) sc ↔
      c sc "#sliceIndex" < c sc "#sliceAt" ∨
      max (exprPotential w v.off) (max (exprPotential w v.len) (exprPotential w ix)) <
        max (exprPotential w view) (exprPotential w ix) := by
  let S := fun sc => scheme (c sc) (h sc) p
  have unary : (S sc).w.unary = 0 := by cases p <;> rfl
  have ⟨src, dst⟩ := values (view := view) (v := v) (sc := sc) S
    (DispatchReserve.scheme_light ..) unary ix
  have bounds : exprPotential (S sc).w v.off ≤ exprPotential (S sc).w view ∧
      exprPotential (S sc).w v.len ≤ exprPotential (S sc).w view := by
    cases p with
    | leading => exact SliceCodings.open_count openRun
    | payment => exact SlicePayment.open_cost openRun
  let w := (S sc).w
  let srcMax := max (exprPotential w view) (exprPotential w ix)
  let dstMax := max (exprPotential w v.off) (max (exprPotential w v.len) (exprPotential w ix))
  have srcEq : value S (parent view ix) sc = c sc "#sliceAt" + srcMax :=
    src.trans (congrArg (· + srcMax) (DispatchReserve.scheme_call "#sliceAt").1)
  have dstEq : value S (request v ix) sc = c sc "#sliceIndex" + dstMax :=
    dst.trans (congrArg (· + dstMax) (DispatchReserve.scheme_call "#sliceIndex").1)
  have low : dstMax ≤ srcMax := by
    obtain ⟨off, len⟩ := bounds
    dsimp only [srcMax, dstMax, w]
    omega
  change value S _ _ < value S _ _ ↔ c sc "#sliceIndex" < c sc "#sliceAt" ∨ dstMax < srcMax
  rw [srcEq, dstEq]
  omega

/-- Only the original spelling is tested for the index. The parent is also
raised by an undeclared index, even in a reader that declares the parent. -/
theorem marker_raised (sc : ElabScope) :
    (Raised sc "#sliceIndex" ↔ Undeclared sc "#sliceIndex") ∧
    (Raised sc "#sliceAt" ↔ Undeclared sc "#sliceAt" ∨ Undeclared sc "#sliceIndex") := by
  have index := RaisedEntry.unwritten (f := "#sliceIndex") rfl (by decide)
  have read := RaisedEntry.unwritten (f := "#sliceAt") rfl (by decide)
  constructor
  · simp [Raised, RaisedEntry.partners, index, callValueName, sliceViewName]
  · constructor
    · rintro (impossible | ⟨⟨g, mem, free⟩, _, _⟩)
      · exact absurd impossible (by decide)
      · change g ∈ ["#sliceAt", "#sliceIndex"] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact .inl free
        · exact .inr free
    · intro free
      refine .inr ⟨?_, read, by decide⟩
      rcases free with free | free
      · exact ⟨_, .head _, free⟩
      · exact ⟨_, .tail _ (.head _), free⟩

open Classical in
/-- At either internal spelling, the two schemes charge their reserves where
the spelling is raised and zero elsewhere. -/
theorem marker_charges (sc : ElabScope) (f : String) (marker : f = "#sliceIndex" ∨ f = "#sliceAt") :
    (leading sc).w.call f = (if Raised sc f then 1 else 0) ∧
    (payment sc).w.call f = (if Raised sc f then 3 else 0) := by
  by_cases raised : Raised sc f
  · simpa only [if_pos raised] using EntryRank.raised_reserve raised
  · have baseLead : DecodeDeclaredSlice.leadV2 sc f = 0 := by
      rcases marker with rfl | rfl <;>
        exact (DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide))
    have basePaid : SlicePayment.sliced LoopPayment.hoistWeights.call f = 0 := by
      rcases marker with rfl | rfl <;> decide
    simp only [leading, payment, RaisedEntry.entry, DispatchReserve.scheme_call,
      DispatchReserve.charge, if_neg raised, baseLead, basePaid, and_self]

/-- At a successful descriptor whose index is the descriptor itself, equal marker
charges force a tie, even if the descriptor has nonzero charge. -/
theorem descriptor_self_tie (S : ElabScope → Scheme) (light : Light (S sc))
    (unary : (S sc).w.unary = 0)
    (descriptor : view = .call "#sliceDesc" [.name v.base, v.off, v.fin])
    (markers : (S sc).w.call "#sliceIndex" = (S sc).w.call "#sliceAt") :
    value S (request v view) sc = value S (parent view view) sc := by
  obtain ⟨src, dst⟩ := descriptor_values S light unary view descriptor
  rw [src, dst, markers]
  have viewCost : exprPotential (S sc).w view =
      (S sc).w.call "#sliceDesc" + max (exprPotential (S sc).w v.off) (exprPotential (S sc).w v.fin) := by
    rw [descriptor]
    simp only [exprPotential, exprPotentials, light.atom, Nat.max_zero, Nat.zero_max]
  rw [viewCost]
  omega

/-- With an empty function reader, the descriptor as its own index ties the two
landed schemes and raises the old level from 14 to 18. The opener succeeds with
an empty prelude, so the slice resume comparison includes this edge without a prelude guard. -/
theorem descriptor_obstruction (C : Contract) (R : RawExpr → RawExpr → Prop) :
    let sc : ElabScope := { funs := [] }
    let view := RawExpr.call "#sliceDesc" [.name "b", .num 0, .num 1]
    let v : SliceView := { base := "b", off := .num 0, fin := .num 1 }
    SliceRequest R (.call "#sliceAt" [view, view])
      (.index (.name v.base) (.call "#sliceIndex" [v.off, v.len, view, .field (.name v.base) "length"])) ∧
    value leading (request v view) sc = value leading (parent view view) sc ∧
    value payment (request v view) sc = value payment (parent view view) sc ∧
    CallTrailing.level C (CallTrailing.params sc) (parent view view) = 14 ∧
    CallTrailing.level C (CallTrailing.params sc) (request v view) = 18 := by
  let sc : ElabScope := { funs := [] }
  have hi : Raised sc "#sliceIndex" := (marker_raised sc).1.mpr rfl
  have ha : Raised sc "#sliceAt" := (marker_raised sc).2.mpr (.inl rfl)
  have iCharge := EntryRank.raised_reserve hi
  have aCharge := EntryRank.raised_reserve ha
  have count (f : String) (h : ¬ TryPushCodings.Written f) (n : Nat) :
      CallTrailing.count f n = n + 1 := if_neg h
  have iCount := count _ (RaisedEntry.unwritten (f := "#sliceIndex") rfl (by decide)) 4
  have aCount := count _ (RaisedEntry.unwritten (f := "#sliceAt") rfl (by decide)) 2
  have dCount := count _ (RaisedEntry.unwritten (f := "#sliceDesc") rfl (by decide)) 3
  refine ⟨.element _ (ElabCallHeight.inlineSliceOpen_desc "t" "b" (.num 0) (.num 1)),
    descriptor_self_tie leading (EntryRank.light sc).1 rfl rfl (iCharge.1.trans aCharge.1.symm),
    descriptor_self_tie payment (EntryRank.light sc).2 rfl rfl (iCharge.2.trans aCharge.2.symm), ?_, ?_⟩
  all_goals
    simp only [CallTrailing.level, CallTrailing.tally, CallTrailing.tallies, SliceView.len, sliceSub,
      List.length_cons, List.length_nil, Nat.reduceAdd, iCount, aCount, dCount]
    decide

/-- At the element request, the two landed components discharge their no-rise
obligations. These are the exact remaining conditions on the inserted rank. -/
theorem inserted_iff {D E q : Call → ElabScope → Nat} (ix : RawExpr)
    (openRun : inlineSliceOpen t view = .ok (v, pre)) :
    let i := request v ix
    let j := parent view ix
    let A := value leading
    let B := value payment
    Low (inserted D A E B q) i sc j sc ↔
      D i sc ≤ D j sc ∧ (D i sc = D j sc → A i sc = A j sc →
        E i sc ≤ E j sc ∧ (E i sc = E j sc → B i sc = B j sc → q i sc < q j sc)) := by
  have ⟨first, second⟩ := landed_stays (sc := sc) ix openRun
  dsimp only
  rw [RankInsert.inserted_lex, stays_nat_iff, stays_nat_iff, stays_nat_iff, stays_nat_iff]
  simp only [first, second, true_and]
  rfl

/-- Strict descent when the front and middle comparisons transfer and the
repaired last component preserves the landed strict hoist comparison on the four ties. -/
theorem inserted_of_transfer {D E q : Call → ElabScope → Nat} (ix : RawExpr)
    (openRun : inlineSliceOpen t view = .ok (v, pre)) :
    let i := request v ix
    let j := parent view ix
    D i sc ≤ D j sc →
    (D i sc = D j sc → value leading i sc = value leading j sc → E i sc ≤ E j sc) →
    (D i sc = D j sc → value leading i sc = value leading j sc →
      E i sc = E j sc → value payment i sc = value payment j sc →
      RankPotential.potential C i sc < RankPotential.potential C j sc → q i sc < q j sc) →
    Low (inserted D (value leading) E (value payment) q) i sc j sc :=
  fun front middle last => (inserted_iff ix openRun).mpr
    ⟨front, fun d a => ⟨middle d a, fun e b => last d a e b
      (SliceDecodeCosts.sliceAt_element ix openRun)⟩⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.values' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms values

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.raw_request_value' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_request_value

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.descriptor_values' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms descriptor_values

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.landed_stays' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_stays

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.pays_at_scheme' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pays_at_scheme

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.marker_raised' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms marker_raised

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.marker_charges' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms marker_charges

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.descriptor_self_tie' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms descriptor_self_tie

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.descriptor_obstruction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms descriptor_obstruction

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.inserted_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer.inserted_of_transfer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_of_transfer

end Solidity.ElabKnotLaws.RankClosed.SliceElementTransfer
