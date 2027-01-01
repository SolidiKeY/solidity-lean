import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeScopedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthHoist
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEncodeDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# The public decoder request at the repaired rank

The public guard and the single-type check come from the request used by
`DecodeScopedRoute.decode_route`. The two operands and the reader are shared.
`request_iff` gives the exact remaining comparisons after transferring the old drop.
`last_rises` identifies the obstruction when the replacement is `CallTrailing.last`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode
open DecodeLexLift (Undeclared)
open DispatchReserve (Part Scheme scheme value)
open EntryEncodeDecode (Names Counts lead pay)
open EntryEnumNames (spread wide wides)
open StatementLexLift (Stays stays_nat_iff)
open TailLexLift renaming pair → lex

variable {C : Contract} {sc : ElabScope} {e a : RawExpr}
  {K : ElabScope → String → Prop} {u d w hD hA hB : ElabScope → String → Nat}
  {q : Call → ElabScope → Nat}

/-- At the opened-slice charge `nesting`, both decoder heads are free. -/
theorem nesting_eq (r : DecodeRequest C e a) :
    EntryRawPrelude.depth (fun _ => EntryRawPrelude.nesting) hD (.hoist a) sc =
      EntryRawPrelude.depth (fun _ => EntryRawPrelude.nesting) hD (.hoist e) sc := by
  obtain ⟨m, ha, he⟩ := DecodeCodings.request_charge r
    (scheme EntryRawPrelude.nesting (hD sc) .leading).w rfl
  simp only [EntryRawPrelude.depth, value, ha, he] <;> rfl

private theorem paid_decoder_one {f : String} (decoder : f ∈ ["abi.decode", abiDecodeName])
    (free : Undeclared sc f) : EntryDepthHoist.paid sc f = 1 :=
  EntryDepthHoist.paid_dispatch (.inr free) (not_or.mpr
    ⟨fun h => TryPushCodings.written_free h ((by decide : ∀ f ∈ ["abi.decode", abiDecodeName],
      f ∈ OutputCodings.coders) f decoder),
      (by decide : ∀ f ∈ ["abi.decode", abiDecodeName], f ∉ EntryDepthHoist.sliceFree) f decoder⟩)

/-- The landed opening charge does not rise, including in a reader declaring the internal name. -/
theorem paid_opened_le (free : Undeclared sc "abi.decode") (r : DecodeRequest C e a) :
    EntryRawPrelude.depth EntryDepthHoist.paid hD (.hoist a) sc ≤
      EntryRawPrelude.depth EntryDepthHoist.paid hD (.hoist e) sc := by
  apply (BuiltinDecodeClosed.request_value (DispatchReserve.scheme_light ..) r).2
  change EntryDepthHoist.paid sc abiDecodeName ≤ EntryDepthHoist.paid sc "abi.decode"
  rw [paid_decoder_one (by simp) free]
  exact EntryDepthHoist.paid_low _ _

private theorem spread_formula (r : DecodeRequest C e a) :
    ∃ m, spread w (.hoist a) sc = w sc abiDecodeName + m ∧
      spread w (.hoist e) sc = w sc "abi.decode" + m := by
  cases r with
  | internal b T =>
    refine ⟨max (wide (w sc) b) (wide (w sc) T), ?_, ?_⟩ <;>
      simp [spread, DispatchReserve.charged, LoopCodings.most, wide, wides, Nat.add_comm]

/-- Both heads count toward spread. The added literals contribute zero. -/
theorem spread_le_iff (r : DecodeRequest C e a) :
    spread w (.hoist a) sc ≤ spread w (.hoist e) sc ↔ w sc abiDecodeName ≤ w sc "abi.decode" := by
  obtain ⟨m, ha, he⟩ := spread_formula (w := w) (sc := sc) r
  simp only [ha, he, Nat.add_le_add_iff_right]

open EntryLastComponent (depth depths toll sup_zero) in
/-- The decoder heads are neutral at the syntactic level, and the literals have depth zero. -/
theorem level_eq (r : DecodeRequest C e a) :
    EntryLastComponent.level (.hoist a) = EntryLastComponent.level (.hoist e) := by
  cases r with
  | internal b T =>
    have innerCount : EntryLastComponent.counted abiDecodeName = false := by
      unfold EntryLastComponent.counted bytesTy?
      rw [HoistConditional.prefix_first_ne_export abiDecodeName "bytes" (by decide) (by decide)]
      have noPrefix : abiDecodeName.startsWith "#bytesPrefix" = false :=
        (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "#abiDecode".data "#bytesPrefix").trans
          (by decide)
      rw [noPrefix]
      decide
    have outerCount : EntryLastComponent.counted "abi.decode" = false := by
      unfold EntryLastComponent.counted bytesTy?
      rw [HoistConditional.prefix_first_ne_export "abi.decode" "bytes" (by decide) (by decide),
        HoistConditional.prefix_first_ne_export "abi.decode" "#bytesPrefix" (by decide) (by decide)]
      decide
    have inner (p : Nat × Nat) : toll abiDecodeName p = p := by
      unfold toll
      rw [innerCount, show EntryLastComponent.encoder abiDecodeName = false by decide]
      rfl
    have outer (p : Nat × Nat) : toll "abi.decode" p = p := by
      unfold toll
      rw [outerCount, show EntryLastComponent.encoder "abi.decode" = false by decide]
      rfl
    simp only [EntryLastComponent.level, depth, depths, inner, outer, sup_zero]

/-- Plain coding charges tie in the undeclared reader and drop in the reader declaring `#abiDecode`. -/
theorem codings_by_declaration (free : Undeclared sc "abi.decode") (r : DecodeRequest C e a) :
    (Undeclared sc abiDecodeName → OutputCodings.codings sc a = OutputCodings.codings sc e) ∧
    (¬ Undeclared sc abiDecodeName → OutputCodings.codings sc a < OutputCodings.codings sc e) := by
  obtain ⟨same, low⟩ := DecodeCodings.request_codings r free
  exact ⟨same, fun declared => low ((Bool.not_eq_true _).mp declared)⟩

/-- The two extra arguments increase the arity charge at either declaration status. -/
theorem trailing_level (r : DecodeRequest C e a) (M : Nat) :
    CallTrailing.level C M (.hoist a) = CallTrailing.level C M (.hoist e) + 4 := by
  have inner : ¬ TryPushCodings.Written abiDecodeName :=
    fun h => TryPushCodings.written_free h (by decide)
  have outer : ¬ TryPushCodings.Written "abi.decode" :=
    fun h => TryPushCodings.written_free h (by decide)
  cases r
  simp only [CallTrailing.level, CallTrailing.tally, CallTrailing.tallies, CallTrailing.count,
    if_neg inner, if_neg outer, List.length_cons, List.length_nil, Nat.max_zero]
  omega

open RankPotential in
private theorem refined_bound (r : DecodeRequest C e a) :
    FreshCallValue.refined C (.hoist e) sc ≤ 2 * FreshCallValue.refined C (.hoist a) sc := by
  cases r with
  | internal b T =>
    simp only [FreshCallValue.refined, show abiDecodeName ≠ callValueName by decide,
      show "abi.decode" ≠ callValueName by decide, false_and, if_false]
    rw [SliceDecodeCosts.internal_cost, SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide)]
    simp only [weights, Nat.max_zero]
    omega

open CallTrailing FreshCallValue RankPotential in
/-- A following base cannot compensate for the additional levels of the internal decoder. -/
theorem last_rises {t : Call → ElabScope → Nat} (base : Follows C t)
    (r : DecodeRequest C e a) :
    last C t (.hoist e) sc < last C t (.hoist a) sc := by
  let k := CallTrailing.level C (params sc) (.hoist e)
  let n := refined C (.hoist a) sc
  let m := refined C (.hoist e) sc
  let g := grown C (k + 3) n
  have bound : m ≤ g := by
    have hm : m ≤ 2 * n := refined_bound r
    have hg : 2112 * (n + 18) ≤ g := by
      dsimp only [g, grown]
      rw [← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by omega))
    omega
  have payment := charge_mono base (show k ≤ k + 3 by omega) bound
  have tower_refined (j : Nat) : refined C (.hoist (tower j)) { funs := [] } = 4 * (j + 1) := by
    have hw : weight C (tower j) = j + 1 := by
      induction j <;> simp only [tower, Nat.repeat, weight] at * <;> omega
    cases j <;> simp only [refined, tower, Nat.repeat, hoistCost] at hw ⊢ <;> omega
  have more := base (.hoist e) (.hoist (tower g)) sc { funs := [] } (by
    rw [tower_refined]
    change m < _
    omega)
  have lev : CallTrailing.level C (params sc) (.hoist a) = k + 3 + 1 := trailing_level r _
  unfold last
  rw [lev]
  change t (.hoist e) sc + CallTrailing.charge C t k m <
    t (.hoist a) sc + (t (.hoist (tower g)) { funs := [] } + CallTrailing.charge C t (k + 3) g)
  omega

/-- The opening component precedes the repaired components, syntactic level, and replacement last
component. -/
noncomputable abbrev rank (K : ElabScope → String → Prop) (u d w hD hA hB : ElabScope → String → Nat)
    (q : Call → ElabScope → Nat) :=
  EntryRawPrelude.ahead (EntryRawPrelude.depth d hD) (EntryLastComponent.closing
    (lex (lex (value fun sc => scheme (lead K u sc) (hA sc) .leading) (spread w))
      (value fun sc => scheme (pay K sc) (hB sc) .payment)) q)

private theorem closing_iff {D A E B : Call → ElabScope → Nat} (r : DecodeRequest C e a) :
    RankInsert.Low (EntryRawPrelude.ahead D (EntryLastComponent.closing (lex (lex A E) B) q))
      (.hoist a) sc (.hoist e) sc ↔
    RankInsert.Low (RankInsert.inserted D A E B q) (.hoist a) sc (.hoist e) sc := by
  let L : Call → ElabScope → Nat × Nat := fun i _ => EntryLastComponent.level i
  have same : L (.hoist a) sc = L (.hoist e) sc := level_eq r
  have stay : Stays L (.hoist a) sc (L (.hoist e) sc) := .inr same
  change RankInsert.Low (lex D (lex (lex (lex (lex A E) B) L) q)) _ _ _ _ ↔
    RankInsert.Low (lex D (lex (lex (lex A E) B) q)) _ _ _ _
  simp only [RankInsert.pair_iff (A := D), RankInsert.pair_iff (B := q),
    RankInsert.pair_stays_iff, Prod.mk.injEq, same, stay, implies_true, and_true]

/-- The exact transfer of the public request. The replacement last component is needed only
on the four earlier ties. The reader may declare the internal name. -/
theorem request_iff (N : Names K) (U : Counts u)
    (free : Undeclared sc "abi.decode") (r : DecodeRequest C e a) :
    RankInsert.Low (rank K u d w hD hA hB q) (.hoist a) sc (.hoist e) sc ↔
      d sc abiDecodeName ≤ d sc "abi.decode" ∧
      (d sc abiDecodeName = d sc "abi.decode" → lead K u sc abiDecodeName = lead K u sc "abi.decode" →
        w sc abiDecodeName ≤ w sc "abi.decode" ∧
        (w sc abiDecodeName = w sc "abi.decode" → pay K sc abiDecodeName = pay K sc "abi.decode" →
          q (.hoist a) sc < q (.hoist e) sc)) := by
  have old := EntryEncodeDecode.entry_request (h := hA) (h' := hB) N U free r
  rw [rank, closing_iff r, RankInsert.inserted_iff old, stays_nat_iff, stays_nat_iff, spread_le_iff r]
  obtain ⟨mD, aD, eD⟩ := DecodeCodings.request_charge r (scheme (d sc) (hD sc) .leading).w rfl
  obtain ⟨mA, aA, eA⟩ := DecodeCodings.request_charge r (scheme (lead K u sc) (hA sc) .leading).w rfl
  obtain ⟨mB, aB, eB⟩ := DecodeCodings.request_charge r (scheme (pay K sc) (hB sc) .payment).w rfl
  obtain ⟨mE, aE, eE⟩ := spread_formula (w := w) (sc := sc) r
  change (_ ∧ (_ → _ → _ ∧ (_ → _ → q (.hoist a) sc < q (.hoist e) sc))) ↔ _
  simp only [EntryRawPrelude.depth, value, aD, eD, aA, eA, aE, eE, aB, eB,
    Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
  rfl

/-- The comparison in the form of `DecodeBounds.request`. The hypotheses compare the opened-slice
and spread charges and ask for the replacement last drop on ties. -/
theorem request (N : Names K) (U : Counts u)
    (opened : ∀ sc, Undeclared sc "abi.decode" → d sc abiDecodeName ≤ d sc "abi.decode")
    (wide : ∀ sc, Undeclared sc "abi.decode" →
      d sc abiDecodeName = d sc "abi.decode" → lead K u sc abiDecodeName = lead K u sc "abi.decode" →
        w sc abiDecodeName ≤ w sc "abi.decode")
    (last_of_ties : ∀ sc e a, Undeclared sc "abi.decode" → DecodeRequest C e a →
      d sc abiDecodeName = d sc "abi.decode" → lead K u sc abiDecodeName = lead K u sc "abi.decode" →
      w sc abiDecodeName = w sc "abi.decode" → pay K sc abiDecodeName = pay K sc "abi.decode" →
        q (.hoist a) sc < q (.hoist e) sc) :
    ∀ sc e a, Undeclared sc "abi.decode" → DecodeRequest C e a →
      RankInsert.Low (rank K u d w hD hA hB q) (.hoist a) sc (.hoist e) sc :=
  fun sc e a free r => (request_iff N U free r).2
    ⟨opened sc free, fun dEq aEq => ⟨wide sc free dEq aEq, fun wEq pEq =>
      last_of_ties sc e a free r dEq aEq wEq pEq⟩⟩

/-- At the call trailing charge, the residual after the first two bounds is that the
four earlier charges cannot all tie. -/
theorem callTrailing_request_iff {t : Call → ElabScope → Nat} (base : CallTrailing.Follows C t)
    (N : Names K) (U : Counts u) (free : Undeclared sc "abi.decode") (r : DecodeRequest C e a) :
    RankInsert.Low (rank K u d w hD hA hB (CallTrailing.last C t)) (.hoist a) sc (.hoist e) sc ↔
      d sc abiDecodeName ≤ d sc "abi.decode" ∧
      (d sc abiDecodeName = d sc "abi.decode" → lead K u sc abiDecodeName = lead K u sc "abi.decode" →
        w sc abiDecodeName ≤ w sc "abi.decode" ∧
        (w sc abiDecodeName = w sc "abi.decode" → pay K sc abiDecodeName ≠ pay K sc "abi.decode")) := by
  rw [request_iff N U free r]
  simp only [Nat.not_lt.mpr (Nat.le_of_lt (last_rises base r))]

/-- The landed spread charge does not rise, including in a reader declaring the internal name. -/
theorem reserved_spread_le (free : Undeclared sc "abi.decode") (r : DecodeRequest C e a) :
    spread DecodeDeclaredSlice.reservedV2 (.hoist a) sc ≤
      spread DecodeDeclaredSlice.reservedV2 (.hoist e) sc := by
  apply (spread_le_iff r).2
  rw [EntryEnumNames.charged_one (f := "abi.decode") (by decide) free]
  exact EntryEnumNames.reservedV2_le_one _ _

/-- With both names undeclared, the landed charges can all tie. In the empty reader,
`abi.decode(b, uint256)` is a counterexample to using the call trailing charge on this tie. -/
theorem landed_counterexample (hD hA hB : ElabScope → String → Nat) :
    let C : Contract := { vars := [] }
    let sc : ElabScope := { funs := [] }
    let b := RawExpr.name "b"
    let T := RawExpr.name "uint256"
    ¬ RankInsert.Low
      (rank RaisedEntry.Raised DecodeDeclaredSlice.leadV2 EntryDepthHoist.paid
        DecodeDeclaredSlice.reservedV2 hD hA hB (CallTrailing.last C (ReasonTrailing.trailing C)))
      (.hoist (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)])) sc
      (.hoist (.call "abi.decode" [b, T])) sc := by
  dsimp only
  intro low
  let sc : ElabScope := { funs := [] }
  have outer : Undeclared sc "abi.decode" := rfl
  have inner : Undeclared sc abiDecodeName := rfl
  let N := EntryEncodeDecode.raised_names
  have raisedOuter := N.decode sc outer
  have raisedInner := N.internal sc inner
  have leadTie : lead RaisedEntry.Raised DecodeDeclaredSlice.leadV2 sc abiDecodeName =
      lead RaisedEntry.Raised DecodeDeclaredSlice.leadV2 sc "abi.decode" := by
    simp only [lead, DispatchReserve.charge, if_pos raisedInner, if_pos raisedOuter] <;> rfl
  have spreadTie : DecodeDeclaredSlice.reservedV2 sc abiDecodeName =
      DecodeDeclaredSlice.reservedV2 sc "abi.decode" := by
    rw [EntryEnumNames.charged_one (by decide) inner, EntryEnumNames.charged_one (by decide) outer]
  have payTie : pay RaisedEntry.Raised sc abiDecodeName = pay RaisedEntry.Raised sc "abi.decode" := by
    simp only [pay, DispatchReserve.charge, if_pos raisedInner, if_pos raisedOuter] <;> rfl
  have bounds := (callTrailing_request_iff (fun _ _ _ _ => ReasonTrailing.of_refined)
    N EntryEncodeDecode.leadV2_counts outer (.internal (.name "b") (.name "uint256") rfl)).1 low
  have openedTie : EntryDepthHoist.paid sc abiDecodeName = EntryDepthHoist.paid sc "abi.decode" := by
    rw [paid_decoder_one (by simp) inner, paid_decoder_one (by simp) outer]
  exact (bounds.2 openedTie leadTie).2 spreadTie payTie

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.nesting_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nesting_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.paid_opened_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paid_opened_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.spread_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_le_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.level_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms level_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.codings_by_declaration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_by_declaration
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.trailing_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.last_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.request_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.callTrailing_request_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callTrailing_request_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.reserved_spread_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_spread_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest.landed_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_counterexample

end Solidity.ElabKnotLaws.RankClosed.DecoderPublicRequest
