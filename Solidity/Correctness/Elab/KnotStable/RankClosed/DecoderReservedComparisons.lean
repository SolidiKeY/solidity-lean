import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LeadingCount
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# Local decoder comparisons with dispatch reserves

The public request descends using the refined potential. The generated copy and the
statements of the block and bytes routes have no reserved dispatch roots, even inside
loops. The copy descends under the output relation bounds. A positive decoder charge
pays for the bytes route and, subject to the conversion-name comparison, the block route.
The exact statement residual and the bytes-loop counterexample retain the original guard.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode CallEntry Correctness.Lowering.Total
open DispatchReserve (value scheme roots)
open LeadingCount (lead)
open LoopPaymentV2 (charges paymentV2 OutputsKeep)
open OutputCodings (count callWeights)
open StatementLexLift (rel_iff stays_nat_iff)
open DecodeLexLift (DecodeBounds Undeclared)
open RankPotential (Within)
open FreshCallValue (refined)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {e a : RawExpr} {s : RawStmt} {q : Call → ElabScope → Nat}
  {l p : ElabScope → String → Nat}

/-- The expression charges are landed. The dispatch head reserves are parameters. -/
abbrev leading (l : ElabScope → String → Nat) :=
  value (fun sc => scheme (lead sc) (l sc) .leading)

abbrev payment (p : ElabScope → String → Nat) :=
  value (fun sc => scheme charges (p sc) .payment)

abbrev rank (l p : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :=
  StatementLexLift.pair (StatementLexLift.pair (leading l) (payment p)) q

private theorem request_names (free : Undeclared sc "abi.decode") :
    lead sc abiDecodeName ≤ lead sc "abi.decode" := by
  have publicCoding : CallCodings.coding sc "abi.decode" = true := by
    simp only [CallCodings.coding, show CallCodings.coders.contains "abi.decode" = true from rfl,
      free, Bool.and_self]
  simp only [LeadingCount.lead, LeadingCount.counted, publicCoding,
    show LeadingCount.shares "abi.decode" = ["#sliceDecode"] from rfl,
    show LeadingCount.shares abiDecodeName = ["#sliceDecode"] from rfl,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
  cases CallCodings.coding sc abiDecodeName <;> cases CallCodings.coding sc "#sliceDecode" <;> decide

/-- Only the public name has to be undeclared. A declaration of either internal name is allowed. -/
theorem request_noRise (free : Undeclared sc "abi.decode") (h : DecodeRequest C e a) :
    leading l (.hoist a) sc ≤ leading l (.hoist e) sc := by
  obtain ⟨m, ha, he⟩ := DecodeCodings.request_charge h (callWeights (lead sc)) rfl
  change exprPotential (callWeights (lead sc)) a ≤ exprPotential (callWeights (lead sc)) e
  rw [ha, he]
  exact Nat.add_le_add_right (request_names free) m

/-- The payment does not rise, so the refined potential pays even when both preceding parts tie. -/
theorem request (free : Undeclared sc "abi.decode") (h : DecodeRequest C e a) :
    WellFoundedRelation.rel (rank l p (refined C) (.hoist a) sc)
      (rank l p (refined C) (.hoist e) sc) := by
  have paid : paymentV2 (.hoist a) sc ≤ paymentV2 (.hoist e) sc :=
    (DecodeCodings.request_payment h sc).mpr (by decide)
  exact rel_iff.mpr (.of_stays
    (LoopPaymentV2.middle_stays (stays_nat_iff.mpr (request_noRise free h)) (stays_nat_iff.mpr paid))
    (RefinedPotential.transfer_hoist (DecodeCodings.request_potential h sc)))

/-- Every statement of the decoded syntax has empty dispatch roots throughout its blocks. -/
theorem decoded_roots {V : RawExpr → Prop} (h : Decoded V s) :
    s.flatMapDeep roots = [] := by
  induction h with
  | loop _ _ ih =>
    rw [RawStmt.flatMapDeep_eq]
    simp only [roots, RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact List.flatMap_eq_nil_iff.mpr ih
  | _ => rw [RawStmt.flatMapDeep_eq] <;> rfl

variable [FreshNames]

/-- The copy has no nested statements. The block and bytes cases inherit `decoded_roots`. -/
theorem generated_roots (h : DecodeGenerated C R e s) : s.flatMapDeep roots = [] := by
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases h <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | decoded⟩ := DecodeCodings.generated_named h
  · rw [RawStmt.flatMapDeep_eq] <;> rfl
  · exact decoded_roots decoded

omit [FreshNames] in
private theorem weight_eq {S : DispatchReserve.Scheme} (h : s.flatMapDeep roots = []) :
    S.weight s = LoopCodings.peak (exprPotential S.w) s := by
  rw [DispatchReserve.Scheme.weight, h, LoopCodings.most, Nat.max_zero]

/-- Reserved and unreserved leading charges agree at each generated statement. -/
theorem generated_leading (h : DecodeGenerated C R e s) :
    leading l (.stmt s) sc = LeadingCount.leading (.stmt s) sc := by
  rw [leading, value, weight_eq (generated_roots h)]
  simp only [scheme, Nat.zero_mul, Nat.add_zero] <;> rfl

/-- Reserved and unreserved payments agree at each generated statement. -/
theorem generated_payment (h : DecodeGenerated C R e s) :
    payment p (.stmt s) sc = paymentV2 (.stmt s) sc := by
  rw [payment, value, weight_eq (generated_roots h)]
  simp only [scheme, Nat.one_mul] <;> rfl

/-- A copy pays for its initializer at each of the two charges by the output hypotheses.
The refined potential pays when both components tie. -/
theorem copy (keep : ∀ b b', R b b' → count (lead sc) b' ≤ count (lead sc) b)
    (keepPay : OutputsKeep R) (within : ∀ b b', R b b' → Within C b b')
    {b b' : RawExpr} (T : RawExpr) (i n : Nat) (x : String)
    (ordinary : AbiDecodeOrdinary b) (h : R b b') :
    WellFoundedRelation.rel (rank l p (refined C) (.stmt (.declMemory (.named "bytes") x (some b'))) sc)
      (rank l p (refined C) (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc) := by
  have g : DecodeGenerated C R _ _ := .copy T i n x ordinary h
  have leadingLow : leading l (.stmt (.declMemory (.named "bytes") x (some b'))) sc ≤
      leading l (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc := by
    rw [generated_leading g]
    change max (count (lead sc) b') 0 ≤ lead sc abiDecodeName +
      exprPotentials (callWeights (lead sc)) [b, T, .num i, .num n]
    rw [Nat.max_zero]
    exact Nat.le_trans (keep _ _ h) (Nat.le_trans (argument_le _ List.mem_cons_self) (Nat.le_add_left _ _))
  have paymentLow : payment p (.stmt (.declMemory (.named "bytes") x (some b'))) sc ≤
      paymentV2 (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc := by
    rw [generated_payment g]
    change max (SlicePayment.cost charges b') 0 + 0 ≤ charges abiDecodeName +
      exprPotentials (SlicePayment.withCalls charges) [b, T, .num i, .num n]
    rw [Nat.max_zero, Nat.add_zero]
    exact Nat.le_trans (keepPay _ _ h) (Nat.le_trans (argument_le _ List.mem_cons_self) (Nat.le_add_left _ _))
  refine rel_iff.mpr (.of_stays ?_
    (RefinedPotential.transfer_hoist (SliceDecodeCosts.decode_copy T i n x (within _ _ h))))
  rcases Nat.le_iff_lt_or_eq.mp paymentLow with paid | paid
  · exact .inl (rel_iff.mpr (.of_le leadingLow paid))
  rcases Nat.le_iff_lt_or_eq.mp leadingLow with low | eq
  · exact .inl (rel_iff.mpr (.first low))
  · exact .inr (Prod.ext eq paid)

/-- The strict leading comparison transfers at each generated statement. -/
theorem generated_leading_lt
    (names : ∀ f, SliceDecodeCosts.Converts C f → lead sc f < lead sc abiDecodeName)
    (keep : ∀ b b', R b b' → count (lead sc) b' ≤ count (lead sc) b)
    (h : DecodeGenerated C R e s) : leading l (.stmt s) sc < leading l (.hoist e) sc := by
  rw [generated_leading h]
  exact Nat.lt_of_le_of_lt (LeadingCount.peak_le_stmtCount (lead sc) s)
    (DecodeCodings.generated_lt names keep h)

omit [FreshNames] in
/-- The decoder charge is positive exactly when neither it nor its slice partner is declared. -/
theorem charged_iff :
    0 < lead sc abiDecodeName ↔ Undeclared sc abiDecodeName ∧ Undeclared sc "#sliceDecode" := by
  simp only [LeadingCount.lead, LeadingCount.counted,
    show LeadingCount.shares abiDecodeName = ["#sliceDecode"] from rfl, List.all_cons, List.all_nil,
    Bool.and_true, CallCodings.coding,
    show CallCodings.coders.contains abiDecodeName = true from rfl,
    show CallCodings.coders.contains "#sliceDecode" = true from rfl, Bool.true_and]
  unfold Undeclared
  cases sc.funs.all (·.1 != abiDecodeName) <;> cases sc.funs.all (·.1 != "#sliceDecode") <;> decide

omit [FreshNames] in
private theorem converts_lt (pos : 0 < lead sc abiDecodeName)
    (enums : ∀ f, (lookupBy f C.enums).isSome = true → lead sc f < lead sc abiDecodeName)
    {f : String} (h : SliceDecodeCosts.Converts C f) : lead sc f < lead sc abiDecodeName := by
  rcases h with rfl | narrow | bytes | enum
  · rw [LeadingCount.lead_other (f := "int256") (by decide)]
    exact pos
  · rw [LeadingCount.lead_silent sc _ (.inl ?_)]
    · exact pos
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp narrow
      unfold castTy?
      rw [ht]
      rfl
  · rw [LeadingCount.lead_silent sc _ (.inr (.inr bytes))]
    exact pos
  · exact enums _ enum

/-- With a positive internal charge, the primitive conversions are free. The block comparison
still needs the enum inequalities when the conversion name comes from the contract. -/
theorem generated_leading_lt_of_enums (pos : 0 < lead sc abiDecodeName)
    (enums : ∀ f, (lookupBy f C.enums).isSome = true → lead sc f < lead sc abiDecodeName)
    (keep : ∀ b b', R b b' → count (lead sc) b' ≤ count (lead sc) b)
    (h : DecodeGenerated C R e s) : leading l (.stmt s) sc < leading l (.hoist e) sc :=
  generated_leading_lt (fun _ => converts_lt pos enums) keep h

/-- The bytes route is independent of the contract's enums. Only positivity is needed. -/
theorem bytes_leading_lt (pos : 0 < lead sc abiDecodeName)
    {b : RawExpr} {ty : String} {i n : Nat} {d : ByteSrc}
    (o L x j : String) (input : DecodeInput b d) (dyn : dynBytesTy ty = true)
    (hs : s ∈ bytesBlock ty d (32 * i) n o L x j) :
    leading l (.stmt s) sc < leading l (.hoist (.call abiDecodeName [b, .name ty, .num i, .num n])) sc :=
  generated_leading_lt_of_enums (C := default) (R := fun _ _ => False) pos
    (fun _ he => nomatch he) (fun _ _ h => h.elim)
    (.bytes o L x j input dyn hs)

/-- At the original generated site, the reserved comparison is the same comparison
using the landed leading count and payment. -/
theorem statement_iff (h : DecodeGenerated C R e s) :
    WellFoundedRelation.rel (rank l p q (.stmt s) sc) (rank l p q (.hoist e) sc) ↔
      WellFoundedRelation.rel
        (StatementLexLift.pair (StatementLexLift.pair LeadingCount.leading paymentV2) q (.stmt s) sc)
        (StatementLexLift.pair (StatementLexLift.pair LeadingCount.leading paymentV2) q (.hoist e) sc) := by
  change WellFoundedRelation.rel
    ((leading l (.stmt s) sc, payment p (.stmt s) sc), q (.stmt s) sc)
    ((LeadingCount.leading (.hoist e) sc, paymentV2 (.hoist e) sc), q (.hoist e) sc) ↔ _
  rw [generated_leading h, generated_payment h]

/-- After a strict leading drop is ruled out, this is the exact comparison left at the
generated statement, under the original guard. -/
def StatementResidual (C : Contract) (R : RawExpr → RawExpr → Prop)
    (q : Call → ElabScope → Nat) : Prop :=
  ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
    ¬ LeadingCount.leading (.stmt s) sc < LeadingCount.leading (.hoist e) sc →
    LeadingCount.leading (.stmt s) sc = LeadingCount.leading (.hoist e) sc ∧
      (paymentV2 (.stmt s) sc < paymentV2 (.hoist e) sc ∨
        paymentV2 (.stmt s) sc = paymentV2 (.hoist e) sc ∧ q (.stmt s) sc < q (.hoist e) sc)

/-- The conditions at one generated statement, in lexicographic order. -/
theorem statement_cases (h : DecodeGenerated C R e s) :
    WellFoundedRelation.rel (rank l p q (.stmt s) sc) (rank l p q (.hoist e) sc) ↔
      LeadingCount.leading (.stmt s) sc < LeadingCount.leading (.hoist e) sc ∨
        LeadingCount.leading (.stmt s) sc = LeadingCount.leading (.hoist e) sc ∧
          (paymentV2 (.stmt s) sc < paymentV2 (.hoist e) sc ∨
            paymentV2 (.stmt s) sc = paymentV2 (.hoist e) sc ∧ q (.stmt s) sc < q (.hoist e) sc) := by
  rw [statement_iff h, rel_iff, StatementLexLift.Falls, rel_iff, StatementLexLift.Falls]
  simp only [StatementLexLift.pair, Prod.mk.injEq]
  exact ⟨fun
    | .inl (.inl h) => .inl h
    | .inl (.inr ⟨eq, low⟩) => .inr ⟨eq, .inl low⟩
    | .inr ⟨⟨eq, paid⟩, low⟩ => .inr ⟨eq, .inr ⟨paid, low⟩⟩,
    fun
    | .inl h => .inl (.inl h)
    | .inr ⟨eq, .inl low⟩ => .inl (.inr ⟨eq, low⟩)
    | .inr ⟨eq, .inr ⟨paid, low⟩⟩ => .inr ⟨⟨eq, paid⟩, low⟩⟩

/-- The guarded decoder bounds at the reserved rank are equivalent to the local residual. -/
theorem bounds_iff :
    DecodeBounds C R (rank l p (refined C)) ↔ StatementResidual C R (refined C) := by
  refine ⟨fun h sc e s free g nodrop => ?_, fun h => ⟨fun _ _ _ => request, ?_⟩⟩
  · exact ((statement_cases g).mp (h.statement sc e s free g)).resolve_left nodrop
  · intro sc e s free g
    apply (statement_cases g).mpr
    by_cases low : LeadingCount.leading (.stmt s) sc < LeadingCount.leading (.hoist e) sc
    · exact .inl low
    · exact .inr (h sc e s free g low)

private def bytesLoop : RawStmt :=
  .whileLoop {} (.binop .lt (.name "j") (.name "L"))
    [.assign (.index (.name "x") (.name "j"))
       (abiByte ("b" : ByteSrc) (.binop .add ((RawExpr.name "o").addN 32) (.name "j"))),
     .assign (.name "j") (.binop .add (.name "j") (.num 1))]

private def bytesCall : RawExpr :=
  .call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1]

/-- A declared slice partner frees the internal decoder's leading charge. The generated
bytes loop ties that count and increases the payment from zero to one. -/
theorem bytes_loop_counterexample :
    ∃ sc e s, Undeclared sc abiDecodeName ∧ DecodeGenerated C R e s ∧
      leading l (.stmt s) sc = leading l (.hoist e) sc ∧
      payment p (.hoist e) sc < payment p (.stmt s) sc ∧
      ¬ WellFoundedRelation.rel (rank l p q (.stmt s) sc) (rank l p q (.hoist e) sc) := by
  let sc := LeadingCount.declares "#sliceDecode"
  have g : DecodeGenerated C R bytesCall bytesLoop := by
    apply DecodeGenerated.bytes "o" "L" "x" "j" (.memory "b" (by intro base o L h; cases h)) rfl
    unfold bytesBlock
    repeat' apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have first : LeadingCount.leading (.stmt bytesLoop) sc =
      LeadingCount.leading (.hoist bytesCall) sc := rfl
  have parentPayment : paymentV2 (.hoist bytesCall) sc = 0 := rfl
  have loopPayment : paymentV2 (.stmt bytesLoop) sc = 1 := rfl
  have middle : paymentV2 (.hoist bytesCall) sc < paymentV2 (.stmt bytesLoop) sc := by
    rw [parentPayment, loopPayment]
    exact Nat.zero_lt_succ 0
  refine ⟨sc, bytesCall, bytesLoop, rfl, g, ?_, ?_, ?_⟩
  · rw [generated_leading g]
    exact first
  · rw [generated_payment g]
    exact middle
  · intro low
    rcases (statement_cases g).mp low with drop | ⟨_, paid | ⟨eq, _⟩⟩
    · exact Nat.ne_of_lt drop first
    · exact Nat.lt_asymm middle paid
    · exact Nat.ne_of_lt middle eq.symm

/-- Under the existing guard, the full comparison fails independently of dispatch head charges
and of the final component of the rank. -/
theorem not_decodeBounds : ¬ DecodeBounds C R (rank l p q) := by
  intro bounds
  obtain ⟨sc, e, s, free, g, _, _, fail⟩ :=
    bytes_loop_counterexample (C := C) (R := R) (l := l) (p := p) (q := q)
  exact fail (bounds.statement sc e s free g)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.generated_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.generated_leading_lt_of_enums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_leading_lt_of_enums
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.bytes_leading_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytes_leading_lt
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons.not_decodeBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_decodeBounds

end Solidity.ElabKnotLaws.RankClosed.DecoderReservedComparisons
