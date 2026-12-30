import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinLoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryAssembly

/-!
# Scoped member statements at the reserved rank

`generated_roots` computes the deep dispatch roots of the generated statements.
`statement` uses that computation to transfer the scoped leading bound and the
loop payment bound. Item (2) of `et3r-rank-open-discharge` supplies the three
consequences of its output relation and combines the statement with the requests.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedReserve
open Semantics ElabV2 ElabV3 ElabAgree HoistBuiltinDecreases
open DispatchReserve (charge roots value leading payment)
open FreshCallValue (refined)
open LoopCodings (peak most)
open OutputCodings (count callWeights)
open ScopedEntryRoute (ScopedGenerated)
open SlicePayment (cost sliced)
open StatementLexLift (pair)
open LoopPayment (hoistWeights)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {e : RawExpr} {s : RawStmt}

/-- The deep dispatch-root list is empty for each generated member statement. -/
theorem generated_roots (h : Generated R e s) : s.flatMapDeep roots = [] := by
  cases h with
  | power _ _ body hs =>
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    all_goals simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  | conditional _ body hs =>
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl) | subst hs
    all_goals simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  | array hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨_, _⟩, _, rfl⟩
    all_goals simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, List.flatMap_nil,
      List.append_nil]
  | bytes _ hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨_, _⟩, _, rfl⟩
    all_goals simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, List.flatMap_nil,
      List.append_nil]
  | shortRight => simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  | shortLeft | assign | opAssign | hashBytes | recoverBytes | hashWord =>
    simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, List.flatMap_nil, List.append_nil]

private noncomputable abbrev leadingCharge (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (LeadingCount.lead sc)

private noncomputable abbrev paymentCharge : String → Nat :=
  charge (· = callValueName) 3 (sliced hoistWeights.call)

private theorem leading_conditions :
    ScopedEntryAssembly.Conditions (fun sc => count (leadingCharge sc)) where
  part sc := (StatementCodings.count_conditions (leadingCharge sc)).part
  quiet sc e structural parts := by
    have passes := (DispatchReserve.reserved_passes
      (fun f h eq => DispatchReserve.callable_written f h (.inl eq)) sc).2
    have plain : TryPushCodings.plain e = true := by cases e <;> exact structural
    exact Nat.le_zero.mp (passes.node_le plain fun a ha => Nat.le_of_eq (parts a ha))
  bytes sc bs := by
    have low := bytesLit_potential_le (callWeights (leadingCharge sc)) bs
    simp only [callWeights] at low
    change count (leadingCharge sc) (.bytesLit bs) = 0
    have free : LeadingCount.lead sc bytesLitName = 0 := LeadingCount.lead_other (by decide)
    exact Nat.le_zero.mp (Nat.le_trans low (by
      simp only [leadingCharge, charge, if_neg (by decide : bytesLitName ≠ callValueName),
        free, Nat.zero_le, Nat.add_zero]))
  cast sc n a _ zero := by
    have passes := (DispatchReserve.reserved_passes
      (fun f h eq => DispatchReserve.callable_written f h (.inl eq)) sc).2
    have low := passes.written (tyName .uint (8 * n)) [a] (.type .uint (8 * n))
    exact Nat.le_zero.mp (Nat.le_trans low (by simp only [most, zero, Nat.max_self, Nat.zero_le]))
  named sc f gs ns args distinct :=
    (StatementCodings.count_conditions (leadingCharge sc)).named gs f ns args distinct
  recover sc args free := by
    simpa only [count, exprPotential, callWeights, charge,
      if_neg (by decide : "abi.encode" ≠ callValueName),
      if_neg (by decide : "ecrecover" ≠ callValueName)] using
      Nat.add_le_add_right (LeadingCount.recover free) (exprPotentials (callWeights (leadingCharge sc)) args)
  slot sc a free := by
    have low := LeadingCount.slot free
    simp only [erc7201Synth, count, exprPotential, callWeights, exprPotentials, charge,
      if_neg (by decide : "uint256" ≠ callValueName),
      if_neg (by decide : "keccak256" ≠ callValueName),
      if_neg (by decide : "abi.encode" ≠ callValueName),
      if_neg (by decide : "erc7201" ≠ callValueName), Nat.max_zero]
    omega

private theorem leading_statement (h : Generated R e s) :
    value leading (.stmt s) sc ≤ peak (count (leadingCharge sc)) s := by
  apply DispatchReserve.statement_le_iff.mpr
  simp only [generated_roots h, leading, DispatchReserve.held, DispatchReserve.scheme, most,
    Nat.zero_mul, Nat.add_zero, Nat.zero_le, and_true]
  exact Nat.le_refl _

private theorem payment_recover : paymentCharge "abi.encode" ≤ paymentCharge "ecrecover" := by
  simpa only [paymentCharge, charge, if_neg (by decide : "abi.encode" ≠ callValueName),
    if_neg (by decide : "ecrecover" ≠ callValueName)] using
    BuiltinLoopPaymentCharges.charges_sliced.recover

private theorem payment_statement
    (outputs : ∀ e a, R e a → value payment (.hoist a) sc ≤ value payment (.hoist e) sc)
    (h : Generated R e s) : value payment (.stmt s) sc ≤ value payment (.hoist e) sc := by
  rw [(DispatchReserve.general (r := 3) (sliced hoistWeights.call) (.stmt s) sc).2
    (.inr ⟨s, rfl, generated_roots h⟩)]
  exact BuiltinLoopPaymentCharges.generated_cost
    (by simpa only [paymentCharge, charge, if_neg (by decide : bytesLitName ≠ callValueName)]
      using BuiltinLoopPaymentCharges.charges_sliced.bytes)
    payment_recover outputs h

/-- The statement field of the scoped member bounds at the reserved rank, with the
output-relation consequences supplied at the reader that requests the statement. -/
theorem statement
    (within : ∀ e a, R e a → RankPotential.Within C e a)
    (leadingOutputs : ∀ sc e a, R e a → value leading (.hoist a) sc ≤ value leading (.hoist e) sc)
    (paymentOutputs : ∀ sc e a, R e a → value payment (.hoist a) sc ≤ value payment (.hoist e) sc)
    (h : ScopedGenerated R sc e s) :
    WellFoundedRelation.rel (pair (pair (value leading) (value payment)) (refined C) (.stmt s) sc)
      (pair (pair (value leading) (value payment)) (refined C) (.hoist e) sc) := by
  have bounds := RefinedPotential.refined_bounds C
  have requestPay (sc : ElabScope) (e a : RawExpr) (h : MemberRequest C e a) :
      ScopedEntryAssembly.PaymentAt (value leading) (value payment) (refined C) sc
        (.hoist e) (.hoist a) :=
    fun _ => ⟨BuiltinLoopPaymentCharges.member_request payment_recover h, fun _ =>
      bounds.request _ _ _ h⟩
  exact (ScopedEntryAssembly.member_scoped leading_conditions leadingOutputs (fun _ _ => rfl)
    (fun _ _ _ h => leading_statement h.2)
    { operand := fun sc e a h => requestPay sc e a (.operand h)
      named := fun sc f ns args => requestPay sc _ _ (.named f ns args)
      recover := fun sc args _ => requestPay sc _ _ (.ecrecover args)
      statement := fun sc e s h _ => ⟨payment_statement (paymentOutputs sc) h.2, fun _ =>
        bounds.statement sc e s (RankPotential.LexLift.generated_mono within e s h.2)⟩ }).statement
    sc e s h

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedReserve.generated_roots' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedReserve.statement' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement

end Solidity.ElabKnotLaws.RankClosed.ScopedGeneratedReserve
