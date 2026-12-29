import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinLoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute

/-!
# Scoped requests at the reserved rank

`member_request` handles operands, named constructions, and the scoped encoding
request of `ecrecover`. `early_request` handles the scoped masking expression of
`erc7201` and the word conversion of a byte prefix at every permitted width.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedReservedRequests
open Semantics ElabV2 ElabV3 ElabAgree HoistBuiltinDecreases
open DispatchReserve (charge value leading payment)
open FreshCallValue (refined)
open ScopedEntryRoute (ScopedRequest Undeclared)
open StatementLexLift (pair rel_iff Falls)

variable {C : Contract} {sc : ElabScope} {e a : RawExpr}

private noncomputable abbrev leadingCharge (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (LeadingCount.lead sc)

private noncomputable abbrev paymentCharge : String → Nat :=
  charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)

private theorem charge_other {u : String → Nat} {r : Nat} {f : String} (h : f ≠ callValueName) :
    charge (· = callValueName) r u f = u f := by
  simp only [charge, h, if_false]

private theorem cast_other (n : Nat) : tyName .uint (8 * n) ≠ callValueName :=
  fun eq => DispatchReserve.callable_written _ (.type _ _) (.inl eq)

private theorem payment_charges : BuiltinCodings.Charges paymentCharge where
  bytes := (charge_other (by decide)).trans BuiltinLoopPaymentCharges.charges_sliced.bytes
  cast n hn := (charge_other (cast_other n)).trans
    (BuiltinLoopPaymentCharges.charges_sliced.cast n hn)
  recover := by
    simpa only [paymentCharge, charge_other (f := "abi.encode") (by decide),
      charge_other (f := "ecrecover") (by decide)] using BuiltinLoopPaymentCharges.charges_sliced.recover
  slot := by
    simpa only [paymentCharge, charge_other (f := "uint256") (by decide),
      charge_other (f := "keccak256") (by decide), charge_other (f := "abi.encode") (by decide),
      charge_other (f := "erc7201") (by decide)] using BuiltinLoopPaymentCharges.charges_sliced.slot

private theorem member_leading (h : ScopedRequest C sc e a) :
    value leading (.hoist a) sc ≤ value leading (.hoist e) sc := by
  change OutputCodings.count (leadingCharge sc) a ≤ OutputCodings.count (leadingCharge sc) e
  cases h with
  | operand hm => exact part_potential_le _ _ _ (BuiltinCodings.operand_part hm)
  | named f ns args =>
    have selected := named_selection_potential (OutputCodings.callWeights (leadingCharge sc))
      ((C.structFields f).map (·.1)) ns args
    simpa only [namedCall, exprPotential, OutputCodings.callWeights, Nat.zero_add, Nat.zero_max]
      using Nat.add_le_add_left selected (leadingCharge sc f)
  | ecrecover args free =>
    have paid : leadingCharge sc "abi.encode" ≤ leadingCharge sc "ecrecover" := by
      simpa only [leadingCharge, charge_other (f := "abi.encode") (by decide),
        charge_other (f := "ecrecover") (by decide)] using LeadingCount.recover free
    exact Nat.add_le_add_right paid _

private theorem early_leading (free : Undeclared (fun _ => true) sc e) (h : EarlyRequest e a) :
    value leading (.hoist a) sc ≤ value leading (.hoist e) sc := by
  change OutputCodings.count (leadingCharge sc) a ≤ OutputCodings.count (leadingCharge sc) e
  cases h with
  | erc7201 arg =>
    have paid : 2 * leadingCharge sc "uint256" + 2 * leadingCharge sc "keccak256" +
        leadingCharge sc "abi.encode" ≤ leadingCharge sc "erc7201" := by
      simpa only [leadingCharge, charge_other (f := "uint256") (by decide),
        charge_other (f := "keccak256") (by decide), charge_other (f := "abi.encode") (by decide),
        charge_other (f := "erc7201") (by decide)] using LeadingCount.slot (free rfl)
    simp only [erc7201Synth, exprPotential, exprPotentials, OutputCodings.callWeights,
      Nat.zero_add, Nat.max_zero]
    omega
  | @prefixWord f arg n w _ _ =>
    have cast : leadingCharge sc (tyName .uint (8 * n)) = 0 :=
      (charge_other (cast_other n)).trans
        (LeadingCount.lead_other (PassCodings.coding_unwritten (.type _ _)))
    simp only [exprPotential, exprPotentials, OutputCodings.callWeights, cast,
      Nat.max_zero, Nat.zero_add, Nat.zero_le]

private theorem request_drop
    (first : value leading (.hoist a) sc ≤ value leading (.hoist e) sc)
    (second : value payment (.hoist a) sc ≤ value payment (.hoist e) sc)
    (last : refined C (.hoist a) sc < refined C (.hoist e) sc) :
    WellFoundedRelation.rel
      (pair (pair (value leading) (value payment)) (refined C) (.hoist a) sc)
      (pair (pair (value leading) (value payment)) (refined C) (.hoist e) sc) :=
  rel_iff.mpr (Falls.of_stays
    (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨first, second⟩)) last)

/-- The request field of `ScopedEntryRoute.MemberScoped` at the reserved rank. -/
theorem member_request (C : Contract) (sc : ElabScope) (e a : RawExpr)
    (h : ScopedRequest C sc e a) :
    WellFoundedRelation.rel
      (pair (pair (value leading) (value payment)) (refined C) (.hoist a) sc)
      (pair (pair (value leading) (value payment)) (refined C) (.hoist e) sc) := by
  have request : MemberRequest C e a := by
    cases h with
    | operand hm => exact .operand hm
    | named f ns args => exact .named f ns args
    | ecrecover args _ => exact .ecrecover args
  exact request_drop (member_leading h)
    (BuiltinLoopPaymentCharges.member_request payment_charges.recover request)
    ((RefinedPotential.refined_bounds C).request sc e a request)

/-- The request field of `ScopedEntryRoute.EarlyScoped` at the reserved rank. -/
theorem early_request (C : Contract) (sc : ElabScope) (e a : RawExpr)
    (h : Undeclared (fun _ => true) sc e ∧ EarlyRequest e a) :
    WellFoundedRelation.rel
      (pair (pair (value leading) (value payment)) (refined C) (.hoist a) sc)
      (pair (pair (value leading) (value payment)) (refined C) (.hoist e) sc) :=
  request_drop (early_leading h.1 h.2)
    (BuiltinLoopPaymentCharges.early_request payment_charges.slot
      (fun f n _ hn => payment_charges.cast n hn ▸ Nat.zero_le (paymentCharge f)) h.2)
    ((RefinedPotential.refined_early C).request sc e a h.2)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedReservedRequests.member_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedReservedRequests.early_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_request

end Solidity.ElabKnotLaws.RankClosed.ScopedReservedRequests
