import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation

/-! Reserve charges for the scoped hoisted-output relation. -/
namespace Solidity.ElabKnotLaws.RankClosed.ReservedOutputCharges

open Semantics ElabV3 ElabControlProof ElabAgree.HoistBuiltinDecreases RankPotential
open LoopPayment (hoistWeights)
open OutputCodings (Silent)
open SlicePayment (sliced)
open DispatchReserve

/-- Raising charges outside silent names preserves agreement there and
pointwise domination. -/
theorem charge_transfer (K : String → Prop) (r : Nat) (u v : String → Nat)
    (disjoint : ∀ f, Silent f → ¬ K f)
    (agree : ∀ f, Silent f → u f = v f) (dominates : ∀ f, v f ≤ u f) :
    (∀ f, Silent f → charge K r u f = v f) ∧
      (∀ f, v f ≤ charge K r u f) := by
  constructor
  · intro f hf
    rw [DispatchReserve.charge, if_neg (disjoint f hf), agree f hf]
  · intro f
    exact Nat.le_trans (dominates f) (charge_le u f).1

/-- The held reserve name is not silent. -/
theorem held_disjoint (f : String) (hf : Silent f) : f ≠ callValueName := by
  have marker : ¬ Silent callValueName :=
    OutputsPaymentCharges.marker_not_silent (by decide) (by decide)
  exact fun eq => marker (eq ▸ hf)

/-- Callable names exclude all silent names. -/
theorem callable_disjoint (f : String) (hf : Silent f) : ¬ Callable f := by
  apply callable_written f
  rcases hf with cast | lit | bytes
  · exact TryPushCodings.Written.primitive (Or.inr (Or.inl cast))
  · subst f
    exact TryPushCodings.Written.fixed (by decide)
  · exact TryPushCodings.Written.primitive (Or.inl bytes)

/-- A raised scheme at a reserve set disjoint from silent names has the same
scoped output charge properties as the held scheme. -/
theorem raised_charges (K : String → Prop) (disjoint : ∀ f, Silent f → ¬ K f) :
    (∀ sc f, Silent f → (raised K 1 LeadingCount.lead .leading sc).w.call f = 0) ∧
    (∀ sc f, Silent f →
      (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w.call f = hoistWeights.call f) ∧
    (∀ sc f, hoistWeights.call f ≤
      (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w.call f) := by
  have silentBase (f : String) (hf : Silent f) :
      sliced hoistWeights.call f = hoistWeights.call f := by
    have zero := OutputsPaymentCharges.sliced_silent f hf
    have le := OutputsPaymentCharges.sliced_landed f
    omega
  have pay := charge_transfer K 3 (sliced hoistWeights.call) hoistWeights.call
    disjoint silentBase OutputsPaymentCharges.sliced_landed
  constructor
  · intro sc f hf
    simp only [raised, scheme_call]
    rw [DispatchReserve.charge, if_neg (disjoint f hf), LeadingCount.lead_silent sc f hf]
  · constructor
    · intro sc f hf
      simpa only [raised, scheme_call] using pay.1 f hf
    · intro sc f
      simpa only [raised, scheme_call] using pay.2 f

/-- The two held schemes supply the charge premises of the scoped output relation. -/
theorem held_charges :
    (∀ sc f, Silent f → (leading sc).w.call f = 0) ∧
    (∀ sc f, Silent f → (payment sc).w.call f = hoistWeights.call f) ∧
    (∀ sc f, hoistWeights.call f ≤ (payment sc).w.call f) := by
  simpa only [leading, payment, held, raised, scheme_call] using
    raised_charges (· = callValueName) held_disjoint

/-- The landed Callable reserve satisfies the scoped output charge premises. -/
theorem callable_charges :
    (∀ sc f, Silent f → (raised Callable 1 LeadingCount.lead .leading sc).w.call f = 0) ∧
    (∀ sc f, Silent f →
      (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment sc).w.call f = hoistWeights.call f) ∧
    (∀ sc f, hoistWeights.call f ≤
      (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment sc).w.call f) :=
  raised_charges Callable callable_disjoint

end Solidity.ElabKnotLaws.RankClosed.ReservedOutputCharges
