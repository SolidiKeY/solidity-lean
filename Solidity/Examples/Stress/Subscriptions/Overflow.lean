import Solidity.Examples.Stress.Subscriptions.Once

/-!
# Past `2^64` seconds the property is false

`_charge` stores `uint64(block.timestamp) + period`. From time `2^64` on the cast drops the high
bits, the stored schedule lies in the past, and the same subscription is charged again at once.
So `small` in `once_per_period` cannot be dropped.
-/

namespace Solidity.Examples.Stress.Subscriptions
open Semantics Lifetime

private abbrev num (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Word := ⟨n, h⟩

/-- A transaction of `sender` at `time`; the token `7` answers `true` to the payment. -/
def txAt (time sender : Word) : TTx :=
  { msgSender := sender, selfAddress := num 9, timestamp := time,
    ext := [(⟨num 7, "transferFrom", [.uint (num 5), .uint (num 4), .uint (num 3)]⟩,
      .ok [num 1])] }

/-- Time `2^64`. -/
abbrev bound : Word := num 18446744073709551616

/-- `4` offers plan `0`: price 3, period 10; `5` subscribes. -/
def subscribed (t : Word) : TRes (World Subscriptions) := do
  let s ← Subscriptions.deployT (model.deploy (num 7, num 6, num 0)) (txAt t (num 1))
  let s ← model.run (World.ofState s) (.createPlan (num 3) (num 10)) (txAt t (num 4))
  model.run s (.subscribe (num 0) (num 3)) (txAt t (num 5))
/-- `8` charges `5` for plan `0`. -/
def chargeAgain (t : Word) (s : World Subscriptions) : TRes (World Subscriptions) :=
  model.run s (.charge (num 0) (num 5)) (txAt t (num 8))

private def committed {α : Type} : TRes α → Bool
  | .ok _ => true
  | .error _ => false
private theorem ok_of {α : Type} : {r : TRes α} → committed r = true → ∃ a, r = .ok a
  | .ok a, _ => ⟨a, rfl⟩

private noncomputable instance {s : World Subscriptions} {tx : TTx} {q n : Word} :
    Decidable (EndsAt s tx q n) :=
  inferInstanceAs (Decidable ((_ : Option Word) = some n))

private instance {s : World Subscriptions} {tx : TTx} : Decidable (s.accepts tx) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- At `t`: the state before the first charge, whether it ends at `n`, and whether the token's
caller `8` is accepted before and after it. -/
noncomputable def premises (t n : Word) : TRes (World Subscriptions) := do
  let s ← subscribed t
  let s₁ ← chargeAgain t s
  if EndsAt s (txAt t (num 8)) (num 0) n ∧ s₁.accepts (txAt t (num 8)) then .ok s₁
  else .error .revert

/-- The premises of `once_per_period` can hold: at time `100` the first charge commits and pays
until `110`, and trying it again reverts, as the theorem says. -/
example : committed (premises (num 100) (num 110)) = true ∧
    committed (premises (num 100) (num 110) >>= chargeAgain (num 100)) = false := by
  decide +kernel
/-- Those of `never_after_cancel` can: after that charge the payer's `cancel` commits. -/
example : committed (premises (num 100) (num 110) >>= fun s =>
    model.run s (.cancel (num 0)) (txAt (num 100) (num 5))) = true := by decide +kernel

/-- **Two charges in one period**, at the same second `2^64`: the state is reached from deployment,
the first charge pays until `2^64 + 10`, and the second is accepted and commits as well. -/
theorem charged_twice : ∃ s s₁ s₂, subscribed bound = .ok s ∧
    EndsAt s (txAt bound (num 8)) (num 0) (num 18446744073709551626) ∧
    chargeAgain bound s = .ok s₁ ∧ s₁.accepts (txAt bound (num 8)) ∧
    chargeAgain bound s₁ = .ok s₂ := by
  obtain ⟨s₂, h⟩ := ok_of (r := premises bound (num 18446744073709551626) >>= chargeAgain bound)
    (by decide +kernel)
  unfold premises at h
  cases hs : subscribed bound with
  | error e => rw [hs] at h; cases h
  | ok s =>
    rw [hs] at h
    cases h₁ : chargeAgain bound s with
    | error e => simp only [bind, Except.bind, h₁] at h; cases h
    | ok s₁ =>
      simp only [bind, Except.bind, h₁] at h
      split at h
      · cases h
      · rename_i hk
        split at hk
        · rename_i k; cases hk; exact ⟨s, s₁, s₂, rfl, k.1, h₁, k.2, h⟩
        · cases hk

/-- info: 'Solidity.Examples.Stress.Subscriptions.charged_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms charged_twice

end Solidity.Examples.Stress.Subscriptions
