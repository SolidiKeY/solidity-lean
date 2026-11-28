import Solidity.Goals.FrontendValidation

/-! An additive canonical-result adapter for frontend validation consumers.
The original evaluator and frozen validation goal remain unchanged. This adapter
checks its returned rational; its theorem does not establish canonicality of
all results returned by the original opaque evaluator. -/
namespace Solidity.Frontend
open Interfaces.FrontendValidation

/-- The v1 result, accepted by v2 only when its rational representation is canonical. -/
def constValCanonicalV2 (node : Lean.Json) : Option Q :=
  match constVal node with
  | none => none
  | some q => if 0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 then some q else none

/-- V2 preserves exactly the canonical results accepted by the original evaluator. -/
theorem constValCanonicalV2_eq_some_iff (node : Lean.Json) (q : Q) :
    constValCanonicalV2 node = some q ↔ constVal node = some q ∧ Canonical q := by
  constructor
  · intro accepted
    unfold constValCanonicalV2 at accepted
    split at accepted
    · cases accepted
    · rename_i value raw
      split at accepted
      · rename_i canonical
        have same : value = q := Option.some.inj accepted
        subst q
        exact ⟨raw, canonical⟩
      · cases accepted
  · rintro ⟨raw, canonical⟩
    unfold constValCanonicalV2
    rw [raw]
    exact if_pos canonical

/-- Every accepted v2 value has positive denominator and coprime numerator/denominator. -/
theorem constValCanonicalV2_sound {node : Lean.Json} {q : Q}
    (accepted : constValCanonicalV2 node = some q) : Canonical q :=
  ((constValCanonicalV2_eq_some_iff node q).mp accepted).2

/-- info: 'Solidity.Frontend.constValCanonicalV2_eq_some_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms constValCanonicalV2_eq_some_iff
/-- info: 'Solidity.Frontend.constValCanonicalV2_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms constValCanonicalV2_sound

end Solidity.Frontend
