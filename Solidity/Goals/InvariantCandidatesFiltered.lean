import Solidity.Tools.Goal
import Solidity.Tools.Houdini

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Houdini

/-- At every supplied entry and step, for plain and callback validity.
See `System.ofContract` and `System.ofLoop` for site generation and
`filter_sound` for the additional empty-conjunction case. -/
@[goal Solidity.Houdini.invariant_candidates_filtered "ag4-houdini-invariants"]
def invariantCandidatesFiltered : Prop :=
  (∀ (C : Contract) (S : System C) (cs : List (Spec C [])) (O : Oracle Spec.Valid S cs)
      (n : Nat) (ks : List Nat), filter O n = some ks → ks ≠ [] →
    (∀ i ∈ ks, i < cs.length) ∧ Inductive Spec.Valid S (conj (kept cs ks))) ∧
  (∀ (C : Contract) (I : Invariant C) (pay : Bool) (S : System C) (cs : List (Spec C []))
      (O : Oracle (fun φ => Spec.ValidC I φ pay) S cs) (n : Nat) (ks : List Nat),
    filter O n = some ks → ks ≠ [] →
      (∀ i ∈ ks, i < cs.length) ∧ Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs ks)))

end Solidity.Goals
