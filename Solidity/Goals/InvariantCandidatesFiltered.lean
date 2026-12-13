import Solidity.Tools.Goal
import Solidity.Tools.Houdini

/-! The plan goal `invariantCandidatesFiltered` (`ag4-houdini-invariants`), one module per goal. -/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Houdini

/-- **Houdini's filter is sound** (`Solidity/Tools/Houdini.lean`), relative to
the sites of the system given: for every oracle sound for the calculus's
validity (`Spec.Valid`: `Oracle.proves`, derivations by `Proves.sound`, and
the walk, `Checker.plain`) or for it under callbacks (`Spec.ValidC`:
`Oracle.provesC`, by `ProvesC.sound_of`), the candidates it keeps are among
those proposed and their conjunction is inductive, established by every
entry site and preserved by every step site.  That the sites are a
contract's constructor and public functions is not stated here (a
`System.ofContract` with parameters bound is open). -/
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
