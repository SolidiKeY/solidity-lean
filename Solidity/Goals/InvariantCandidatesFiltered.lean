import Solidity.Tools.Goal
import Solidity.Tools.Houdini

/-! The plan goal `invariantCandidatesFiltered` (`ag4-houdini-invariants`), one module per goal. -/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Houdini

/-- **Houdini's filter is sound** (`Solidity/Tools/Houdini.lean`), relative to
the sites of the system given: the candidates it keeps are among those
proposed and their conjunction is inductive, established by every entry site
and preserved by every step site, for any oracle sound for a checker's
validity, and in particular for the walk with derivations (`Spec.Valid`, from
`Proves.sound`) and under callbacks (`Spec.ValidC`, from `ProvesC.sound_of`).
That the sites are a contract's constructor and public functions is not
stated here (a `System.ofContract` with parameters bound is open). -/
@[goal Solidity.Houdini.invariant_candidates_filtered "ag4-houdini-invariants"]
def invariantCandidatesFiltered : Prop :=
  (∀ (C : Contract) (K : Checker C) (S : System C) (cs : List (Spec C []))
      (O : Oracle K.Valid S cs) (n : Nat) (ks : List Nat),
    filter O n = some ks → ks ≠ [] →
      (∀ i ∈ ks, i < cs.length) ∧ Inductive K.Valid S (conj (kept cs ks))) ∧
  (∀ (C : Contract) (R : RuleSet) (steps : Nat) (S : System C) (cs : List (Spec C []))
      (proved : List Ob) (h : ∀ o ∈ proved, Proves C R [] .nil (o.spec S cs).toFml)
      (n : Nat) (ks : List Nat),
    filter ((Oracle.walk (.plain R steps) S cs).or (.proves R proved h)) n = some ks →
      ks ≠ [] → Inductive Spec.Valid S (conj (kept cs ks))) ∧
  (∀ (C : Contract) (I : Invariant C) (pay : Bool) (steps : Nat) (S : System C)
      (cs : List (Spec C [])) (proved : List Ob)
      (h : ∀ o ∈ proved, ProvesC I.fml pay [] .nil (o.spec S cs).toFml)
      (n : Nat) (ks : List Nat),
    filter ((Oracle.walk (.callback I pay steps) S cs).or (.provesC I pay proved h)) n =
        some ks →
      ks ≠ [] → Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs ks)))

end Solidity.Goals
