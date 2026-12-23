import Solidity.MachineSpec.Basic

/-!
# The translation succeeds exactly on accepted clauses
-/

namespace Solidity.MachineSpec.Machine

variable {m : Machine} {C : Contract}

private theorem ite_nil_iff {p : Prop} [Decidable p] {e : String} :
    (if p then [] else [e]) = [] ↔ p := by split <;> simp_all

/-- No error is reported exactly on accepted clauses. -/
theorem errors_eq_nil_iff : m.errors C = [] ↔ m.Accepted C := by
  simp only [errors, List.append_eq_nil_iff, ite_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq, Decidable.not_not]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩

/-- The translation gives the annotated contract, on accepted clauses only. -/
theorem translate_eq_ok_iff {C' : Contract} :
    m.translate C = .ok C' ↔ m.Accepted C ∧ C' = m.annotate C := by
  rw [← errors_eq_nil_iff]
  unfold translate
  cases m.errors C with
  | nil => exact ⟨fun h => ⟨rfl, (Except.ok.inj h).symm⟩, fun h => h.2 ▸ rfl⟩
  | cons e es => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩

/-- The translation succeeds exactly on accepted clauses. -/
theorem translate_isOk_iff : (∃ C', m.translate C = .ok C') ↔ m.Accepted C := by
  simp only [translate_eq_ok_iff, exists_and_left, exists_eq, and_true]

end Solidity.MachineSpec.Machine
