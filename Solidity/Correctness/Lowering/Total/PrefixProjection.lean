import Solidity.Roadmap.Contracts

namespace Solidity.Roadmap.Prefixes

/-- Projecting final observations preserves prefix consistency and the event trace. -/
theorem consistent_project_final {R E O P : Type} [LE R] {p : Prefixes R E O}
    (h : Consistent p) (project : O → Option P) :
    Consistent (fun r => (⟨(p r).events, (p r).final.bind project⟩ : Prefix E P)) := by
  intro r s hrs
  have ordered := h r s hrs
  refine ⟨ordered.1, ?_⟩
  rcases ordered.2 with pending | stable
  · exact .inl (by simp [pending])
  · exact .inr (congrArg (fun q : Prefix E O => (⟨q.events, q.final.bind project⟩ : Prefix E P)) stable)

/-- If projection drops a terminal observation, no horizon can project to a
terminal observation of that execution. -/
theorem project_final_none_of_erased_terminal {E O P : Type} {p : Prefixes Nat E O}
    (h : Consistent p) (project : O → Option P) {n : Nat} {o : O}
    (terminal : (p n).final = some o) (erased : project o = none) :
    ∀ m, (p m).final.bind project = none := by
  intro m
  rcases Nat.le_total n m with later | earlier
  · rw [(h n m later).final_eq terminal, terminal]
    exact erased
  · rcases (h m n earlier).2 with pending | stable
    · simp [pending]
    · rw [← stable, terminal]
      exact erased

end Solidity.Roadmap.Prefixes
