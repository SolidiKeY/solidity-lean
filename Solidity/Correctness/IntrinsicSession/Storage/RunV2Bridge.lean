import Solidity.Semantics.Run

namespace Solidity.TLoop.V2
variable {α : Type}

/-- Finite-turn logical observations; compiled callback dependencies remain separate. -/
def observe (body : α → TRes α) (cond : α → TRes Bool) (n : Nat) (s : α) :
    α ⊕ TRes α := TLoop.iterN body cond n s

/-- Every finite event agrees in both directions, including a finite divergence result. -/
theorem finite_iff (body : α → TRes α) (cond : α → TRes Bool) (s : α) (r : TRes α) :
    (∃ n, observe body cond n s = .inr r) ↔
      (∃ n, TLoop.iterN body cond n s = .inr r) := Iff.rfl

/-- Absence of all terminal observations is distinct from a finite terminal event. -/
def Limit (observations : Nat → α ⊕ TRes α) (r : TRes α) : Prop :=
  (∃ n, observations n = .inr r) ∨
    (r = .error .diverge ∧ ∀ n out, observations n ≠ .inr out)

/-- Full-domain agreement with the frozen logical loop, including divergence.
This does not interpret opaque partial code or certify supplied compiled callbacks. -/
theorem limit_iff (body : α → TRes α) (cond : α → TRes Bool) (s : α) (r : TRes α) :
    Limit (fun n => observe body cond n s) r ↔ TLoop.run body cond s = r := by
  classical
  constructor
  · rintro (⟨n, hn⟩ | ⟨rfl, hn⟩)
    · exact TLoop.run_of_iterN hn
    · have h : ¬ ∃ out n, TLoop.iterN body cond n s = .inr out := by
        rintro ⟨out, n, he⟩
        exact hn n out he
      simp only [TLoop.run, h, dite_false]
  · intro h
    by_cases done : ∃ out n, TLoop.iterN body cond n s = .inr out
    · obtain ⟨out, n, hn⟩ := done
      have eq : out = r := (TLoop.run_of_iterN hn).symm.trans h
      exact Or.inl ⟨n, eq ▸ hn⟩
    · refine Or.inr ⟨?_, fun n out hn => done ⟨out, n, hn⟩⟩
      simpa only [TLoop.run, done, dite_false] using h.symm

/-- A false guard returns the unchanged state. -/
example (s : Nat) :
    TLoop.run (fun n => .ok (n + 1)) (fun _ => .ok false) s = .ok s :=
  (limit_iff _ _ _ _).mp (Or.inl ⟨1, rfl⟩)

/-- A callback's finite divergence result is retained as a terminal observation. -/
example (s : Nat) :
    ∃ n, observe (fun x => .ok x) (fun _ => .error .diverge) n s =
      .inr (.error .diverge) :=
  (finite_iff _ _ _ _).mpr ⟨1, rfl⟩

/-- An infinite identity loop has no terminal observation, and has the old limit. -/
example (s : Nat) :
    TLoop.run (fun x => .ok x) (fun _ => .ok true) s = .error .diverge := by
  apply (limit_iff _ _ _ _).mp
  refine Or.inr ⟨rfl, ?_⟩
  intro n out
  induction n with
  | zero => intro h; cases h
  | succ n ih => exact ih

end Solidity.TLoop.V2
