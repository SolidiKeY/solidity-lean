import Solidity.Examples.TotalSpecs.Support
import Solidity.Calculus.Closers
import Solidity.Calculus.Surface

/-!
# A body that always reverts: the box contract holds, the total one fails

`Counter.dec()` with its body replaced by `revert();` meets `dec`'s box
contract (`requires count >= 1; ensures count == \old(count) - 1`), proved
by the strategy as for the real body (`box_spec`), since the box accepts a
revert.  The total specification of the same clauses is refuted
(`not_total`): some state has `count >= 1` (`bump`), and there the body
reverts instead of returning.
-/

namespace Solidity.Examples.TotalSpecs.AlwaysReverts

/-- `Counter` with `dec()`'s body replaced by `revert();`. -/
def RevCounter : Contract := contract!{
  uint256 count;
  function dec() { revert(); }
}

local instance : InContract := ⟨RevCounter⟩

open scoped Scoped

/-- `dec();`, the call whose callee is specified. -/
def decCall : Fml RevCounter [] := dl!{ [ dec(); ] true }

/-- `revert();` meets `dec`'s box contract. -/
theorem box_spec :
    FunContract (call_part% 1 decCall) (call_part% 2 decCall) cdlIn![]{ count >= 1 }
      (.and cdlIn![old, oldNet]{ find(storage, count) = find(old, count) - 1 }
        cdlIn![old, oldNet]{ true }) .box := by
  refine FunContract.ofValid' (args := call_part% 0 decCall) ?_
  sol_symex
  sol_close

/-- `⟨ count -= count; count += 1; ⟩ count >= 1`: a state with
`count >= 1` is reached. -/
theorem bump : ⊨ᶠ dl!{ ⟨ count -= count; count += 1; ⟩ count >= 1 } := by
  sol_symex
  sol_close

/-- A diamond over revert-only statements from some state reaches a state
where its postcondition holds. -/
theorem exists_of_diamond {C : Contract} {Γ₁ : Ctx} {P : Prog C [] Γ₁} {φ : Fml C Γ₁}
    (hP : P.revOnly = true) (σ : State C []) (h : holds σ (.modal .diamond P .nil φ)) :
    ∃ τ, holds τ φ := by
  rw [holds_modal_iff] at h
  have hr := Prog.run_revertOnly P hP σ
  unfold Prog.runSt at h
  revert h hr
  cases Prog.run σ P with
  | ok o => intro h _; exact ⟨o.st, h.1⟩
  | error e =>
    intro h hr
    have he : e = .exhausted := h.1
    rw [hr e rfl] at he
    cases he

/-- …but not `dec`'s total specification: where `count >= 1`, `revert();`
does not return. -/
theorem not_total :
    ¬ TotalSpec (call_part% 1 decCall) (call_part% 2 decCall) cdlIn![]{ count >= 1 }
      cdlIn![old, oldNet]{ find(storage, count) = find(old, count) - 1 }
      cdlIn![old, oldNet]{ true } := by
  obtain ⟨τ, hτ⟩ := exists_of_diamond rfl _ (bump (State.init _))
  exact TotalSpec.not_of_reverts τ hτ ⟨.revert, rfl, .inl rfl⟩

end Solidity.Examples.TotalSpecs.AlwaysReverts
