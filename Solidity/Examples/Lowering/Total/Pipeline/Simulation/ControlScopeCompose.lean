import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes

/-! Concrete controls of scope composition, with complete results. These are
kernel proofs about the model, not claims about assembled bytes or external EVM. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlScopeCompose

open Solidity.Source Solidity.Source.EM
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation
open ControlScope ControlScopeCompose

variable {E : Env} {Γ : RCtx} {C : Contract} {Γi : Ctx}

/-- `{ }` closes normally on Source, while its emitted target body is empty. -/
theorem normal_block (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (x : EMState E []) (σ : State C Γi) :
    (fun s t => s = (.ok (.normal l), x) ∧ t = .ok ⟨σ, List.prefix_refl _⟩)
      ((execS (R := []) (M := false) G F (n + 2) nps ph
        (.block (k := ⟨false, false⟩) .nil) l plan known).run x)
      ((Prog.nil : Prog C Γi Γi).run σ) := by
  apply block_compose (Rs := []) (M := false) (k := ⟨false, false⟩)
    G F (n + 1) nps ph .nil l plan known x .nil σ
    (fun s t => s = (.ok (.normal l), x) ∧ t = .ok ⟨σ, List.prefix_refl _⟩)
    (fun s t => s = (.ok (.normal l), x) ∧ t = .ok ⟨σ, List.prefix_refl _⟩)
    (.ok (.normal l), x) (.ok ⟨σ, List.prefix_refl _⟩) rfl rfl ⟨rfl, rfl⟩
  · intro l' y i h l₀ hr
    rcases h with ⟨heq, rfl⟩
    cases heq
    rw [Src.restore_self] at hr
    cases hr
    exact ⟨rfl, rfl⟩
  · intro l' y i h e hr
    rcases h with ⟨heq, rfl⟩
    cases heq
    rw [Src.restore_self] at hr
    cases hr
  all_goals intro _ _ _ h; cases h.1

/-- `unchecked { }` continues normally, restoring Source checkedness to `F`.
The target's empty continuation composes its heap extensions in order. -/
theorem normal_unchecked (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (x : EMState E []) (σ : State C Γi) :
    (fun s t => s = (.ok (.normal l), x) ∧ t = .ok ⟨σ, List.prefix_refl _⟩)
      ((execItems (R := []) (M := false) G F (n + 2) nps ph
        (.unchecked (l := false) .nil .nil) l plan known).run x)
      (((Prog.nil : Prog C Γi Γi).join .nil).run σ) := by
  apply unchecked_run_compose (σ := σ) (Rs := []) (M := false) (lp := false)
    G F (n + 1) nps ph .nil .nil l plan known x .nil .nil
    (fun s t => s = (.ok (.normal l), x) ∧ t = .ok ⟨σ, List.prefix_refl _⟩)
    (fun s t => s = (.ok (.normal l), x) ∧ t = .ok ⟨σ, List.prefix_refl _⟩)
    (.ok (.normal l), x) (.ok ⟨σ, List.prefix_refl _⟩) rfl rfl ⟨rfl, rfl⟩
  · intro l' y o h l₀ hr
    rcases h with ⟨heq, ho⟩
    cases heq
    cases ho
    rw [Src.restore_self] at hr
    cases hr
    exact ⟨rfl, rfl⟩
  · intro _ _ _ h; cases h.2
  · intro l' y i h e hr
    rcases h with ⟨heq, rfl⟩
    cases heq
    rw [Src.restore_self] at hr
    cases hr
  all_goals intro _ _ _ h; cases h.1

/-- Result-composition control for `unchecked { break; } rest`: Source skips rest; an exhausted target child
also skips rest, even if it would otherwise run. Exact journals are retained. -/
theorem break_exhausted (l : Locals E.layout Γ) (x : EMState E [])
    (σ : State C Γi) (tail : Prog C Γi Γi)
    (rest : Locals E.layout Γ → EMState E [] → Result E Γ Γ) :
    (fun s t => s = (.ok (.brk l), x) ∧ t = .error .exhausted)
      (Src.uncheckedResult rest ((.ok (.brk l), x) : Result E Γ Γ))
      (ControlScope.Tgt.thenRest (σ := σ) (.error .exhausted) tail) := by
  apply unchecked_compose (σ := σ) (Δ := Γ)
    (fun s t => s = (.ok (.brk l), x) ∧ t = .error .exhausted)
    (fun s t => s = (.ok (.brk l), x) ∧ t = .error .exhausted)
    rest tail (.ok (.brk l), x) (.error .exhausted) ⟨rfl, rfl⟩
  · intro _ _ _ h; cases h.1
  · intro _ _ _ h; cases h.1
  · intro _ _ _ h; cases h.1
  · intro l' y i h
    rcases h with ⟨heq, rfl⟩
    cases heq
    exact ⟨rfl, rfl⟩
  all_goals intro _ _ _ h; cases h.1

/-- Actual block composition at child horizon zero: Source keeps the exact
journal at timeout, while the emitted target body reverts. -/
theorem timeout_revert (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E))
    (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (x : EMState E []) (σ : State C Γi) :
    (fun s t => s = (.error .timeout, x) ∧ t = .error .revert)
      ((execS (R := []) (M := false) G F 1 nps ph
        (.block (k := ⟨false, false⟩) .nil) l plan known).run x)
      ((Prog.cons .revert .nil : Prog C Γi Γi).run σ) := by
  apply block_compose (Rs := []) (M := false) (k := ⟨false, false⟩) (Δ := Γ)
    G F 0 nps ph .nil l plan known x (.cons .revert .nil) σ
    (fun s t => s = (.error .timeout, x) ∧ t = .error .revert)
    (fun s t => s = (.error .timeout, x) ∧ t = .error .revert)
    (.error .timeout, x) (.error .revert) rfl rfl ⟨rfl, rfl⟩
  · intro _ _ _ h; cases h.1
  · intro _ _ _ h; cases h.1
  · intro _ _ _ h; cases h.1
  · intro _ _ _ h; cases h.1
  · intro _ _ _ h; cases h.1
  · intro e y i h
    rcases h with ⟨heq, rfl⟩
    cases heq
    exact ⟨rfl, rfl⟩

/-- `assert(true)` placed after a scope-local `uint y` leaves that local in
its actual target state. Placement succeeds and normal execution retains `d`. -/
theorem placed_normal [FreshNames] (τ : State C []) (d : TEnv C τ.H [.val .uint]) :
    (SStmt.of [] (.assert (.simple (.bool true))) : SStmt C).place
      [.user "y"] [.val .uint] =
        pure ⟨[.val .uint], .assert (.simple (.bool true))⟩ ∧
    (Stmt.assert (.simple (.bool true)) : Stmt C [.val .uint] [.val .uint]).run
      (τ.lift (.drop .refl) d) = .ok ⟨τ.lift (.drop .refl) d, List.prefix_refl _⟩ := by
  apply place_wk_compose (SStmt.of [] (.assert (.simple (.bool true))))
    [.user "y"] [.val .uint] (by intro h; cases h.1) (th := .drop .refl) rfl τ d
    (fun r => r = .ok ⟨τ.lift (.drop .refl) d, List.prefix_refl _⟩)
  intro r h
  exact TWkRel.eq_lifted (d := d) h

#print axioms placed_normal
#print axioms place_wk_compose
#print axioms normal_block
#print axioms normal_unchecked
#print axioms break_exhausted
#print axioms timeout_revert
#print axioms block_compose
#print axioms unchecked_run_compose
#print axioms placed_continuation

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlScopeCompose
