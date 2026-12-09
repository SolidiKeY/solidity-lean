import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch

/-!
Controls for the exact branch executions: both Boolean choices on both sides,
a selected Source refusal, intrinsic exhaustion confined to the selected arm
(an exhausting unselected arm is irrelevant), the absent-else fallthrough, and
scope close of a branch-local with a retained incoming local. Source runs use
the actual closed `family`; intrinsic runs use `Stmt.runC`.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlBranch

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
open Solidity.Source (Env Locals Fr St Glob)
open Solidity.Source.AssumptionV2 (family Program)

/-! ## Source -/

section Source

variable {E : Env}

abbrev SStmt (E : Env) (Γ Δ : Solidity.Source.RCtx) :=
  Solidity.Source.AssumptionV2.Stmt E [] false .body Γ Δ

/-- A branch-local declaration: the arm ends in a larger scope. -/
def declArm (E : Env) : SStmt E [.bool] [.bool, .bool] := .legacy (.declVar .bool)

/-- An arm that refuses at its own guard. -/
def refuseArm (E : Env) : SStmt E [.bool] [.bool] :=
  .assume ⟨"refuse", .bool false⟩ (.legacy .skip)

def ifDeclElse (E : Env) : SStmt E [.bool] [.bool] := .ifElse (.local .here) (declArm E) (refuseArm E)
def ifRefuse (E : Env) : SStmt E [.bool] [.bool] := .ifThen (.local .here) (refuseArm E)

/-- True choice: the branch-local is declared, then dropped by the real scope
close; the incoming local is retained. -/
theorem source_true_close (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifDeclElse E)
      (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := by rfl

/-- The branch-local really exists before the close. -/
theorem source_true_arm (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 7).statement F true [1] [] 0 none (declArm E)
      (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool false) (.cons (.bool true) .nil))), (.nil, state)) := by rfl

/-- False choice selects the refusing else arm. -/
theorem source_false_refused (G : Glob E) (F : Fr) (state : St E) :
    ∃ r, (((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifDeclElse E)
      (.cons (.bool false) .nil)).run (.nil, state)).1 = .error (.refused r) := ⟨_, rfl⟩

/-- Selected refusal of the then arm. -/
theorem source_selected_refusal (G : Glob E) (F : Fr) (state : St E) :
    ∃ r, (((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifRefuse E)
      (.cons (.bool true) .nil)).run (.nil, state)).1 = .error (.refused r) := ⟨_, rfl⟩

/-- Absent else: the refusing then arm is not selected, the actual fallthrough
keeps the post-condition locals and state. -/
theorem source_fallthrough (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifRefuse E)
      (.cons (.bool false) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) := by rfl

/-- The same runs through the general equation and its guard outcome. -/
theorem source_guard_true (G : Glob E) (F : Fr) (state : St E) :
    guard ((family G (Program.legacy G.prog) none 7).statementCalls true) F [] []
      (.local .here) (.cons (.bool true) .nil) (.nil, state) =
      .decided true (.cons (.bool true) .nil) (.nil, state) := by rfl

/-- Zero horizon: the guard times out; a timeout is not a refusal. -/
theorem source_guard_timeout (G : Glob E) (F : Fr) (state : St E) :
    guard ((family G (Program.legacy G.prog) none 0).statementCalls true) F [] []
      (.local .here) (.cons (.bool true) .nil) (.nil, state) =
      .failed (.source .timeout) (.nil, state) := by rfl

end Source

/-! ## Intrinsic -/

section Intrinsic

variable {C : Contract}

def cond (b : Bool) : Val C [.val .bool] .bool := .simple (.bool b)

/-- A branch-local declaration followed by nothing. -/
def declProg : Prog C [.val .bool] [.val .bool, .val .bool] := .cons (.declLocal .bool (.user "t") none) .nil

/-- True choice: the branch-local is dropped, the incoming local retained. -/
theorem intrinsic_true_close (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond true) declProg .nil) σ = .ok ⟨σ, List.prefix_refl _⟩ := rfl

/-- False choice with an absent else: the actual fallthrough. -/
theorem intrinsic_false_fallthrough (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond false) declProg .nil) σ = .ok ⟨σ, List.prefix_refl _⟩ :=
  ite_nil_false _ _ σ false rfl rfl

/-- Selected exhaustion. -/
theorem intrinsic_selected_exhaustion (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond false) declProg (.cons .assumeFalse .nil)) σ = .error .exhausted := rfl

/-- Only the unselected arm would exhaust: the run succeeds. -/
theorem intrinsic_unselected_exhaustion (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond true) declProg (.cons .assumeFalse .nil)) σ =
      .ok ⟨σ, List.prefix_refl _⟩ := rfl

theorem intrinsic_unselected_not_exhausted (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond true) declProg (.cons .assumeFalse .nil)) σ ≠ .error .exhausted := by
  rw [intrinsic_unselected_exhaustion]; intro h; cases h

end Intrinsic

/-! ## Composition -/

/-- Success agreement composed through the lemma: Source true choice with the
branch-local close, against the intrinsic true choice with the local drop. -/
theorem compose_true {E : Env} {C : Contract} (G : Glob E) (F : Fr) (state : St E)
    (σ : State C [.val .bool]) :
    let Rel := fun (r : Solidity.Source.AssumptionV2.Result E []
        (Solidity.Source.Out E.layout [.bool] [.bool])) (o : TRes (Solidity.Out C σ.H [.val .bool])) =>
      ((∃ x, r.1 = .ok x) ↔ (∃ y, o = .ok y))
    Rel ((Solidity.Source.AssumptionV2.StatementStep.branch
        ((family G (Program.legacy G.prog) none 7).statementCalls true) F 0 none [] []
        (.local .here) (declArm E) (some (refuseArm E)) (.cons (.bool true) .nil)).run (.nil, state))
      (TRun.ite (cond true) (declProg (C := C)).ext (Prog.runC declProg)
        (Prog.nil (C := C) (Γ := [.val .bool])).ext (Prog.runC .nil) σ) := by
  intro Rel
  apply compose _ F 0 none [] [] _ _ _ _ _ _ _ _ _ _ σ Rel
  · exact rfl
  · intro _ _ _ g; cases g
  · intro next after g
    cases g
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · intro _ _ g; cases g

#print axioms branch_run
#print axioms family_branch_run
#print axioms branch_refused_iff
#print axioms guard_decided_iff
#print axioms ite_run
#print axioms ite_nil_false
#print axioms compose
#print axioms compose_scoped
#print axioms compose_true

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlBranch
