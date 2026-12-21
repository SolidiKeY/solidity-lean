import Solidity.Source.AssumptionV2.StatementTraversal
import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes

/-!
Controls for the exact branch executions: both Boolean choices on both sides,
selected Source refusal, intrinsic exhaustion confined to the selected arm, the
absent-else fallthrough, and scope close of a branch-local with a retained
incoming local. Source runs use the actual closed `family`; intrinsic runs use
`Stmt.runC`.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlBranch

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
open Solidity.Source (Env Fr St Glob)
open Solidity.Source.AssumptionV2 (family Program)

/-! ## Source -/

section Source

variable {E : Env}

abbrev Body (E : Env) := SrcStmt E [] false .body

/-- `bool t;` as an arm: it ends in a larger scope. -/
def declArm (E : Env) : Body E [.bool] [.bool, .bool] := .legacy (.declVar .bool)
/-- An arm refusing at its own guard `false`. -/
def refuseArm (E : Env) : Body E [.bool] [.bool] := .assume ⟨"refuse", .bool false⟩ (.legacy .skip)
/-- `if (b) { bool t; } else { assume false; }` -/
def ifDeclElse (E : Env) : Body E [.bool] [.bool] := .ifElse (.local .here) (declArm E) (refuseArm E)
/-- `if (b) { assume false; }` -/
def ifRefuse (E : Env) : Body E [.bool] [.bool] := .ifThen (.local .here) (refuseArm E)

/-- True choice: the branch-local `t` is declared, then dropped by the real
scope close; the incoming `b` is retained. -/
theorem source_true_close (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 7).statement F true [1] [] 0 none (declArm E)
      (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool false) (.cons (.bool true) .nil))), (.nil, state)) ∧
    ((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifDeclElse E)
      (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := ⟨rfl, rfl⟩

/-- False choice selects the refusing else arm; the whole result keeps the state. -/
theorem source_false_refused (G : Glob E) (F : Fr) (state : St E) :
    ∃ r, ((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifDeclElse E)
      (.cons (.bool false) .nil)).run (.nil, state) = (.error (.refused r), (.nil, state)) := ⟨_, rfl⟩

/-- Selected refusal of the then arm, through `family_branch_run` and located
by `branch_refused_iff` in the selected arm, not the guard. -/
theorem source_selected_refusal (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifRefuse E)
      (.cons (.bool true) .nil)).run (.nil, state) =
      closeArm (((family G (Program.legacy G.prog) none 7).statement F true [1] [] 0 none
        (refuseArm E) (.cons (.bool true) .nil)).run (.nil, state)) ∧
    ∃ r, ((family G (Program.legacy G.prog) none 7).statement F true [1] [] 0 none
        (refuseArm E) (.cons (.bool true) .nil)).run (.nil, state) = (.error (.refused r), (.nil, state)) ∧
      ((Solidity.Source.AssumptionV2.StatementStep.branch
        ((family G (Program.legacy G.prog) none 7).statementCalls true) F 0 none [] []
        (.local .here) (refuseArm E) (none : Option (Body E [.bool] [.bool]))
        (.cons (.bool true) .nil)).run (.nil, state)).1 = .error (.refused r) := by
  refine ⟨?_, _, rfl, ?_⟩
  · rw [family_branch_run F 0 none [] [] G _ none 7 true (ifRefuse E) _ (refuseArm E)
      (none : Option (Body E [.bool] [.bool])) (.ifThen _ _)]
    rfl
  · exact (branch_refused_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr rfl

/-- Absent else: the refusing then arm is not selected; the actual fallthrough
keeps the post-condition locals and state given by `guard_decided_iff`. -/
theorem source_fallthrough (G : Glob E) (F : Fr) (state : St E) :
    ((family G (Program.legacy G.prog) none 8).statement F true [] [] 0 none (ifRefuse E)
      (.cons (.bool false) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) ∧
    guard ((family G (Program.legacy G.prog) none 7).statementCalls true) F [] []
      (.local .here) (.cons (.bool false) .nil) (.nil, state) =
      .decided false (.cons (.bool false) .nil) (.nil, state) :=
  ⟨rfl, (guard_decided_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨_, rfl, rfl⟩⟩

/-- Zero horizon: the guard times out; a timeout is not a refusal. -/
theorem source_guard_timeout (G : Glob E) (F : Fr) (state : St E) :
    guard ((family G (Program.legacy G.prog) none 0).statementCalls true) F [] []
      (.local .here) (.cons (.bool true) .nil) (.nil, state) =
      .failed (.source .timeout) (.nil, state) := rfl

end Source

/-! ## Intrinsic -/

section Intrinsic

variable {C : Contract}

def cond (b : Bool) : Val C [.val .bool] .bool := .simple (.bool b)
/-- `{ bool t; }` -/
def declProg : Prog C [.val .bool] [.val .bool, .val .bool] := .cons (.declLocal .bool (.user "t") none) .nil
/-- `{ assume false; }` -/
def exhaustProg : Prog C [.val .bool] [.val .bool] := .cons .assumeFalse .nil

/-- True choice drops the branch-local and retains `b`; false choice with an
absent else takes the actual fallthrough. -/
theorem intrinsic_choices (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond true) declProg .nil) σ = .ok ⟨σ, List.prefix_refl _⟩ ∧
    Stmt.runC (.ite (cond false) declProg .nil) σ = .ok ⟨σ, List.prefix_refl _⟩ :=
  ⟨rfl, ite_nil_false _ _ σ false rfl rfl⟩

/-- Selected exhaustion; when only the unselected arm would exhaust, the run
is that of any other else arm. -/
theorem intrinsic_exhaustion (σ : State C [.val .bool]) :
    Stmt.runC (.ite (cond false) declProg exhaustProg) σ = .error .exhausted ∧
    Stmt.runC (.ite (cond true) declProg exhaustProg) σ = Stmt.runC (.ite (cond true) declProg .nil) σ :=
  ⟨rfl, ite_unselected _ _ _ _ _ _ _ σ true rfl rfl⟩

end Intrinsic

/-! ## Composition -/

/-- Success agreement through `compose`: the Source true choice with its scope
close against the intrinsic true choice with its local drop. -/
theorem compose_true {E : Env} {C : Contract} (G : Glob E) (F : Fr) (state : St E)
    (σ : State C [.val .bool]) :
    (∃ x, ((Solidity.Source.AssumptionV2.StatementStep.branch
        ((family G (Program.legacy G.prog) none 7).statementCalls true) F 0 none [] []
        (.local .here) (declArm E) (some (refuseArm E)) (.cons (.bool true) .nil)).run (.nil, state)).1 = .ok x) ↔
      (∃ y, Stmt.runC (.ite (cond true) (declProg (C := C)) .nil) σ = .ok y) := by
  apply compose _ F 0 none [] [] _ _ _ _ _ _ _ _ _ _ σ (fun r o => (∃ x, r.1 = .ok x) ↔ (∃ y, o = .ok y))
  · exact rfl
  · intro _ _ _ g; cases g
  · intro next after g; cases g; exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · intro _ _ g; cases g

/-- A mixed guard outcome through `compose_total`: the Source guard times out
at horizon 0 while the intrinsic guard decides and its arm succeeds. -/
theorem compose_mixed {E : Env} {C : Contract} (G : Glob E) (F : Fr) (state : St E)
    (σ : State C [.val .bool]) :
    ((Solidity.Source.AssumptionV2.StatementStep.branch
        ((family G (Program.legacy G.prog) none 0).statementCalls true) F 0 none [] []
        (.local .here) (declArm E) (some (refuseArm E)) (.cons (.bool true) .nil)).run (.nil, state)).1 =
      .error (.source .timeout) ∧ ∃ y, Stmt.runC (.ite (cond true) (declProg (C := C)) .nil) σ = .ok y := by
  apply compose_total _ F 0 none [] [] _ _ _ _ _ _ _ _ _ _ σ
    (fun r o => r.1 = .error (.source .timeout) ∧ ∃ y, o = .ok y)
  · intro _ _ _ _ r; cases r
  · intro _ _ _ g r; cases g; cases r; exact ⟨rfl, _, rfl⟩
  iterate 2 intro _ _ _ _ g; cases g
  all_goals intro _ _ _ g; cases g

#print axioms compose_true
#print axioms compose_mixed
#print axioms source_selected_refusal

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlBranch
