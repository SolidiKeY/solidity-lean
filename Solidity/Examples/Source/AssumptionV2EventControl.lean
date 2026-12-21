import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.AssumptionV2.Provenance

namespace Solidity.Examples.Source.AssumptionV2EventControl
open Solidity.Source Solidity.Source.AssumptionV2

/-- `for (;;) { break; }` returns normally without recurrence. Existing events
and resource state are arbitrary and retained verbatim. -/
theorem loop_break {E} (G : Glob E) (program : Program G.prog) (F : Fr) (state : St E) :
    ((family G program none 2).loop F true [] [] 0 none .none .none
      (.legacy .brk : Stmt E [] false ⟨true, false⟩ [] []) .nil).run (.nil, state) =
      (.ok (.normal .nil), (.nil, state)) := by rfl

/-- `for (;;) { return; }` retains the return result. -/
theorem loop_return {E} (G : Glob E) (program : Program G.prog) (F : Fr) (state : St E) :
    ((family G program none 2).loop F true [] [] 0 none .none .none
      (.legacy (.ret rfl) : Stmt E [] false ⟨true, false⟩ [] []) .nil).run (.nil, state) =
      (.ok (.ret .nil), (.nil, state)) := by rfl

/-- `for (;; true) { continue; }` evaluates the post and recurs until fuel
exhaustion; it does not turn continue into break or into a refusal. -/
theorem loop_continue {E} (G : Glob E) (program : Program G.prog) (F : Fr) (state : St E) :
    ((family G program none 2).loop F true [] [] 0 none .none (.some (.bool true))
      (.legacy .cont : Stmt E [] false ⟨true, false⟩ [] []) .nil).run (.nil, state) =
      (.error (.source .timeout), (.nil, state)) := by rfl

/-- A false actual item assumption retains its original typed site and both
snapshots in the exact refusal receipt before outer-local restoration. -/
theorem items_refusal {E Γ} (G : Glob E) (program : Program G.prog) (F : Fr)
    (locals : Locals E.layout Γ) (state : St E) :
    let guard : Guard E Γ := ⟨"false-control", .bool false⟩
    let next : Items E [] false .body Γ Γ := .nil
    let point : Point E Γ := ⟨.items guard next, [], [], G, F, 0, none, none, true⟩
    ((family G program none 2).items F true [] [] 0 none (.assume guard next) locals).run (.nil, state) =
      (.error (.refused ⟨Γ, point, (locals, state), (locals, state)⟩), (.nil, state)) := by rfl

/-- Statement assumptions use the statement site rather than an item receipt. -/
theorem statement_refusal {E Γ} (G : Glob E) (program : Program G.prog) (F : Fr)
    (locals : Locals E.layout Γ) (state : St E) :
    let guard : Guard E Γ := ⟨"false-statement", .bool false⟩
    let next : Stmt E [] false .body Γ Γ := .legacy .skip
    let point : Point E Γ := ⟨.statement guard next, [], [], G, F, 0, none, none, true⟩
    ((family G program none 2).statement F true [] [] 0 none (.assume guard next) locals).run (.nil, state) =
      (.error (.refused ⟨Γ, point, (locals, state), (locals, state)⟩), (.nil, state)) := by rfl

/-- Unchecked entry records the unchecked frame at a refused inner guard. -/
theorem unchecked_refusal {E Γ} (G : Glob E) (program : Program G.prog) (F : Fr)
    (locals : Locals E.layout Γ) (state : St E) :
    let guard : Guard E Γ := ⟨"unchecked-control", .bool false⟩
    let next : Items E [] false ⟨false, true⟩ Γ Γ := .nil
    let point : Point E Γ := ⟨.items guard next, [0], [], G, { F with checked := false }, 0, none, none, true⟩
    ((family G program none 3).items F true [] [] 0 none
      (.unchecked (.assume guard next) .nil) locals).run (.nil, state) =
      (.error (.refused ⟨Γ, point, (locals, state), (locals, state)⟩), (.nil, state)) := by rfl

/-- Leaving an unchecked block restores the actual incoming checkedness. -/
theorem after_unchecked_refusal {E Γ} (G : Glob E) (program : Program G.prog) (F : Fr)
    (locals : Locals E.layout Γ) (state : St E) :
    let guard : Guard E Γ := ⟨"after-unchecked-control", .bool false⟩
    let next : Items E [] false .body Γ Γ := .nil
    let point : Point E Γ := ⟨.items guard next, [1], [], G, F, 0, none, none, true⟩
    ((family G program none 3).items F true [] [] 0 none
      (.unchecked .nil (.assume guard next)) locals).run (.nil, state) =
      (.error (.refused ⟨Γ, point, (locals, state), (locals, state)⟩), (.nil, state)) := by
  have restored : locals.restore Γ = .ok locals := by
    unfold Locals.restore
    rw [Nat.sub_self]
    simp [Locals.drop]
    rfl
  simp only [family, Family.successor, Family.itemsCalls, ItemsStep.run, ItemsStep.unchecked, pure_bind]
  rw [restored]
  rfl


/-- A real `_` resumes the retained decorated function body in either pipeline;
its refusal retains the actual continuation's body path and function state. -/
theorem placeholder_refusal {E} (G : Glob E) (F : Fr) (state : St E)
    (pipeline : Solidity.Roadmap.Pipeline) :
    let global := { G with pipeline := pipeline }
    let body : RBody E := ⟨[], [], false, [], [], .nil, []⟩
    let guard : Guard E [] := ⟨"resumed-body", .bool false⟩
    let decorated : Body body := ⟨.assume guard .nil, rfl⟩
    let cont : Continuation E := ⟨body, decorated, [], .nil, [7], [8], []⟩
    let current : St E := { state with fnLocals := ⟨[], .nil⟩ }
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items guard next, [7], [], global, F, 0, none, none, true⟩
    ((family global (Program.legacy global.prog) none 5).statement F true [] [] 0 (some cont)
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil).run (.nil, current) =
      (.error (.refused ⟨[], point, (.nil, current), (.nil, current)⟩), (.nil, current)) := by
  cases pipeline <;> rfl


/-- The actual library result selects the success arm; its false assumption is
reported at that arm, with no execution of the string catch arm. -/
theorem try_library_success_refusal {E} (G : Glob E) (F : Fr) (state : St E) :
    let global := FamilyExamples.calleeGlob G
    let frame := { F with depth := 0 }
    let guard : Guard E [] := ⟨"library-success", .bool false⟩
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items guard next, [2], [], global, frame, 0, none, none, true⟩
    let stmt : Stmt E [] false .body [] [] :=
      .tryLibrary FamilyExamples.calleeDecl rfl rfl .nil (.assume guard next) .nil
    ((family global (Program.legacy global.prog) none 10).statement frame true [] [] 0 none stmt .nil).run (.nil, state) =
      (.error (.refused ⟨[], point, (.nil, state), (.nil, state)⟩), (.nil, state)) := by rfl

/-- A real library depth failure is an ordinary empty revert, not assumption
refusal; the string catch arm cannot decode that empty data. -/
theorem try_library_depth {E} (G : Glob E) (F : Fr) (state : St E) :
    let stmt : Stmt E [] false .body [] [] :=
      .tryLibrary FamilyExamples.calleeDecl rfl rfl .nil .nil .nil
    ((family G (Program.legacy G.prog) none 4).statement { F with depth := 1024 }
      true [] [] 0 none stmt .nil).run (.nil, state) =
      (.error (.source (.revert [])), (.nil, state)) := by rfl

end Solidity.Examples.Source.AssumptionV2EventControl
