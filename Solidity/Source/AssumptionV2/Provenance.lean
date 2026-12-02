import Solidity.Source.AssumptionV2.Recursive

/-! Compositional refusal evidence. These laws retain actual intermediate states
and distinguish propagation from creation by a false guard. The whole-family
invariant and root-to-site/runtime-entry derivation remain to be established. -/
namespace Solidity.Source.AssumptionV2

/-- A property of every refusal actually returned by an action. This is a
compositional invariant, not a definition of source-site reachability. -/
def RefusalInvariant {E Γ α} (P : Refusal E → Prop) (action : AM E Γ α) : Prop :=
  ∀ state receipt, (action.run state).1 = .error (.refused receipt) → P receipt

namespace RefusalInvariant
variable {E : Env} {Γ Δ : RCtx} {α β : Type} {P : Refusal E → Prop}

theorem pure (value : α) : RefusalInvariant P (pure value : AM E Γ α) := by
  intro state receipt refused
  cases refused

theorem lift (action : Solidity.Source.EM E Γ α) : RefusalInvariant P (AM.lift action) := by
  intro state receipt refused
  rw [AM.lift_run] at refused
  rcases h : action.run state with ⟨result, after⟩
  simp only [AM.inject, h] at refused
  cases result <;> cases refused

theorem halt (why : Solidity.Source.Halt) : RefusalInvariant P (AM.halt why : AM E Γ α) := by
  intro state receipt refused
  cases refused

theorem bind {action : AM E Γ α} {next : α → AM E Γ β}
    (head : RefusalInvariant P action) (tail : ∀ value, RefusalInvariant P (next value)) :
    RefusalInvariant P (action >>= next) := by
  intro state receipt refused
  rw [AM.run_bind] at refused
  rcases h : action.run state with ⟨result, after⟩
  rw [h] at refused
  cases result with
  | ok value => exact tail value after receipt refused
  | error why =>
    cases refused
    exact head state receipt (congrArg Prod.fst h)

theorem sub (locals : Locals E.layout Δ) {action : AM E Δ α}
    (holds : RefusalInvariant P action) : RefusalInvariant P (AM.sub (Γ := Γ) locals action) := by
  rintro ⟨outer, state⟩ receipt refused
  rcases h : action.run (locals, state) with ⟨result, next, after⟩
  simp only [AM.sub, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | ok value => cases refused
  | error why =>
    cases refused
    exact holds (locals, state) receipt (congrArg Prod.fst h)

theorem attempt {action : AM E Γ α} (holds : RefusalInvariant P action) :
    RefusalInvariant P (AM.attempt action) := by
  intro state receipt refused
  rcases h : action.run state with ⟨result, after⟩
  simp only [AM.attempt, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | ok value => cases refused
  | error why =>
    cases why with
    | source why => cases refused
    | refused prior =>
      cases refused
      exact holds state receipt (congrArg Prod.fst h)

theorem check (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
    (nested : RefusalInvariant P (evaluate point.site.guard.expression))
    (created : ∀ before after, (evaluate point.site.guard.expression).run before = (.ok false, after) →
      P ⟨Γ, point, before, after⟩) : RefusalInvariant P (AM.check evaluate point) := by
  intro before receipt refused
  rcases h : (evaluate point.site.guard.expression).run before with ⟨result, after⟩
  simp only [AM.check, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | error why =>
    cases refused
    exact nested before receipt (congrArg Prod.fst h)
  | ok value =>
    cases value with
    | true => cases refused
    | false =>
      cases refused
      exact created before after h

theorem preflight (plan : FailureExecution.RuntimePlan) {action : AM E Γ α}
    (holds : RefusalInvariant P action) : RefusalInvariant P (AM.preflight plan action) := by
  cases plan with
  | none => exact holds
  | some points => exact bind (lift _) (fun _ => holds)

theorem withLibraryCalldata (known : Bool) (ty : STy) {action : AM E Γ α}
    (holds : RefusalInvariant P action) :
    RefusalInvariant P (AM.withLibraryCalldata known ty action) := by
  cases known <;> simp only [AM.withLibraryCalldata]
  · split
    · exact halt _
    · exact holds
  · exact holds

theorem frame (plan : FailureExecution.RuntimePlan) {action : AM E Γ α}
    (holds : RefusalInvariant P action) : RefusalInvariant P (AM.frame plan action) := by
  cases plan with
  | none => exact holds
  | some points =>
    simp only [AM.frame]
    refine bind (lift _) (fun _ => ?_)
    refine bind (lift _) (fun _ => ?_)
    refine bind (attempt (bind (lift _) (fun _ => bind holds (fun value => bind (lift _) (fun _ => pure value))))) (fun result => ?_)
    refine bind (lift _) (fun _ => ?_)
    cases result with
    | ok value => exact pure value
    | error why => exact halt why

end RefusalInvariant

/-- Inversion at an actual check: either its guard propagated a nested refusal,
or this exact site created the receipt after a successful false evaluation.
The nested case is not relabelled as a refusal at the outer site. -/
theorem AM.check_origin {E Γ} (evaluate : RExpr E Γ .bool → AM E Γ Bool)
    (point : Point E Γ) (before : State E Γ) (receipt : Refusal E)
    (refused : ((AM.check evaluate point).run before).1 = .error (.refused receipt)) :
    (∃ after, (evaluate point.site.guard.expression).run before = (.error (.refused receipt), after)) ∨
    (∃ after, (evaluate point.site.guard.expression).run before = (.ok false, after) ∧
      receipt = ⟨Γ, point, before, after⟩) := by
  rcases h : (evaluate point.site.guard.expression).run before with ⟨result, after⟩
  simp only [AM.check, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | error why =>
    cases refused
    exact .inl ⟨after, rfl⟩
  | ok value =>
    cases value with
    | true => cases refused
    | false =>
      cases refused
      exact .inr ⟨after, rfl, rfl⟩

/-- Actual recursive Boolean evaluation, including getV, justifies creation at
a typed statement/item site. This local law does not yet prove arrival from a
whole-program root or discharge nested refusals by family induction. -/
theorem family_check_origin {E Γ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (point : Point E Γ)
    (before : State E Γ) (receipt : Refusal E)
    (refused : ((AM.check ((family G program plan n).blockCalls point.calldataKnown |>.boolean
      point.frame (point.path ++ [0]) point.calls) point).run before).1 = .error (.refused receipt)) :
    let evaluate := (family G program plan n).blockCalls point.calldataKnown |>.boolean
      point.frame (point.path ++ [0]) point.calls
    (∃ after, (evaluate point.site.guard.expression).run before = (.error (.refused receipt), after)) ∨
    (∃ after, (evaluate point.site.guard.expression).run before = (.ok false, after) ∧
      receipt = ⟨Γ, point, before, after⟩) :=
  AM.check_origin _ point before receipt refused

/-- Creation and propagation remain distinct after local-scope unwinding. -/
example {E Γ Δ} (evaluate : RExpr E Δ .bool → AM E Δ Bool) (point : Point E Δ)
    (outer : Locals E.layout Γ) (locals : Locals E.layout Δ) (state : St E) (receipt : Refusal E)
    (refused : ((AM.sub locals (AM.check evaluate point)).run (outer, state)).1 = .error (.refused receipt)) :
    (∃ after, (evaluate point.site.guard.expression).run (locals, state) = (.error (.refused receipt), after)) ∨
    (∃ after, (evaluate point.site.guard.expression).run (locals, state) = (.ok false, after) ∧
      receipt = ⟨Δ, point, (locals, state), after⟩) := by
  apply AM.check_origin evaluate point (locals, state) receipt
  rcases h : (AM.check evaluate point).run (locals, state) with ⟨result, next, after⟩
  simp only [AM.sub, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | ok value => cases refused
  | error why =>
    have same : why = .refused receipt := Except.error.inj refused
    cases same
    rfl

/-- Non-tautological guard evidence: the actual recursive Boolean evaluator
returns false at the recorded snapshots. This alone is not root reachability. -/
def GuardWitness {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (receipt : Refusal E) : Prop :=
  receipt.point.global = G ∧ receipt.point.plan = plan ∧ ∃ n,
    (((family G program plan n).blockCalls receipt.point.calldataKnown).boolean
      receipt.point.frame (receipt.point.path ++ [0]) receipt.point.calls
      receipt.point.site.guard.expression).run receipt.before = (.ok false, receipt.after)

/-- The immediate creation obligation is discharged by actual false evaluation;
nested evidence is a compositional induction hypothesis, still to be discharged
for the entire family. No such hypothesis is added to execution admission. -/
theorem family_check_guard_witness {E Γ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (site : Site E Γ) (F : Fr)
    (known : Bool) (nps : Nat) (ph : Option (Solidity.Source.Ph E)) (path : List Nat) (calls : List Decl)
    (nested : RefusalInvariant (GuardWitness G program plan)
      (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls site.guard.expression)) :
    RefusalInvariant (GuardWitness G program plan)
      (AM.check (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
        ⟨site, path, calls, G, F, nps, ph, plan, known⟩) := by
  refine RefusalInvariant.check _ _ nested ?_
  intro before after evaluation
  exact ⟨rfl, rfl, n, evaluation⟩

/-- The guard evidence survives real resource/local-scope wrappers and calldata
checks; ordinary failures of those wrappers cannot manufacture a refusal. -/
example {E Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (site : Site E Δ) (F : Fr)
    (known : Bool) (nps : Nat) (ph : Option (Solidity.Source.Ph E)) (path : List Nat) (calls : List Decl)
    (locals : Locals E.layout Δ) (ty : STy)
    (nested : RefusalInvariant (GuardWitness G program plan)
      (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls site.guard.expression)) :
    RefusalInvariant (GuardWitness G program plan)
      (AM.frame plan (AM.preflight plan (AM.withLibraryCalldata known ty
        (AM.sub (Γ := Γ) locals (AM.check
          (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
          ⟨site, path, calls, G, F, nps, ph, plan, known⟩))))) :=
  RefusalInvariant.frame plan (RefusalInvariant.preflight plan
    (RefusalInvariant.withLibraryCalldata known ty (RefusalInvariant.sub locals
      (family_check_guard_witness G program plan n site F known nps ph path calls nested))))

/-- The actual zero-horizon recursive guard cannot create or propagate refusal;
its timeout is distinct in both branches of the origin law. -/
example {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (point : Point E Γ) (before : State E Γ) (receipt : Refusal E) :
    ((AM.check (((family G program plan 0).blockCalls point.calldataKnown).boolean
      point.frame (point.path ++ [0]) point.calls) point).run before).1 ≠ .error (.refused receipt) := by
  intro refused
  rcases family_check_origin G program plan 0 point before receipt refused with
    ⟨after, evaluation⟩ | ⟨after, evaluation, _⟩
  all_goals cases evaluation

end Solidity.Source.AssumptionV2
