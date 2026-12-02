import Solidity.Source.AssumptionV2.Recursive

/-! Compositional refusal evidence. These laws retain actual intermediate states
and distinguish propagation from creation by a false guard. The whole-family
guard-witness invariant is proved; root-to-site/runtime-entry derivations remain
a separate obligation. -/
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

/-- Simultaneous refusal invariant over every original and decorated input.
No cleanliness, termination or callback premise restricts admitted executions. -/
structure FamilyRefusalInvariant {E} (P : Refusal E → Prop) (ops : Family E) : Prop where
  expression : ∀ {Γ τ} F known path calls (e : RExpr E Γ τ), RefusalInvariant P (ops.expression F known path calls e)
  pair : ∀ {Γ σ τ} F known path calls (a : RExpr E Γ σ) (b : RExpr E Γ τ), RefusalInvariant P (ops.pair F known path calls a b)
  args : ∀ {Γ τs} F known path calls (es : RArgs E Γ τs), RefusalInvariant P (ops.args F known path calls es)
  converted : ∀ {Γ τs} F known path calls (es : RConvArgs E Γ τs), RefusalInvariant P (ops.converted F known path calls es)
  reversed : ∀ {Γ τs} F known path calls (es : RArgs E Γ τs), RefusalInvariant P (ops.reversed F known path calls es)
  location : ∀ {Γ τ} F known path calls (l : RLVal E Γ τ), RefusalInvariant P (ops.location F known path calls l)
  builtin : ∀ {Γ σs} F known path calls b (args : RArgs E Γ σs) τ, RefusalInvariant P (ops.builtin F known path calls b args τ)
  pay : ∀ {Γ} F known path calls (a : RExpr E Γ (.address true)) value, RefusalInvariant P (ops.pay F known path calls a value)
  statement : ∀ {R M k Γ Δ} F known path calls nps ph (s : Stmt E R M k Γ Δ) locals,
    RefusalInvariant P (ops.statement F known path calls nps ph s locals)
  items : ∀ {R M k Γ Δ} F known path calls nps ph (s : Items E R M k Γ Δ) locals,
    RefusalInvariant P (ops.items F known path calls nps ph s locals)
  loop : ∀ {R M u Γ Δ} F known path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals,
    RefusalInvariant P (ops.loop F known path calls nps ph cond post body locals)
  modifiers : ∀ F known b decorated mods locals bodyPath modsPath calls,
    RefusalInvariant P (ops.modifiers F known b decorated mods locals bodyPath modsPath calls)
  internal : ∀ {ps} F known path calls d (values : Vals E.layout ps) rs, RefusalInvariant P (ops.internal F known path calls d values rs)
  library : ∀ {ps} F path calls d (values : Vals E.layout ps) rs, RefusalInvariant P (ops.library F path calls d values rs)
  address : ∀ F path calls a value input static, RefusalInvariant P (ops.address F path calls a value input static)
  entry : ∀ path calls a sender value input static c depth saved, RefusalInvariant P (ops.entry path calls a sender value input static c depth saved)
  environment : ∀ path calls depth static, RefusalInvariant P (ops.environment path calls depth static)
  dispatch : ∀ F path calls input, RefusalInvariant P (ops.dispatch F path calls input)

namespace FamilyRefusalInvariant
variable {E : Env} {P : Refusal E → Prop} {ops : Family E}

theorem zero : FamilyRefusalInvariant P (Family.zero (E := E)) := by
  constructor <;> intros <;> exact RefusalInvariant.halt .timeout

theorem arguments (h : FamilyRefusalInvariant P ops) (F : Fr) (known : Bool) (calls : List Decl)
    {Γ α} (path : List Nat) (request : ArgumentRequest E Γ α) :
    RefusalInvariant P (ops.arguments F known calls path request) := by
  cases request <;> first | exact h.expression _ _ _ _ _ | exact h.args _ _ _ _ _ |
    exact h.converted _ _ _ _ _ | exact h.reversed _ _ _ _ _

local macro "refusal_go" h:ident : tactic => `(tactic|
  repeat' first
    | (with_reducible exact RefusalInvariant.pure _)
    | (with_reducible exact RefusalInvariant.lift _)
    | (with_reducible exact RefusalInvariant.halt _)
    | exact ($h).arguments _ _ _ _ _
    | exact ($h).expression _ _ _ _ _
    | exact ($h).pair _ _ _ _ _ _
    | exact ($h).args _ _ _ _ _
    | exact ($h).converted _ _ _ _ _
    | exact ($h).reversed _ _ _ _ _
    | exact ($h).location _ _ _ _ _
    | exact ($h).builtin _ _ _ _ _ _ _
    | exact ($h).pay _ _ _ _ _ _
    | exact ($h).statement _ _ _ _ _ _ _ _
    | exact ($h).items _ _ _ _ _ _ _ _
    | exact ($h).loop _ _ _ _ _ _ _ _ _ _
    | exact ($h).modifiers _ _ _ _ _ _ _ _ _
    | exact ($h).internal _ _ _ _ _ _ _
    | exact ($h).library _ _ _ _ _ _
    | exact ($h).address _ _ _ _ _ _ _
    | exact ($h).entry _ _ _ _ _ _ _ _ _ _
    | exact ($h).environment _ _ _ _
    | exact ($h).dispatch _ _ _ _
    | (with_reducible refine RefusalInvariant.withLibraryCalldata _ _ ?_)
    | (with_reducible refine RefusalInvariant.preflight _ ?_)
    | (with_reducible refine RefusalInvariant.frame _ ?_)
    | (with_reducible refine RefusalInvariant.sub _ ?_)
    | (with_reducible refine RefusalInvariant.attempt ?_)
    | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
    | split)

theorem pair_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) {Γ σ τ} (a : RExpr E Γ σ) (b : RExpr E Γ τ) :
    RefusalInvariant P (ArgumentStep.pair G.pipeline (ops.arguments F known calls) path a b) := by
  cases G.pipeline <;> simp only [ArgumentStep.pair] <;> refusal_go h

theorem args_step (h : FamilyRefusalInvariant P ops) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) {Γ τs} (es : RArgs E Γ τs) :
    RefusalInvariant P (ArgumentStep.args (ops.arguments F known calls) path es) := by
  cases es <;> simp only [ArgumentStep.args] <;> refusal_go h

theorem converted_step (h : FamilyRefusalInvariant P ops) (F : Fr) (n : Nat) (known : Bool)
    (path : List Nat) (calls : List Decl) {Γ τs} (es : RConvArgs E Γ τs) :
    RefusalInvariant P (ArgumentStep.converted F n (ops.arguments F known calls) path es) := by
  cases es <;> simp only [ArgumentStep.converted] <;> refusal_go h

theorem reversed_step (h : FamilyRefusalInvariant P ops) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) {Γ τs} (es : RArgs E Γ τs) :
    RefusalInvariant P (ArgumentStep.reversed (ops.arguments F known calls) path es) := by
  cases es <;> simp only [ArgumentStep.reversed] <;> refusal_go h

theorem location_step (h : FamilyRefusalInvariant P ops) (F : Fr) (n : Nat) (known : Bool)
    (path : List Nat) (calls : List Decl) {Γ τ} (l : RLVal E Γ τ) :
    RefusalInvariant P (ArgumentStep.location F n (ops.arguments F known calls) path l) := by
  cases l <;> simp only [ArgumentStep.location] <;> refusal_go h

private theorem expression_part0 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr)
    (n : Nat) (known : Bool) (path : List Nat) (calls : List Decl) {Γ τ} (e : RExpr E Γ τ)
    (part : 0 ≤ e.ctorIdx ∧ e.ctorIdx < 12) :
    RefusalInvariant P (ExpressionStep.run G F n known (ops.expressionCalls F known calls) path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at part; omega) | (simp only [ExpressionStep.run, Family.expressionCalls])
  all_goals refusal_go h

private theorem expression_part1 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr)
    (n : Nat) (known : Bool) (path : List Nat) (calls : List Decl) {Γ τ} (e : RExpr E Γ τ)
    (part : 12 ≤ e.ctorIdx ∧ e.ctorIdx < 24) :
    RefusalInvariant P (ExpressionStep.run G F n known (ops.expressionCalls F known calls) path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at part; omega) | (simp only [ExpressionStep.run, Family.expressionCalls])
  all_goals refusal_go h

private theorem expression_part2 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr)
    (n : Nat) (known : Bool) (path : List Nat) (calls : List Decl) {Γ τ} (e : RExpr E Γ τ)
    (part : 24 ≤ e.ctorIdx ∧ e.ctorIdx < 36) :
    RefusalInvariant P (ExpressionStep.run G F n known (ops.expressionCalls F known calls) path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at part; omega) | (simp only [ExpressionStep.run, Family.expressionCalls])
  all_goals refusal_go h

private theorem expression_part3 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr)
    (n : Nat) (known : Bool) (path : List Nat) (calls : List Decl) {Γ τ} (e : RExpr E Γ τ)
    (part : 36 ≤ e.ctorIdx ∧ e.ctorIdx < 60) :
    RefusalInvariant P (ExpressionStep.run G F n known (ops.expressionCalls F known calls) path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at part; omega) | (simp only [ExpressionStep.run, Family.expressionCalls])
  all_goals refusal_go h

theorem expression_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr)
    (n : Nat) (known : Bool) (path : List Nat) (calls : List Decl) {Γ τ} (e : RExpr E Γ τ) :
    RefusalInvariant P (ExpressionStep.run G F n known (ops.expressionCalls F known calls) path e) := by
  by_cases h0 : e.ctorIdx < 12
  · exact expression_part0 h G F n known path calls e (by omega)
  by_cases h1 : e.ctorIdx < 24
  · exact expression_part1 h G F n known path calls e (by omega)
  by_cases h2 : e.ctorIdx < 36
  · exact expression_part2 h G F n known path calls e (by omega)
  have h3 : e.ctorIdx < 60 := by cases e <;> simp only [RExpr.ctorIdx] <;> omega
  exact expression_part3 h G F n known path calls e (by omega)


theorem builtin_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) (n : Nat)
    (known : Bool) (path : List Nat) (calls : List Decl) {Γ σs} b (args : RArgs E Γ σs) τ :
    RefusalInvariant P (BuiltinStep.run G F n (ops.arguments F known calls) path b args τ) := by
  simp only [BuiltinStep.run]
  refusal_go h

theorem pay_step (h : FamilyRefusalInvariant P ops) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) {Γ} (a : RExpr E Γ (.address true)) value :
    RefusalInvariant P (PaymentStep.run (ops.expressionCalls F known calls) path a value) := by
  simp only [PaymentStep.run, Family.expressionCalls]
  refusal_go h

theorem internal_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (F : Fr) (n : Nat) (known : Bool) (path : List Nat) (calls : List Decl) d {ps} (vs : Vals E.layout ps) rs :
    RefusalInvariant P (InternalStep.run G F n known (ops.bodyCall G program calls) path d vs rs) := by
  simp only [InternalStep.run, Family.bodyCall]
  refusal_go h

theorem library_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) (n : Nat)
    (plan : FailureExecution.RuntimePlan) (path : List Nat) (calls : List Decl) d {ps} (vs : Vals E.layout ps) rs :
    RefusalInvariant P (LibraryStep.run G F n plan
      (fun child frame known decl _ values result => ops.internal frame known child calls decl values result) path d vs rs) := by
  simp only [LibraryStep.run]
  refine RefusalInvariant.preflight _ ?_
  split
  · exact RefusalInvariant.pure _
  · split
    · exact RefusalInvariant.halt _
    · refusal_go h

theorem address_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (path : List Nat) (calls : List Decl) a value input static :
    RefusalInvariant P (AddressStep.run G F plan (ops.addressCalls calls) path a value input static) := by
  simp only [AddressStep.run, Family.addressCalls]
  refusal_go h

theorem entry_step (h : FamilyRefusalInvariant P ops) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (calls : List Decl) a sender value input static c depth saved :
    RefusalInvariant P (EntryStep.run plan (fun child F input => ops.dispatch F child calls input)
      path a sender value input static c depth saved) := by
  simp only [EntryStep.run]
  refusal_go h

theorem environment_step (h : FamilyRefusalInvariant P ops) (G : Glob E)
    (plan : FailureExecution.RuntimePlan) (path : List Nat) (calls : List Decl) depth static :
    RefusalInvariant P (EnvironmentStep.run G plan (ops.addressCalls calls) path depth static) := by
  simp only [EnvironmentStep.run, Family.addressCalls]
  refusal_go h

theorem modifiers_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (F : Fr) (known : Bool) (b : RBody E) (decorated : Body b) mods locals bodyPath modsPath calls :
    RefusalInvariant P (ModifierStep.run G F program (ops.modifierCalls F known calls)
      b decorated mods locals bodyPath modsPath calls) := by
  simp only [ModifierStep.run, Family.modifierCalls]
  refusal_go h

theorem loop_step (h : FamilyRefusalInvariant P ops) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) nps ph {R M u Γ Δ} cond post
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals :
    RefusalInvariant P (ForStep.run (ops.forCalls known) F nps ph path calls cond post body locals) := by
  simp only [ForStep.run, Family.forCalls, Family.blockCalls]
  refusal_go h

theorem placeholder_step (h : FamilyRefusalInvariant P ops) (F : Fr) (known : Bool)
    (pipeline : Roadmap.Pipeline) (n : Nat) (ph : Option (Continuation E)) {Γ} (locals : Locals E.layout Γ) :
    RefusalInvariant P (PlaceholderStep.run pipeline n (ops.resume F known) ph locals) := by
  simp only [PlaceholderStep.run, Family.resume]
  refusal_go h

local macro "dispatch_refusal_go" h:ident : tactic => `(tactic|
  repeat' first
    | exact ($h).expression _ _ _ _ _
    | exact ($h).internal _ _ _ _ _ _ _
    | exact ($h).modifiers _ _ _ _ _ _ _ _ _
    | (with_reducible exact RefusalInvariant.pure _)
    | (with_reducible exact RefusalInvariant.lift _)
    | (with_reducible exact RefusalInvariant.halt _)
    | (with_reducible refine RefusalInvariant.sub _ ?_)
    | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
    | split)

private theorem dispatch_named (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (F : Fr) (n : Nat) (path : List Nat) (calls : List Decl) (input : Roadmap.Bytes) (d : Decl) (fn : G.pickFn F input = some d) (nonempty : input.isEmpty = false) :
    RefusalInvariant P (DispatchStep.run G F n (ops.dispatchCalls G program F calls) path input) := by
  simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, fn, nonempty]
  dispatch_refusal_go h

private theorem dispatch_absent (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (F : Fr) (n : Nat) (path : List Nat) (calls : List Decl) (input : Roadmap.Bytes) (fn : G.pickFn F input = none) :
    RefusalInvariant P (DispatchStep.run G F n (ops.dispatchCalls G program F calls) path input) := by
  simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, fn]
  dispatch_refusal_go h

private theorem dispatch_empty (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (F : Fr) (n : Nat) (path : List Nat) (calls : List Decl) (input : Roadmap.Bytes) (d : Decl) (fn : G.pickFn F input = some d) (empty : input.isEmpty = true) :
    RefusalInvariant P (DispatchStep.run G F n (ops.dispatchCalls G program F calls) path input) := by
  simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, fn, empty]
  dispatch_refusal_go h

theorem dispatch_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (F : Fr) (n : Nat) (path : List Nat) (calls : List Decl) (input : Roadmap.Bytes) :
    RefusalInvariant P (DispatchStep.run G F n (ops.dispatchCalls G program F calls) path input) := by
  cases fn : G.pickFn F input with
  | none => exact dispatch_absent h G program F n path calls input fn
  | some d => cases hi : input.isEmpty with
    | false => exact dispatch_named h G program F n path calls input d fn hi
    | true => exact dispatch_empty h G program F n path calls input d fn hi


/-- Creation obligation for an open family; actual-family induction proves it
from the predecessor evaluation rather than restricting the input program. -/
def GuardCreation (P : Refusal E → Prop) (G : Glob E) (plan : FailureExecution.RuntimePlan) (ops : Family E) : Prop :=
  ∀ {Γ} (F : Fr) known nps ph path calls (site : Site E Γ) before after,
    (((ops.blockCalls known).boolean F (path ++ [0]) calls) site.guard.expression).run before = (.ok false, after) →
    P ⟨Γ, ⟨site, path, calls, G, F, nps, ph, plan, known⟩, before, after⟩

theorem boolean (h : FamilyRefusalInvariant P ops) (F : Fr) known path calls {Γ} (e : RExpr E Γ .bool) :
    RefusalInvariant P ((ops.blockCalls known).boolean F path calls e) := by
  simp only [BlockCalls.boolean, Family.blockCalls]
  refusal_go h

theorem check_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (plan : FailureExecution.RuntimePlan)
    (created : GuardCreation P G plan ops) (F : Fr) known nps ph path calls {Γ} (site : Site E Γ) :
    RefusalInvariant P (AM.check ((ops.blockCalls known).boolean F (path ++ [0]) calls)
      ⟨site, path, calls, G, F, nps, ph, plan, known⟩) :=
  RefusalInvariant.check _ _ (h.boolean F known (path ++ [0]) calls site.guard.expression)
    (created F known nps ph path calls site)

theorem items_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) nps ph
    (plan : FailureExecution.RuntimePlan) known (created : GuardCreation P G plan ops)
    path calls {R M k Γ Δ} (items : Items E R M k Γ Δ) locals :
    RefusalInvariant P (ItemsStep.run G F nps ph plan known (ops.itemsCalls known) path calls items locals) := by
  cases items
  case assume guard next =>
    simp only [ItemsStep.run]
    refine RefusalInvariant.bind (RefusalInvariant.sub locals
      (h.check_step G plan created F known nps (ph.map Continuation.erase) path calls (.items guard next))) ?_
    intro after
    exact h.items F known (path ++ [1]) calls nps ph next after.2
  all_goals simp only [ItemsStep.run, ItemsStep.stmt, ItemsStep.unchecked, Family.itemsCalls, Family.blockCalls]
  all_goals refusal_go h

local macro "statement_refusal_go" h:ident : tactic => `(tactic|
  repeat' first
    | exact ($h).expression _ _ _ _ _
    | exact ($h).statement _ _ _ _ _ _ _ _
    | exact ($h).items _ _ _ _ _ _ _ _
    | exact ($h).loop _ _ _ _ _ _ _ _ _ _
    | exact ($h).converted _ _ _ _ _
    | exact ($h).library _ _ _ _ _ _
    | exact ($h).address _ _ _ _ _ _ _
    | (with_reducible exact RefusalInvariant.pure _)
    | (with_reducible exact RefusalInvariant.lift _)
    | (with_reducible exact RefusalInvariant.halt _)
    | (with_reducible refine RefusalInvariant.sub _ ?_)
    | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
    | split)

private theorem old_part0 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) n nps ph known
    path calls {R M k Γ Δ} (s : RStmt E R M k Γ Δ) locals (part : 0 ≤ s.ctorIdx ∧ s.ctorIdx < 8) :
    RefusalInvariant P (StatementStep.old G F n nps ph (ops.statementCalls known) path calls s locals) := by
  cases s <;> first | (exfalso; simp only [RStmt.ctorIdx] at part; omega) | skip
  all_goals first
    | (with_reducible exact h.placeholder_step F known G.pipeline n ph locals)
    | (simp only [StatementStep.old, StatementStep.block, StatementStep.branch, StatementStep.whileLoop,
        StatementStep.doWhile, StatementStep.forLoop, StatementStep.tryLibrary, StatementStep.tryCall,
        Family.statementCalls, Family.itemsCalls, Family.blockCalls])
  all_goals first | exact h.placeholder_step F known G.pipeline n ph locals | statement_refusal_go h

private theorem old_part1 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) n nps ph known
    path calls {R M k Γ Δ} (s : RStmt E R M k Γ Δ) locals (part : 8 ≤ s.ctorIdx ∧ s.ctorIdx < 16) :
    RefusalInvariant P (StatementStep.old G F n nps ph (ops.statementCalls known) path calls s locals) := by
  cases s <;> first | (exfalso; simp only [RStmt.ctorIdx] at part; omega) | skip
  all_goals first
    | (with_reducible exact h.placeholder_step F known G.pipeline n ph locals)
    | (simp only [StatementStep.old, StatementStep.block, StatementStep.branch, StatementStep.whileLoop,
        StatementStep.doWhile, StatementStep.forLoop, StatementStep.tryLibrary, StatementStep.tryCall,
        Family.statementCalls, Family.itemsCalls, Family.blockCalls])
  all_goals first | exact h.placeholder_step F known G.pipeline n ph locals | statement_refusal_go h

private theorem old_part2 (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) n nps ph known
    path calls {R M k Γ Δ} (s : RStmt E R M k Γ Δ) locals (part : 16 ≤ s.ctorIdx ∧ s.ctorIdx < 32) :
    RefusalInvariant P (StatementStep.old G F n nps ph (ops.statementCalls known) path calls s locals) := by
  cases s <;> first | (exfalso; simp only [RStmt.ctorIdx] at part; omega) | skip
  all_goals first
    | (with_reducible exact h.placeholder_step F known G.pipeline n ph locals)
    | (simp only [StatementStep.old, StatementStep.block, StatementStep.branch, StatementStep.whileLoop,
        StatementStep.doWhile, StatementStep.forLoop, StatementStep.tryLibrary, StatementStep.tryCall,
        Family.statementCalls, Family.itemsCalls, Family.blockCalls])
  all_goals first | exact h.placeholder_step F known G.pipeline n ph locals | statement_refusal_go h

theorem old_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) n nps ph known
    path calls {R M k Γ Δ} (s : RStmt E R M k Γ Δ) locals :
    RefusalInvariant P (StatementStep.old G F n nps ph (ops.statementCalls known) path calls s locals) := by
  by_cases h0 : s.ctorIdx < 8
  · exact old_part0 h G F n nps ph known path calls s locals (by omega)
  by_cases h1 : s.ctorIdx < 16
  · exact old_part1 h G F n nps ph known path calls s locals (by omega)
  have h2 : s.ctorIdx < 32 := by cases s <;> simp only [RStmt.ctorIdx] <;> omega
  exact old_part2 h G F n nps ph known path calls s locals (by omega)

theorem statement_step (h : FamilyRefusalInvariant P ops) (G : Glob E) (F : Fr) n nps ph
    (plan : FailureExecution.RuntimePlan) known (created : GuardCreation P G plan ops)
    path calls {R M k Γ Δ} (s : Stmt E R M k Γ Δ) locals :
    RefusalInvariant P (StatementStep.run G F n nps ph plan known (ops.statementCalls known) path calls s locals) := by
  cases s
  case legacy s => exact h.old_step G F n nps ph known path calls s locals
  case assume guard next =>
    simp only [StatementStep.run]
    refine RefusalInvariant.bind (RefusalInvariant.sub locals
      (h.check_step G plan created F known nps (ph.map Continuation.erase) path calls (.statement guard next))) ?_
    intro after
    exact h.statement F known (path ++ [1]) calls nps ph next after.2
  all_goals simp only [StatementStep.run, StatementStep.block, StatementStep.branch, StatementStep.whileLoop,
    StatementStep.doWhile, StatementStep.forLoop, StatementStep.tryLibrary, StatementStep.tryCall,
    Family.statementCalls, Family.itemsCalls, Family.blockCalls]
  all_goals first | exact h.placeholder_step F known G.pipeline n ph locals | statement_refusal_go h


/-- All eighteen successor obligations are discharged, with creation separated
from propagation. The actual family below supplies creation from its own guard. -/
theorem successor (h : FamilyRefusalInvariant P ops) (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (created : GuardCreation P G plan ops) :
    FamilyRefusalInvariant P (Family.successor G program plan n ops) where
  expression F known path calls e := h.expression_step G F n known path calls e
  pair F known path calls a b := h.pair_step G F known path calls a b
  args F known path calls es := h.args_step F known path calls es
  converted F known path calls es := h.converted_step F n known path calls es
  reversed F known path calls es := h.reversed_step F known path calls es
  location F known path calls l := h.location_step F n known path calls l
  builtin F known path calls b args τ := h.builtin_step G F n known path calls b args τ
  pay F known path calls a value := h.pay_step F known path calls a value
  statement F known path calls nps ph s locals := h.statement_step G F n nps ph plan known created path calls s locals
  items F known path calls nps ph s locals := h.items_step G F nps ph plan known created path calls s locals
  loop F known path calls nps ph cond post body locals := h.loop_step F known path calls nps ph cond post body locals
  modifiers F known b decorated mods locals bodyPath modsPath calls := h.modifiers_step G program F known b decorated mods locals bodyPath modsPath calls
  internal F known path calls d vs rs := h.internal_step G program F n known path calls d vs rs
  library F path calls d vs rs := h.library_step G F n plan path calls d vs rs
  address F path calls a value input static := h.address_step G F plan path calls a value input static
  entry path calls a sender value input static c depth saved := h.entry_step plan path calls a sender value input static c depth saved
  environment path calls depth static := h.environment_step G plan path calls depth static
  dispatch F path calls input := h.dispatch_step G program F n path calls input

end FamilyRefusalInvariant

/-- Every actual-family refusal carries a genuine false-guard evaluation at its
recorded local/global snapshots. No callback or program-admission premise remains.
Root-to-site/runtime-entry traversal is a separate, still open obligation. -/
theorem family_guard_witness {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) :
    FamilyRefusalInvariant (GuardWitness G program plan) (family G program plan n) := by
  induction n with
  | zero => exact FamilyRefusalInvariant.zero
  | succ n ih =>
    refine ih.successor G program plan n ?_
    intro Γ F known nps ph path calls site before after evaluation
    exact ⟨rfl, rfl, n, evaluation⟩

/-- All typed item inputs, arbitrary decorated initial continuations, runtime
plans, calldata flags and states are retained in the exported receipt law. -/
theorem family_items_guard_witness {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) known path calls nps ph
    (items : Items E R M k Γ Δ) locals (state : State E []) (receipt : Refusal E)
    (refused : (((family G program plan n).items F known path calls nps ph items locals).run state).1 =
      .error (.refused receipt)) : GuardWitness G program plan receipt :=
  (family_guard_witness G program plan n).items F known path calls nps ph items locals state receipt refused

/-- Refusal evidence identifies the actual guard result and preserves the
interrupted snapshots, even when the enclosing item computation unwinds locals. -/
example {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) known path calls nps ph
    (items : Items E R M k Γ Δ) locals (state : State E []) (receipt : Refusal E)
    (refused : (((family G program plan n).items F known path calls nps ph items locals).run state).1 =
      .error (.refused receipt)) :
    receipt.point.global = G ∧ receipt.point.plan = plan ∧ ∃ fuel,
      (((family G program plan fuel).blockCalls receipt.point.calldataKnown).boolean
        receipt.point.frame (receipt.point.path ++ [0]) receipt.point.calls
        receipt.point.site.guard.expression).run receipt.before = (.ok false, receipt.after) :=
  family_items_guard_witness G program plan n F known path calls nps ph items locals state receipt refused

/-- The universal receipt law applies after the actual loop mutation. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false ⟨true, false⟩ [.bool] [.bool] := .nil
    let point : Point E [.bool] := ⟨.items (FamilyExamples.loopGuard E) next,
      [0, 1, 0, 1], [], G, F, 0, none, none, true⟩
    let atGuard : State E [.bool] := (.cons (.bool false) .nil, state)
    GuardWitness G (Program.legacy G.prog) none ⟨[.bool], point, atGuard, atGuard⟩ := by
  exact family_items_guard_witness G (Program.legacy G.prog) none 12 F true [] [] 0 none
    (FamilyExamples.loopItems E) (.cons (.bool true) .nil) (.nil, state) _
    (congrArg Prod.fst (FamilyExamples.loop_refusal G F state))

/-- The same invariant follows refusal through the real typed callee entry. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items (FamilyExamples.calleeGuard E) next, [1, 0, 0],
      [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G, { F with checked := true }, 0, none, none, true⟩
    GuardWitness (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
      ⟨[], point, (.nil, state), (.nil, state)⟩ := by
  exact (family_guard_witness (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none 8).expression
    F true [] [] (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))
    (.nil, state) _ (congrArg Prod.fst (FamilyExamples.callee_refusal G F state))

end Solidity.Source.AssumptionV2
