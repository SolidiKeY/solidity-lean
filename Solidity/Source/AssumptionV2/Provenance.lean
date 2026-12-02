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

namespace Traversal
open Solidity.Roadmap

/-- Concrete typed invocations, not arbitrary actions or callbacks. Metadata in
root inputs and initial continuations is supplied context, not an entry claim. -/
inductive Invocation (E : Env) : RCtx → Type → Type where
  | expression {Γ τ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (e : RExpr E Γ τ) : Invocation E Γ (RVal E.layout τ)
  | pair {Γ σ τ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (a : RExpr E Γ σ) (b : RExpr E Γ τ) : Invocation E Γ (RVal E.layout σ × RVal E.layout τ)
  | args {Γ τs} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (es : RArgs E Γ τs) : Invocation E Γ (RVals E.layout τs)
  | converted {Γ τs} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (es : RConvArgs E Γ τs) : Invocation E Γ (Vals E.layout τs)
  | reversed {Γ τs} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (es : RArgs E Γ τs) : Invocation E Γ (RVals E.layout τs)
  | location {Γ τ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (l : RLVal E Γ τ) : Invocation E Γ (Loc E.layout Γ τ)
  | builtin {Γ σs} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (b : Builtin) (args : RArgs E Γ σs) (τ : STy) : Invocation E Γ (RVal E.layout τ)
  | pay {Γ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (a : RExpr E Γ (.address true)) (value : RExpr E Γ (.int IntTy.u256)) : Invocation E Γ Outcome
  | statement {R M k Γ Δ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E)) (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) : Invocation E [] (Out E.layout Γ Δ)
  | items {R M k Γ Δ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E)) (s : Items E R M k Γ Δ) (locals : Locals E.layout Γ) : Invocation E [] (Out E.layout Γ Δ)
  | loop {R M u Γ Δ} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E)) (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) : Invocation E [] (Out E.layout Γ Γ)
  | modifiers (F : Fr) (known : Bool) (body : RBody E) (decorated : Body body) (mods : List (RModInv E body.locals)) (locals : Locals E.layout body.locals) (bodyPath modsPath : List Nat) (calls : List Decl) : Invocation E [] (Locals E.layout body.locals)
  | internal {ps} (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (d : Decl) (values : Vals E.layout ps) (rs : List STy) : Invocation E [] (RVal E.layout (.ret rs))
  | library {ps} (F : Fr) (path : List Nat) (calls : List Decl) (d : Decl) (values : Vals E.layout ps) (rs : List STy) : Invocation E [] (Except Bytes (Vals E.layout rs))
  | address (F : Fr) (path : List Nat) (calls : List Decl) (a : Address) (value : Word) (input : Bytes) (static : Bool) : Invocation E [] Outcome
  | entry (path : List Nat) (calls : List Decl) (a sender : Address) (value : Word) (input : Bytes) (static : Bool) (c : String) (depth : Nat) (saved : Nat × Nat × Heap E.layout) : Invocation E [] Outcome
  | environment (path : List Nat) (calls : List Decl) (depth : Nat) (static : Bool) : Invocation E [] Outcome
  | dispatch (F : Fr) (path : List Nat) (calls : List Decl) (input : Bytes) : Invocation E [] Bytes

/-- This dispatch uses the existing closed family without changing its fuel or
input data. There is no action-equality constructor that could invent a visit. -/
def Invocation.run {E Γ α} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (invocation : Invocation E Γ α) : AM E Γ α :=
  match invocation with
  | .expression F known path calls e => (family G program plan n).expression F known path calls e
  | .pair F known path calls a b => (family G program plan n).pair F known path calls a b
  | .args F known path calls es => (family G program plan n).args F known path calls es
  | .converted F known path calls es => (family G program plan n).converted F known path calls es
  | .reversed F known path calls es => (family G program plan n).reversed F known path calls es
  | .location F known path calls l => (family G program plan n).location F known path calls l
  | .builtin F known path calls b es τ => (family G program plan n).builtin F known path calls b es τ
  | .pay F known path calls a value => (family G program plan n).pay F known path calls a value
  | .statement F known path calls nps ph s locals => (family G program plan n).statement F known path calls nps ph s locals
  | .items F known path calls nps ph s locals => (family G program plan n).items F known path calls nps ph s locals
  | .loop F known path calls nps ph cond post body locals => (family G program plan n).loop F known path calls nps ph cond post body locals
  | .modifiers F known body decorated mods locals bodyPath modsPath calls => (family G program plan n).modifiers F known body decorated mods locals bodyPath modsPath calls
  | .internal F known path calls d values rs => (family G program plan n).internal F known path calls d values rs
  | .library F path calls d values rs => (family G program plan n).library F path calls d values rs
  | .address F path calls a value input static => (family G program plan n).address F path calls a value input static
  | .entry path calls a sender value input static c depth saved => (family G program plan n).entry path calls a sender value input static c depth saved
  | .environment path calls depth static => (family G program plan n).environment path calls depth static
  | .dispatch F path calls input => (family G program plan n).dispatch F path calls input

theorem Invocation.run_zero {E Γ α} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (invocation : Invocation E Γ α) (before : State E Γ) :
    (invocation.run G program plan 0).run before = (.error (.source .timeout), before) := by
  cases invocation <;> rfl

/-- A typed operation together with its actual local/global starting state. -/
structure Config (E : Env) where
  ctx : RCtx
  resultType : Type
  invocation : Invocation E ctx resultType
  fuel : Nat
  before : State E ctx

def Config.of {E Γ α} (n : Nat) (invocation : Invocation E Γ α) (before : State E Γ) : Config E :=
  ⟨Γ, α, invocation, n, before⟩

def Config.run {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (config : Config E) : Result E config.ctx config.resultType :=
  (config.invocation.run G program plan config.fuel).run config.before

def Config.Refused {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (config : Config E) (receipt : Refusal E) : Prop :=
  (config.run G program plan).1 = .error (.refused receipt)

theorem Config.refused_positive {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (config : Config E) (receipt : Refusal E) (refused : config.Refused G program plan receipt) : 0 < config.fuel := by
  cases fuel : config.fuel with
  | zero =>
    change ((config.invocation.run G program plan config.fuel).run config.before).1 = _ at refused
    rw [fuel, Invocation.run_zero] at refused
    cases refused
  | succ n => omega

/-- Shared construction of the point used by the unchanged statement/item rules. -/
def point {E Γ} (G : Glob E) (plan : FailureExecution.RuntimePlan) (F : Fr) (known : Bool) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl) (site : Site E Γ) : Point E Γ :=
  ⟨site, path, calls, G, F, nps, ph.map Continuation.erase, plan, known⟩

/-- A terminal creation rule at an actual typed assume invocation. It records
false evaluation at the predecessor horizon, not merely a returned-refusal test. -/
inductive Leaf {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Refusal E → Prop where
  | items {R M k Γ Δ} (n F known path calls nps ph) (guard : Guard E Γ) (next : Items E R M k Γ Δ)
      (locals : Locals E.layout Γ) (before : State E []) (after : State E Γ)
      (evaluation : (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls guard.expression).run
        (locals, before.2) = (.ok false, after)) :
      Leaf G program plan (Config.of (n + 1) (.items F known path calls nps ph (.assume guard next) locals) before)
        ⟨Γ, point G plan F known nps ph path calls (.items guard next), (locals, before.2), after⟩
  | statement {R M k Γ Δ} (n F known path calls nps ph) (guard : Guard E Γ) (next : Stmt E R M k Γ Δ)
      (locals : Locals E.layout Γ) (before : State E []) (after : State E Γ)
      (evaluation : (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls guard.expression).run
        (locals, before.2) = (.ok false, after)) :
      Leaf G program plan (Config.of (n + 1) (.statement F known path calls nps ph (.assume guard next) locals) before)
        ⟨Γ, point G plan F known nps ph path calls (.statement guard next), (locals, before.2), after⟩

private theorem check_sub_bind {E Γ Δ α} (evaluate : RExpr E Δ .bool → AM E Δ Bool) (site : Point E Δ)
    (locals : Locals E.layout Δ) (before : State E Γ) (after : State E Δ)
    (next : Unit × Locals E.layout Δ → AM E Γ α)
    (evaluation : (evaluate site.site.guard.expression).run (locals, before.2) = (.ok false, after)) :
    ((AM.sub locals (AM.check evaluate site) >>= next).run before) =
      (.error (.refused ⟨Δ, site, (locals, before.2), after⟩), (before.1, after.2)) := by
  rw [AM.run_bind]
  simp only [AM.sub, AM.check, ExceptT.run, ExceptT.mk] at evaluation ⊢
  rw [evaluation]

/-- Leaf evidence determines the complete result and post-state at this visit. -/
theorem Leaf.run_eq {E} {G : Glob E} {program : Program G.prog} {plan : FailureExecution.RuntimePlan}
    {config : Config E} {receipt : Refusal E} (leaf : Leaf G program plan config receipt) :
    config.run G program plan = (.error (.refused receipt), (config.before.1, receipt.after.2)) := by
  cases leaf with
  | items n F known path calls nps ph guard next locals before after evaluation =>
    exact check_sub_bind (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
      (point G plan F known nps ph path calls (.items guard next)) locals before after _ evaluation
  | statement n F known path calls nps ph guard next locals before after evaluation =>
    exact check_sub_bind (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
      (point G plan F known nps ph path calls (.statement guard next)) locals before after _ evaluation

theorem Leaf.refused {E} {G : Glob E} {program : Program G.prog} {plan : FailureExecution.RuntimePlan}
    {config : Config E} {receipt : Refusal E} (leaf : Leaf G program plan config receipt) :
    config.Refused G program plan receipt := congrArg Prod.fst leaf.run_eq


/-- Invert a bind while retaining the exact state at continuation selection. -/
theorem bind_origin {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : ((action >>= next).run before).1 = .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) ∨
    ∃ value after, action.run before = (.ok value, after) ∧
      ((next value).run after).1 = .error (.refused receipt) := by
  rw [AM.run_bind] at refused
  rcases h : action.run before with ⟨result, after⟩
  rw [h] at refused
  cases result with
  | ok value => exact .inr ⟨value, after, rfl, refused⟩
  | error why => cases refused; exact .inl rfl

theorem sub_origin {E Γ Δ α} (locals : Locals E.layout Δ) (action : AM E Δ α)
    (before : State E Γ) (receipt : Refusal E)
    (refused : ((AM.sub locals action).run before).1 = .error (.refused receipt)) :
    (action.run (locals, before.2)).1 = .error (.refused receipt) := by
  rcases h : action.run (locals, before.2) with ⟨result, after⟩
  simp only [AM.sub, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | ok value => cases refused
  | error why => cases refused; rfl

theorem boolean_origin {E Γ} (ops : BlockCalls E) (F : Fr) (path : List Nat) (calls : List Decl)
    (expression : RExpr E Γ .bool) (before : State E Γ) (receipt : Refusal E)
    (refused : ((ops.boolean F path calls expression).run before).1 = .error (.refused receipt)) :
    ((ops.expression F path calls expression).run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
      (fun value => by cases value <;> first | exact RefusalInvariant.pure _ | contradiction)) after receipt tail)

/-- The outer constructor of a sequence, including an opaque legacy wrapper.
Exposing that constructor consumes no additional horizon. -/
inductive ItemSequence {E R M k Γ Δ Θ} : Items E R M k Γ Θ →
    Stmt E R M k Γ Δ → Items E R M k Δ Θ → Prop where
  | decorated (first : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ) :
      ItemSequence (.stmt first rest) first rest
  | legacy (first : RStmt E R M k Γ Δ) (rest : RItems E R M k Δ Θ) :
      ItemSequence (.legacy (.stmt first rest)) (.legacy first) (.legacy rest)

inductive UncheckedSequence {E R M lp Γ Δ Θ} : Items E R M ⟨lp, false⟩ Γ Θ →
    Items E R M ⟨lp, true⟩ Γ Δ → Items E R M ⟨lp, false⟩ Γ Θ → Prop where
  | decorated (inner : Items E R M ⟨lp, true⟩ Γ Δ) (rest : Items E R M ⟨lp, false⟩ Γ Θ) :
      UncheckedSequence (.unchecked inner rest) inner rest
  | legacy (inner : RItems E R M ⟨lp, true⟩ Γ Δ) (rest : RItems E R M ⟨lp, false⟩ Γ Θ) :
      UncheckedSequence (.legacy (.unchecked inner rest)) (.legacy inner) (.legacy rest)

/-- All recursive children of an item invocation. Tail edges require the exact
successful execution prior; ordinary failure and abrupt control do not select
that tail. Supplied continuation metadata is retained without an entry claim. -/
inductive ItemsEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | statement {R M k Γ Δ Θ} (n F known path calls nps ph)
      (parent : Items E R M k Γ Θ) (first : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ)
      (shape : ItemSequence parent first rest) (locals : Locals E.layout Γ) (before : State E []) :
      ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph parent locals) before)
        (Config.of n (.statement F known (path ++ [0]) calls nps ph first locals) before)
  | rest {R M k Γ Δ Θ} (n F known path calls nps ph)
      (parent : Items E R M k Γ Θ) (first : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ)
      (shape : ItemSequence parent first rest) (locals : Locals E.layout Γ) (next : Locals E.layout Δ)
      (before after : State E [])
      (prior : ((family G program plan n).statement F known (path ++ [0]) calls nps ph first locals).run before =
        (.ok (.normal next), after)) :
      ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [1]) calls nps ph rest next) after)
  | unchecked {R M lp Γ Δ Θ} (n F known path calls nps ph)
      (parent : Items E R M ⟨lp, false⟩ Γ Θ) (inner : Items E R M ⟨lp, true⟩ Γ Δ)
      (rest : Items E R M ⟨lp, false⟩ Γ Θ) (shape : UncheckedSequence parent inner rest)
      (locals : Locals E.layout Γ) (before : State E []) :
      ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph parent locals) before)
        (Config.of n (.items { F with checked := false } known (path ++ [0]) calls nps ph inner locals) before)
  | uncheckedRest {R M lp Γ Δ Θ} (n F known path calls nps ph)
      (parent : Items E R M ⟨lp, false⟩ Γ Θ) (inner : Items E R M ⟨lp, true⟩ Γ Δ)
      (rest : Items E R M ⟨lp, false⟩ Γ Θ) (shape : UncheckedSequence parent inner rest)
      (locals restored : Locals E.layout Γ) (next : Locals E.layout Δ) (before after : State E [])
      (prior : ((family G program plan n).items { F with checked := false } known (path ++ [0]) calls nps ph inner locals).run before =
        (.ok (.normal next), after)) (restore : next.restore Γ = .ok restored) :
      ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph parent locals) before)
        (Config.of n (.items F known (path ++ [1]) calls nps ph rest restored) after)
  | guard {R M k Γ Δ} (n F known path calls nps ph) (guard : Guard E Γ) (next : Items E R M k Γ Δ)
      (locals : Locals E.layout Γ) (before : State E []) :
      ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph (.assume guard next) locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls guard.expression) (locals, before.2))
  | next {R M k Γ Δ} (n F known path calls nps ph) (guard : Guard E Γ) (next : Items E R M k Γ Δ)
      (locals afterLocals : Locals E.layout Γ) (before after : State E [])
      (prior : (AM.sub locals (AM.check (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
        (point G plan F known nps ph path calls (.items guard next)))).run before = (.ok ((), afterLocals), after)) :
      ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph (.assume guard next) locals) before)
        (Config.of n (.items F known (path ++ [1]) calls nps ph next afterLocals) after)

theorem ItemsEdge.fuel {E G program plan} {parent child : Config E}
    (edge : ItemsEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- At an assumption item, refusal is either this terminal creation or a refusal
in an actually selected recursive child. This is a local extraction rule. -/
theorem items_assume_origin {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph) (guard : Guard E Γ)
    (next : Items E R M k Γ Δ) (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.items F known path calls nps ph (.assume guard next) locals) before).Refused G program plan receipt) :
    Leaf G program plan (Config.of (n+1) (.items F known path calls nps ph (.assume guard next) locals) before) receipt ∨
    ∃ child, ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph (.assume guard next) locals) before) child ∧
      child.Refused G program plan receipt := by
  rcases bind_origin _ _ before receipt refused with head | ⟨⟨token, afterLocals⟩, after, prior, tail⟩
  · have checked := sub_origin locals _ before receipt head
    rcases AM.check_origin _ _ (locals, before.2) receipt checked with nested | created
    · rcases nested with ⟨after, evaluation⟩
      exact .inr ⟨_, .guard n F known path calls nps ph guard next locals before,
        boolean_origin _ _ _ _ _ _ _ (congrArg Prod.fst evaluation)⟩
    · rcases created with ⟨after, evaluation, same⟩
      subst receipt
      exact .inl (.items n F known path calls nps ph guard next locals before after evaluation)
  · cases token
    exact .inr ⟨_, .next n F known path calls nps ph guard next locals afterLocals before after prior, tail⟩


private theorem stmt_origin {E R M k Γ Δ Θ} (ops : ItemsCalls E) (F : Fr) nps ph path calls
    (first : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : ((ItemsStep.stmt ops F nps ph path calls first rest locals).run before).1 = .error (.refused receipt)) :
    ((ops.statement F (path ++ [0]) calls nps ph first locals).run before).1 = .error (.refused receipt) ∨
    ∃ next after, (ops.statement F (path ++ [0]) calls nps ph first locals).run before = (.ok (.normal next), after) ∧
      ((ops.items F (path ++ [1]) calls nps ph rest next).run after).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨out, after, prior, tail⟩
  · exact .inl head
  · cases out with
    | normal next =>
      rcases bind_origin _ _ after receipt tail with child | ⟨value, final, _, impossible⟩
      · exact .inr ⟨next, after, prior, child⟩
      · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ final receipt impossible)
    | brk _ => cases tail
    | cont _ => cases tail
    | ret _ => cases tail

private theorem restore_origin {E Γ Δ} (locals : Locals E.layout Δ) (before after : State E [])
    (restored : Locals E.layout Γ)
    (success : (AM.lift (Solidity.Source.EM.lift (locals.restore Γ))).run before = (.ok restored, after)) :
    locals.restore Γ = .ok restored ∧ after = before := by
  cases h : locals.restore Γ with
  | error why =>
    rw [h] at success
    cases success
  | ok value =>
    rw [h] at success
    cases success
    exact ⟨rfl, rfl⟩

private theorem unchecked_origin {E R M lp Γ Δ Θ} (ops : ItemsCalls E) (F : Fr) nps ph path calls
    (inner : Items E R M ⟨lp, true⟩ Γ Δ) (rest : Items E R M ⟨lp, false⟩ Γ Θ) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : ((ItemsStep.unchecked ops F nps ph path calls inner rest locals).run before).1 = .error (.refused receipt)) :
    ((ops.items { F with checked := false } (path ++ [0]) calls nps ph inner locals).run before).1 = .error (.refused receipt) ∨
    ∃ next restored after,
      (ops.items { F with checked := false } (path ++ [0]) calls nps ph inner locals).run before = (.ok (.normal next), after) ∧
      next.restore Γ = .ok restored ∧
      ((ops.items F (path ++ [1]) calls nps ph rest restored).run after).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨out, after, prior, tail⟩
  · exact .inl head
  · cases out with
    | normal next =>
      rcases bind_origin _ _ after receipt tail with impossible | ⟨restored, final, restoration, child⟩
      · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ after receipt impossible)
      · obtain ⟨restore, same⟩ := restore_origin next after final restored restoration
        subst final
        exact .inr ⟨next, restored, after, prior, restore, child⟩
    | brk _ => cases tail
    | cont _ => cases tail
    | ret _ => cases tail

private theorem sequence_origin {E R M k Γ Δ Θ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Items E R M k Γ Θ) (first : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ)
    (shape : ItemSequence parent first rest) (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.items F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((ItemsStep.stmt ((family G program plan n).itemsCalls known) F nps ph path calls first rest locals).run before).1 =
      .error (.refused receipt) := by cases shape <;> exact refused
  rcases stmt_origin _ _ _ _ _ _ _ _ _ _ _ actual with head | ⟨next, after, prior, tail⟩
  · exact ⟨_, .statement n F known path calls nps ph parent first rest shape locals before, head⟩
  · exact ⟨_, .rest n F known path calls nps ph parent first rest shape locals next before after prior, tail⟩

private theorem unchecked_sequence_origin {E R M lp Γ Δ Θ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (parent : Items E R M ⟨lp, false⟩ Γ Θ) (inner : Items E R M ⟨lp, true⟩ Γ Δ)
    (rest : Items E R M ⟨lp, false⟩ Γ Θ) (shape : UncheckedSequence parent inner rest)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.items F known path calls nps ph parent locals) before).Refused G program plan receipt) :
    ∃ child, ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph parent locals) before) child ∧
      child.Refused G program plan receipt := by
  have actual : ((ItemsStep.unchecked ((family G program plan n).itemsCalls known) F nps ph path calls inner rest locals).run before).1 =
      .error (.refused receipt) := by cases shape <;> exact refused
  rcases unchecked_origin _ _ _ _ _ _ _ _ _ _ _ actual with head | ⟨next, restored, after, prior, restore, tail⟩
  · exact ⟨_, .unchecked n F known path calls nps ph parent inner rest shape locals before, head⟩
  · exact ⟨_, .uncheckedRest n F known path calls nps ph parent inner rest shape locals restored next before after prior restore, tail⟩

/-- Complete one-step extraction for every typed item tree, including legacy
outer constructors. It does not impose a new premise on admitted programs. -/
theorem items_origin {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph) (items : Items E R M k Γ Δ)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.items F known path calls nps ph items locals) before).Refused G program plan receipt) :
    Leaf G program plan (Config.of (n+1) (.items F known path calls nps ph items locals) before) receipt ∨
    ∃ child, ItemsEdge G program plan (Config.of (n+1) (.items F known path calls nps ph items locals) before) child ∧
      child.Refused G program plan receipt := by
  cases items with
  | nil => cases refused
  | assume guard next => exact items_assume_origin G program plan n F known path calls nps ph guard next locals before receipt refused
  | stmt first rest => exact .inr (sequence_origin G program plan n F known path calls nps ph _ first rest (.decorated _ _) locals before receipt refused)
  | unchecked inner rest => exact .inr (unchecked_sequence_origin G program plan n F known path calls nps ph _ inner rest (.decorated _ _) locals before receipt refused)
  | legacy old =>
    cases old with
    | nil => cases refused
    | stmt first rest => exact .inr (sequence_origin G program plan n F known path calls nps ph _ _ _ (.legacy first rest) locals before receipt refused)
    | unchecked inner rest => exact .inr (unchecked_sequence_origin G program plan n F known path calls nps ph _ _ _ (.legacy inner rest) locals before receipt refused)


namespace Examples
variable {E : Env}

/-- An actual assignment selects the rest at the changed local state, then
that typed item creates its terminal receipt. -/
theorem mutation_then_leaf (G : Glob E) (F : Fr) (state : St E) :
    let first : Stmt E [] false .body [.bool] [.bool] := .legacy (.expr (.assign (.local .here) (.bool false)))
    let guard : Guard E [.bool] := ⟨"after-assignment", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    let child := Config.of 8 (.items F true [1] [] 0 none rest (.cons (.bool false) .nil)) (.nil, state)
    ItemsEdge G (Program.legacy G.prog) none
      (Config.of 9 (.items F true [] [] 0 none (.stmt first rest) (.cons (.bool true) .nil)) (.nil, state)) child ∧
    Leaf G (Program.legacy G.prog) none child
      ⟨[.bool], point G none F true 0 none [1] [] (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
        (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩ := by
  exact ⟨.rest 8 F true [] [] 0 none _ _ _ (.decorated _ _) _ _ _ _ rfl,
    .items 7 F true [1] [] 0 none _ _ _ _ _ rfl⟩

/-- Successful mutating assumptions select their continuation with the actual
post-guard locals, not the pre-guard locals. -/
theorem true_mutation_next (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"true-assignment", .assign (.local .here) (.bool true)⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume ⟨"next", .bool false⟩ .nil
    ItemsEdge G (Program.legacy G.prog) none
      (Config.of 9 (.items F true [] [] 0 none (.assume guard rest) (.cons (.bool false) .nil)) (.nil, state))
      (Config.of 8 (.items F true [1] [] 0 none rest (.cons (.bool true) .nil)) (.nil, state)) := by
  exact .next 8 F true [] [] 0 none _ _ _ _ _ _ rfl

/-- Unchecked completion restores the original frame and keeps mutated locals
when selecting the subsequent assumption. -/
theorem unchecked_rest (G : Glob E) (F : Fr) (state : St E) :
    let inner : Items E [] false ⟨false, true⟩ [.bool] [.bool] :=
      .stmt (.legacy (.expr (.assign (.local .here) (.bool false)))) .nil
    let rest : Items E [] false .body [.bool] [.bool] := .assume ⟨"after-unchecked", .local .here⟩ .nil
    ItemsEdge G (Program.legacy G.prog) none
      (Config.of 9 (.items F true [] [] 0 none (.unchecked inner rest) (.cons (.bool true) .nil)) (.nil, state))
      (Config.of 8 (.items F true [1] [] 0 none rest (.cons (.bool false) .nil)) (.nil, state)) := by
  exact .uncheckedRest 8 F true [] [] 0 none _ _ _ (.decorated _ _) _ _ _ _ _ rfl rfl

/-- A legacy outer wrapper does not add a horizon before the real children. -/
theorem legacy_rest (G : Glob E) (F : Fr) (state : St E) :
    let first : RStmt E [] false .body [] [] := .expr (.bool true)
    let rest : RItems E [] false .body [] [] := .nil
    ItemsEdge G (Program.legacy G.prog) none
      (Config.of 5 (.items F true [] [] 0 none (.legacy (.stmt first rest)) .nil) (.nil, state))
      (Config.of 4 (.items F true [1] [] 0 none (.legacy rest) .nil) (.nil, state)) := by
  exact .rest 4 F true [] [] 0 none _ _ _ (.legacy _ _) _ _ _ _ rfl

end Examples


/-- A consumer can descend strictly in fuel from any refusing item invocation,
without an additional premise about its syntax, placeholders or runtime input. -/
example {E R M k Γ Δ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (items : Items E R M k Γ Δ) locals before receipt
    (refused : (Config.of n (.items F known path calls nps ph items locals) before).Refused G program plan receipt) :
    0 < n ∧ (Leaf G program plan (Config.of n (.items F known path calls nps ph items locals) before) receipt ∨
      ∃ child, ItemsEdge G program plan (Config.of n (.items F known path calls nps ph items locals) before) child ∧
        child.fuel < n ∧ child.Refused G program plan receipt) := by
  have positive := Config.refused_positive G program plan _ receipt refused
  change 0 < n at positive
  refine ⟨positive, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    rcases items_origin G program plan n F known path calls nps ph items locals before receipt refused with leaf | ⟨child, edge, reached⟩
    · exact .inl leaf
    · have step := edge.fuel
      exact .inr ⟨child, edge, by change child.fuel + 1 = n + 1 at step; omega, reached⟩

/-- The selected post-assignment child actually returns its terminal receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"after-assignment", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    (Config.of 8 (.items F true [1] [] 0 none rest (.cons (.bool false) .nil)) (.nil, state)).Refused G (Program.legacy G.prog) none
      ⟨[.bool], point G none F true 0 none [1] [] (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
        (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩ :=
  (Examples.mutation_then_leaf G F state).2.refused

/-- The true-mutating guard's selected child can itself refuse, at changed locals. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"true-assignment", .assign (.local .here) (.bool true)⟩
    let nextGuard : Guard E [.bool] := ⟨"next", .bool false⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume nextGuard .nil
    ∃ child, ItemsEdge G (Program.legacy G.prog) none
      (Config.of 9 (.items F true [] [] 0 none (.assume guard rest) (.cons (.bool false) .nil)) (.nil, state)) child ∧
      child.Refused G (Program.legacy G.prog) none
        ⟨[.bool], point G none F true 0 none [1] [] (.items nextGuard (.nil : Items E [] false .body [.bool] [.bool])),
          (.cons (.bool true) .nil, state), (.cons (.bool true) .nil, state)⟩ :=
  ⟨_, Examples.true_mutation_next G F state, rfl⟩

/-- Refusal after unchecked restoration records the original frame. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let inner : Items E [] false ⟨false, true⟩ [.bool] [.bool] := .stmt (.legacy (.expr (.assign (.local .here) (.bool false)))) .nil
    let guard : Guard E [.bool] := ⟨"after-unchecked", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    ∃ child, ItemsEdge G (Program.legacy G.prog) none
      (Config.of 9 (.items F true [] [] 0 none (.unchecked inner rest) (.cons (.bool true) .nil)) (.nil, state)) child ∧
      child.Refused G (Program.legacy G.prog) none
        ⟨[.bool], point G none F true 0 none [1] [] (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
          (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩ :=
  ⟨_, Examples.unchecked_rest G F state, rfl⟩

/-- The legacy sequence's selected child completes normally at predecessor fuel. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let first : RStmt E [] false .body [] [] := .expr (.bool true)
    let rest : RItems E [] false .body [] [] := .nil
    ItemsEdge G (Program.legacy G.prog) none
      (Config.of 5 (.items F true [] [] 0 none (.legacy (.stmt first rest)) .nil) (.nil, state))
      (Config.of 4 (.items F true [1] [] 0 none (.legacy rest) .nil) (.nil, state)) ∧
    (Config.of 4 (.items F true [1] [] 0 none (.legacy rest) .nil) (.nil, state)).run G (Program.legacy G.prog) none =
      (.ok (.normal .nil), (.nil, state)) := ⟨Examples.legacy_rest G F state, rfl⟩


/-- Two recursive actions followed by pure assembly cannot create a refusal.
The second action starts with the exact first result and post-state. -/
theorem two_bind_origin {E Γ α β γ} (first : AM E Γ α) (second : α → AM E Γ β)
    (finish : α → β → γ) (before : State E Γ) (receipt : Refusal E)
    (refused : ((do let a ← first; let b ← second a; pure (finish a b)).run before).1 = .error (.refused receipt)) :
    (first.run before).1 = .error (.refused receipt) ∨
    ∃ value after, first.run before = (.ok value, after) ∧
      ((second value).run after).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, prior, tail⟩
  · exact .inl head
  · rcases bind_origin _ _ after receipt tail with child | ⟨result, final, _, impossible⟩
    · exact .inr ⟨value, after, prior, child⟩
    · cases impossible

/-- Actual pipeline-dependent operand order, with the complete successful prior
execution required before visiting the second operand. -/
inductive PairEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | legacyRight {Γ σ τ} (n F known path calls) (a : RExpr E Γ σ) (b : RExpr E Γ τ)
      (before : State E Γ) (pipeline : G.pipeline = .legacy) :
      PairEdge G program plan (Config.of (n+1) (.pair F known path calls a b) before)
        (Config.of n (.expression F known (path ++ [1]) calls b) before)
  | legacyLeft {Γ σ τ} (n F known path calls) (a : RExpr E Γ σ) (b : RExpr E Γ τ)
      (before after : State E Γ) (value : RVal E.layout τ) (pipeline : G.pipeline = .legacy)
      (prior : ((family G program plan n).expression F known (path ++ [1]) calls b).run before = (.ok value, after)) :
      PairEdge G program plan (Config.of (n+1) (.pair F known path calls a b) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) after)
  | viaIRLeft {Γ σ τ} (n F known path calls) (a : RExpr E Γ σ) (b : RExpr E Γ τ)
      (before : State E Γ) (pipeline : G.pipeline = .viaIR) :
      PairEdge G program plan (Config.of (n+1) (.pair F known path calls a b) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | viaIRRight {Γ σ τ} (n F known path calls) (a : RExpr E Γ σ) (b : RExpr E Γ τ)
      (before after : State E Γ) (value : RVal E.layout σ) (pipeline : G.pipeline = .viaIR)
      (prior : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, after)) :
      PairEdge G program plan (Config.of (n+1) (.pair F known path calls a b) before)
        (Config.of n (.expression F known (path ++ [1]) calls b) after)

theorem PairEdge.fuel {E G program plan} {parent child : Config E}
    (edge : PairEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem pair_origin {E Γ σ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (a : RExpr E Γ σ) (b : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.pair F known path calls a b) before).Refused G program plan receipt) :
    ∃ child, PairEdge G program plan (Config.of (n+1) (.pair F known path calls a b) before) child ∧
      child.Refused G program plan receipt := by
  change ((ArgumentStep.pair G.pipeline ((family G program plan n).arguments F known calls) path a b).run before).1 = _ at refused
  cases pipeline : G.pipeline with
  | legacy =>
    simp only [ArgumentStep.pair, pipeline] at refused
    rcases two_bind_origin _ _ _ before receipt refused with head | ⟨value, after, prior, tail⟩
    · exact ⟨_, .legacyRight n F known path calls a b before pipeline, head⟩
    · exact ⟨_, .legacyLeft n F known path calls a b before after value pipeline prior, tail⟩
  | viaIR =>
    simp only [ArgumentStep.pair, pipeline] at refused
    rcases two_bind_origin _ _ _ before receipt refused with head | ⟨value, after, prior, tail⟩
    · exact ⟨_, .viaIRLeft n F known path calls a b before pipeline, head⟩
    · exact ⟨_, .viaIRRight n F known path calls a b before after value pipeline prior, tail⟩

/-- Ordinary arguments visit the head expression before the remaining list. -/
inductive ArgsEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | head {Γ τ τs} (n F known path calls) (e : RExpr E Γ τ) (rest : RArgs E Γ τs) (before : State E Γ) :
      ArgsEdge G program plan (Config.of (n+1) (.args F known path calls (.cons e rest)) before)
        (Config.of n (.expression F known (path ++ [0]) calls e) before)
  | tail {Γ τ τs} (n F known path calls) (e : RExpr E Γ τ) (rest : RArgs E Γ τs)
      (before after : State E Γ) (value : RVal E.layout τ)
      (prior : ((family G program plan n).expression F known (path ++ [0]) calls e).run before = (.ok value, after)) :
      ArgsEdge G program plan (Config.of (n+1) (.args F known path calls (.cons e rest)) before)
        (Config.of n (.args F known (path ++ [1]) calls rest) after)

theorem ArgsEdge.fuel {E G program plan} {parent child : Config E}
    (edge : ArgsEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem args_origin {E Γ τs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (es : RArgs E Γ τs) before receipt
    (refused : (Config.of (n+1) (.args F known path calls es) before).Refused G program plan receipt) :
    ∃ child, ArgsEdge G program plan (Config.of (n+1) (.args F known path calls es) before) child ∧
      child.Refused G program plan receipt := by
  cases es with
  | nil => cases refused
  | cons e rest =>
    rcases two_bind_origin _ _ _ before receipt refused with head | ⟨value, after, prior, tail⟩
    · exact ⟨_, .head n F known path calls e rest before, head⟩
    · exact ⟨_, .tail n F known path calls e rest before after value prior, tail⟩

/-- Reversed arguments visit the remaining list before the head expression. -/
inductive ReversedEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | tail {Γ τ τs} (n F known path calls) (e : RExpr E Γ τ) (rest : RArgs E Γ τs) (before : State E Γ) :
      ReversedEdge G program plan (Config.of (n+1) (.reversed F known path calls (.cons e rest)) before)
        (Config.of n (.reversed F known (path ++ [1]) calls rest) before)
  | head {Γ τ τs} (n F known path calls) (e : RExpr E Γ τ) (rest : RArgs E Γ τs)
      (before after : State E Γ) (values : RVals E.layout τs)
      (prior : ((family G program plan n).reversed F known (path ++ [1]) calls rest).run before = (.ok values, after)) :
      ReversedEdge G program plan (Config.of (n+1) (.reversed F known path calls (.cons e rest)) before)
        (Config.of n (.expression F known (path ++ [0]) calls e) after)

theorem ReversedEdge.fuel {E G program plan} {parent child : Config E}
    (edge : ReversedEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem reversed_origin {E Γ τs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (es : RArgs E Γ τs) before receipt
    (refused : (Config.of (n+1) (.reversed F known path calls es) before).Refused G program plan receipt) :
    ∃ child, ReversedEdge G program plan (Config.of (n+1) (.reversed F known path calls es) before) child ∧
      child.Refused G program plan receipt := by
  cases es with
  | nil => cases refused
  | cons e rest =>
    rcases two_bind_origin _ _ _ before receipt refused with head | ⟨value, after, prior, tail⟩
    · exact ⟨_, .tail n F known path calls e rest before, head⟩
    · exact ⟨_, .head n F known path calls e rest before after value prior, tail⟩


/-- Conversion is an ordinary Source operation. The tail is selected only after
both expression evaluation and conversion/getV succeed, retaining both states. -/
inductive ConvertedEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | head {Γ σ τ τs} (n F known path calls) (e : RExpr E Γ σ)
      (compatible : σ.implicit E.isBase E.mapFree τ = true) (rest : RConvArgs E Γ τs) (before : State E Γ) :
      ConvertedEdge G program plan (Config.of (n+1) (.converted F known path calls (.cons e compatible rest)) before)
        (Config.of n (.expression F known (path ++ [0]) calls e) before)
  | tail {Γ σ τ τs} (n F known path calls) (e : RExpr E Γ σ)
      (compatible : σ.implicit E.isBase E.mapFree τ = true) (rest : RConvArgs E Γ τs)
      (before middle after : State E Γ) (value : RVal E.layout σ) (converted : Val E.layout τ)
      (prior : ((family G program plan n).expression F known (path ++ [0]) calls e).run before = (.ok value, middle))
      (conversion : (AM.lift (do getV (← convRV F n τ value))).run middle = (.ok converted, after)) :
      ConvertedEdge G program plan (Config.of (n+1) (.converted F known path calls (.cons e compatible rest)) before)
        (Config.of n (.converted F known (path ++ [1]) calls rest) after)

theorem ConvertedEdge.fuel {E G program plan} {parent child : Config E}
    (edge : ConvertedEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem converted_origin {E Γ τs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (es : RConvArgs E Γ τs) before receipt
    (refused : (Config.of (n+1) (.converted F known path calls es) before).Refused G program plan receipt) :
    ∃ child, ConvertedEdge G program plan (Config.of (n+1) (.converted F known path calls es) before) child ∧
      child.Refused G program plan receipt := by
  cases es with
  | nil => cases refused
  | cons e compatible rest =>
    rcases bind_origin _ _ before receipt refused with head | ⟨value, middle, prior, tail⟩
    · exact ⟨_, .head n F known path calls e compatible rest before, head⟩
    · rcases bind_origin _ _ middle receipt tail with impossible | ⟨converted, after, conversion, tail⟩
      · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ middle receipt impossible)
      · rcases bind_origin _ _ after receipt tail with child | ⟨values, final, _, impossible⟩
        · exact ⟨_, .tail n F known path calls e compatible rest before middle after value converted prior conversion, child⟩
        · cases impossible

/-- Consumers obtain a genuinely refusing child at exactly predecessor fuel. -/
example {E Γ σ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (a : RExpr E Γ σ) (b : RExpr E Γ τ) before receipt
    (refused : (Config.of (n+1) (.pair F known path calls a b) before).Refused G program plan receipt) :
    ∃ child, PairEdge G program plan (Config.of (n+1) (.pair F known path calls a b) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := pair_origin G program plan n F known path calls a b before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

example {E Γ τs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (es : RArgs E Γ τs) before receipt
    (refused : (Config.of (n+1) (.args F known path calls es) before).Refused G program plan receipt) :
    ∃ child, ArgsEdge G program plan (Config.of (n+1) (.args F known path calls es) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := args_origin G program plan n F known path calls es before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

example {E Γ τs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (es : RArgs E Γ τs) before receipt
    (refused : (Config.of (n+1) (.reversed F known path calls es) before).Refused G program plan receipt) :
    ∃ child, ReversedEdge G program plan (Config.of (n+1) (.reversed F known path calls es) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := reversed_origin G program plan n F known path calls es before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

example {E Γ τs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (es : RConvArgs E Γ τs) before receipt
    (refused : (Config.of (n+1) (.converted F known path calls es) before).Refused G program plan receipt) :
    ∃ child, ConvertedEdge G program plan (Config.of (n+1) (.converted F known path calls es) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := converted_origin G program plan n F known path calls es before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩


/-- Builtins select the actual argument order; primitive completion cannot
manufacture an additive refusal. -/
inductive BuiltinEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | reversed {Γ σs} (n F known path calls) (b : Builtin) (es : RArgs E Γ σs) (τ : STy) (before : State E Γ)
      (order : ((b = .addmod || b = .mulmod) && G.pipeline = .legacy) = true) :
      BuiltinEdge G program plan (Config.of (n+1) (.builtin F known path calls b es τ) before)
        (Config.of n (.reversed F known (path ++ [0]) calls es) before)
  | forward {Γ σs} (n F known path calls) (b : Builtin) (es : RArgs E Γ σs) (τ : STy) (before : State E Γ)
      (order : ¬ ((b = .addmod || b = .mulmod) && G.pipeline = .legacy) = true) :
      BuiltinEdge G program plan (Config.of (n+1) (.builtin F known path calls b es τ) before)
        (Config.of n (.args F known (path ++ [0]) calls es) before)

theorem BuiltinEdge.fuel {E G program plan} {parent child : Config E}
    (edge : BuiltinEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem builtin_origin {E Γ σs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (b : Builtin) (es : RArgs E Γ σs) (τ : STy) before receipt
    (refused : (Config.of (n+1) (.builtin F known path calls b es τ) before).Refused G program plan receipt) :
    ∃ child, BuiltinEdge G program plan (Config.of (n+1) (.builtin F known path calls b es τ) before) child ∧
      child.Refused G program plan receipt := by
  change ((BuiltinStep.run G F n ((family G program plan n).arguments F known calls) path b es τ).run before).1 = _ at refused
  unfold BuiltinStep.run at refused
  split at refused
  · rename_i order
    rcases bind_origin _ _ before receipt refused with head | ⟨values, after, _, impossible⟩
    · exact ⟨_, .reversed n F known path calls b es τ before order, head⟩
    · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ after receipt impossible)
  · rename_i order
    rcases bind_origin _ _ before receipt refused with head | ⟨values, after, _, impossible⟩
    · exact ⟨_, .forward n F known path calls b es τ before order, head⟩
    · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ after receipt impossible)

example {E Γ σs} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (b : Builtin) (es : RArgs E Γ σs) (τ : STy) before receipt
    (refused : (Config.of (n+1) (.builtin F known path calls b es τ) before).Refused G program plan receipt) :
    ∃ child, BuiltinEdge G program plan (Config.of (n+1) (.builtin F known path calls b es τ) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := builtin_origin G program plan n F known path calls b es τ before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩


/-- Legacy order mutates the caller local on the right, then the actual callee
on the left refuses in its entered empty local frame. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let base := { G with pipeline := .legacy }
    let source := FamilyExamples.calleeGlob base
    let program := FamilyExamples.calleeProgram base
    let call : RExpr E [.bool] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let assign : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let child := Config.of 8 (.expression F true [0] [] call) (.cons (.bool true) .nil, state)
    PairEdge source program none
      (Config.of 9 (.pair F true [] [] call assign) (.cons (.bool false) .nil, state)) child ∧
    child.run source program none = (.error (.refused ⟨[],
      point source none { F with checked := true } true 0 none [0,1,0,0] [FamilyExamples.calleeDecl]
        (.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] [])),
      (.nil, state), (.nil, state)⟩), (.cons (.bool true) .nil, state)) := by
  refine ⟨.legacyLeft 8 F true [] [] _ _ _ _ (.val (.bool true)) rfl ?_, ?_⟩ <;> rfl

/-- ViaIR order mutates on the left before the actual callee on the right. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let base := { G with pipeline := .viaIR }
    let source := FamilyExamples.calleeGlob base
    let program := FamilyExamples.calleeProgram base
    let call : RExpr E [.bool] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let assign : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let child := Config.of 8 (.expression F true [1] [] call) (.cons (.bool true) .nil, state)
    PairEdge source program none
      (Config.of 9 (.pair F true [] [] assign call) (.cons (.bool false) .nil, state)) child ∧
    child.run source program none = (.error (.refused ⟨[],
      point source none { F with checked := true } true 0 none [1,1,0,0] [FamilyExamples.calleeDecl]
        (.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] [])),
      (.nil, state), (.nil, state)⟩), (.cons (.bool true) .nil, state)) := by
  refine ⟨.viaIRRight 8 F true [] [] _ _ _ _ (.val (.bool true)) rfl ?_, ?_⟩ <;> rfl

/-- Forward lists select the remaining list at the mutated state. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let base := { G with pipeline := .legacy }
    let assign : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let rest : RArgs E [.bool] [.bool] := .cons (.local .here) .nil
    ArgsEdge base (Program.legacy base.prog) none
      (Config.of 9 (.args F true [] [] (.cons assign rest)) (.cons (.bool false) .nil, state))
      (Config.of 8 (.args F true [1] [] rest) (.cons (.bool true) .nil, state)) := by
  exact .tail 8 F true [] [] _ _ _ _ (.val (.bool true)) rfl

/-- Reverse lists evaluate their tail before selecting the head at its changed state. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let base := { G with pipeline := .legacy }
    let head : RExpr E [.bool] .bool := .local .here
    let rest : RArgs E [.bool] [.bool] := .cons (.assign (.local .here) (.bool true)) .nil
    ReversedEdge base (Program.legacy base.prog) none
      (Config.of 9 (.reversed F true [] [] (.cons head rest)) (.cons (.bool false) .nil, state))
      (Config.of 8 (.expression F true [0] [] head) (.cons (.bool true) .nil, state)) := by
  exact .head 8 F true [] [] _ _ _ _ (.cons (.val (.bool true)) .nil) rfl

/-- Literal conversion supplies the additional successful prefix for the tail. -/
example {E} (G : Glob E) (F : Fr) (state : State E []) :
    let rest : RConvArgs E [] [] := .nil
    ConvertedEdge G (Program.legacy G.prog) none
      (Config.of 5 (.converted F true [] [] (.cons (τ := .bool) (.bool true) rfl rest)) state)
      (Config.of 4 (.converted F true [1] [] rest) state) := by
  exact .tail 4 F true [] [] _ rfl _ state state state (.val (.bool true)) (.bool true) rfl rfl

end Traversal

end Solidity.Source.AssumptionV2
