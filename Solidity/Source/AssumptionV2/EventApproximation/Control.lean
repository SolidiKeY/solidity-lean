import Solidity.Source.AssumptionV2.EventApproximation.Callbacks

/-! Event-prefix preservation for the actual control successor operations. -/
namespace Solidity.Source.AssumptionV2

namespace EventControl
open Solidity.Source
variable {E : Env} {Γ : RCtx} {α : Type}

private theorem pure (value : α) :
    EventApprox (Pure.pure value : AM E Γ α) (Pure.pure value) :=
  EventApprox.refl (fun _ => List.prefix_refl _)

private theorem lift_fixed {action : Solidity.Source.EM E Γ α}
    (grows : Solidity.Source.Grow action) :
    EventApprox (AM.lift action) (AM.lift action) :=
  EventApprox.lift (Solidity.Source.Approx.refl grows)

private theorem cb_expression {first later : Family E} (h : FamilyEventApprox first later)
    {Γ τ} F known path calls (e : RExpr E Γ τ) :
    EventApprox (first.expression F known path calls e) (later.expression F known path calls e) :=
  h (.expression F known path calls e)

private theorem cb_statement {first later : Family E} (h : FamilyEventApprox first later)
    {R M k Γ Δ} F known path calls nps ph (s : Stmt E R M k Γ Δ) locals :
    EventApprox (first.statement F known path calls nps ph s locals)
      (later.statement F known path calls nps ph s locals) :=
  h (.statement F known path calls nps ph s locals)

private theorem cb_items {first later : Family E} (h : FamilyEventApprox first later)
    {R M k Γ Δ} F known path calls nps ph (s : Items E R M k Γ Δ) locals :
    EventApprox (first.items F known path calls nps ph s locals)
      (later.items F known path calls nps ph s locals) :=
  h (.items F known path calls nps ph s locals)

private theorem cb_loop {first later : Family E} (h : FamilyEventApprox first later)
    {R M u Γ Δ} F known path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals :
    EventApprox (first.loop F known path calls nps ph cond post body locals)
      (later.loop F known path calls nps ph cond post body locals) :=
  h (.loop F known path calls nps ph cond post body locals)

private theorem cb_modifiers {first later : Family E} (h : FamilyEventApprox first later)
    F known b decorated mods locals bodyPath modsPath calls :
    EventApprox (first.modifiers F known b decorated mods locals bodyPath modsPath calls)
      (later.modifiers F known b decorated mods locals bodyPath modsPath calls) :=
  h (.modifiers F known b decorated mods locals bodyPath modsPath calls)

private theorem cb_converted {first later : Family E} (h : FamilyEventApprox first later)
    {Γ ps} F known path calls (args : RConvArgs E Γ ps) :
    EventApprox (first.converted F known path calls args) (later.converted F known path calls args) :=
  h (.converted F known path calls args)

private theorem cb_library {first later : Family E} (h : FamilyEventApprox first later)
    F path calls decl {ps} (values : Vals E.layout ps) rs :
    EventApprox (first.library F path calls decl values rs) (later.library F path calls decl values rs) :=
  h (.library F path calls decl values rs)

private theorem cb_address {first later : Family E} (h : FamilyEventApprox first later)
    F path calls a value input static :
    EventApprox (first.address F path calls a value input static) (later.address F path calls a value input static) :=
  h (.address F path calls a value input static)

/-- The actual loop step preserves completed child results and states.
Only normal completion and continue reach the post expression and recurrence;
break and return retain their selected exit and the body's actual exit locals. -/
theorem loop {first later : Family E} (h : FamilyEventApprox first later)
    {R : List STy} {M u : Bool} {Δ : RCtx}
    (F : Fr) (known : Bool) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) :
    EventApprox (ForStep.run (first.forCalls known) F nps ph path calls cond post body locals)
      (ForStep.run (later.forCalls known) F nps ph path calls cond post body locals) := by
  simp only [Family.forCalls, Family.blockCalls, ForStep.run]
  repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact lift_fixed (Solidity.Source.getV_grow _))
    | (with_reducible exact lift_fixed (Solidity.Source.Grow.lift _))
    | (with_reducible exact EventApprox.sub _ (cb_expression h _ known _ _ _))
    | (with_reducible exact cb_statement h _ known _ _ _ _ _ _)
    | (with_reducible exact cb_loop h _ known _ _ _ _ _ _ _ _)
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

private theorem boolean {first later : Family E} (h : FamilyEventApprox first later)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (e : RExpr E Γ .bool) :
    EventApprox ((first.blockCalls known).boolean F path calls e)
      ((later.blockCalls known).boolean F path calls e) := by
  simp only [Family.blockCalls, BlockCalls.boolean]
  apply EventApprox.bind (cb_expression h F known path calls e)
  intro value
  apply EventApprox.bind (lift_fixed (Solidity.Source.getV_grow value))
  intro value
  cases value <;> first | exact pure _ | contradiction

private theorem items_stmt {first later : Family E} (h : FamilyEventApprox first later)
    {R M k Δ Θ} (F : Fr) (known : Bool) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (s : Stmt E R M k Γ Δ)
    (rest : Items E R M k Δ Θ) (locals : Locals E.layout Γ) :
    EventApprox (ItemsStep.stmt (first.itemsCalls known) F nps ph path calls s rest locals)
      (ItemsStep.stmt (later.itemsCalls known) F nps ph path calls s rest locals) := by
  simp only [Family.blockCalls, Family.itemsCalls, ItemsStep.stmt]
  repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact lift_fixed (Solidity.Source.Grow.lift _))
    | (with_reducible exact cb_statement h _ known _ _ _ _ _ _)
    | (with_reducible exact cb_items h _ known _ _ _ _ _ _)
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

private theorem items_unchecked {first later : Family E} (h : FamilyEventApprox first later)
    {R M lp Δ Θ} (F : Fr) (known : Bool) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (inner : Items E R M ⟨lp, true⟩ Γ Δ)
    (rest : Items E R M ⟨lp, false⟩ Γ Θ) (locals : Locals E.layout Γ) :
    EventApprox (ItemsStep.unchecked (first.itemsCalls known) F nps ph path calls inner rest locals)
      (ItemsStep.unchecked (later.itemsCalls known) F nps ph path calls inner rest locals) := by
  simp only [Family.blockCalls, Family.itemsCalls, ItemsStep.unchecked]
  repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact lift_fixed (Solidity.Source.Grow.lift _))
    | (with_reducible exact cb_items h _ known _ _ _ _ _ _)
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

/-- Item recursion preserves assumption receipts and passes the actual successful
child locals to the selected continuation, including unchecked scope exit. -/
theorem items {first later : Family E} (h : FamilyEventApprox first later)
    {R M k Δ} (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (xs : Items E R M k Γ Δ) (locals : Locals E.layout Γ) :
    EventApprox (ItemsStep.run G F nps ph plan known (first.itemsCalls known) path calls xs locals)
      (ItemsStep.run G F nps ph plan known (later.itemsCalls known) path calls xs locals) := by
  cases xs with
  | legacy old =>
    cases old with
    | nil => exact pure _
    | stmt s rest => exact items_stmt h _ _ _ _ _ _ _ _ _
    | unchecked inner rest => exact items_unchecked h _ _ _ _ _ _ _ _ _
  | nil => exact pure _
  | stmt s rest => exact items_stmt h _ _ _ _ _ _ _ _ _
  | unchecked inner rest => exact items_unchecked h _ _ _ _ _ _ _ _ _
  | assume guard next =>
    simp only [Family.blockCalls, Family.itemsCalls, ItemsStep.run]
    apply EventApprox.bind
    · apply EventApprox.sub
      apply EventApprox.check
      exact boolean h _ _ _ _ _
    · intro after
      exact cb_items h _ known _ _ _ _ _ _

private theorem halt (why : Solidity.Source.Halt) :
    EventApprox (AM.halt why : AM E Γ α) (AM.halt why) :=
  EventApprox.refl (fun _ => List.prefix_refl _)

private theorem lift_const_below {a b : Solidity.Source.EM E Γ α}
    (h : Solidity.Source.Below a b) (ca : Solidity.Source.Const a)
    (cb : Solidity.Source.Const b) : EventApprox (AM.lift a) (AM.lift b) :=
  EventApprox.lift (Solidity.Source.Approx.of_below h ca cb)

private theorem placeholder {first later : Family E} (h : FamilyEventApprox first later)
    (pipeline : Roadmap.Pipeline) (n : Nat) (F : Fr) (known : Bool)
    (ph : Option (Continuation E)) (locals : Locals E.layout Γ) :
    EventApprox (PlaceholderStep.run pipeline n (first.resume F known) ph locals)
      (PlaceholderStep.run pipeline (n + 1) (later.resume F known) ph locals) := by
  cases ph <;> simp only [ Family.resume, PlaceholderStep.run]
  all_goals repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact halt _)
    | (with_reducible exact lift_fixed Grow.st)
    | (with_reducible exact lift_fixed (Grow.modSt _ (fun _ => List.prefix_refl _)))
    | (with_reducible exact cb_modifiers h _ known _ _ _ _ _ _ _)
    | (with_reducible exact lift_const_below (zeroInner_below _ _ _) (zeroInner_const _ _ _) (zeroInner_const _ _ _))
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

private theorem statement_old {first later : Family E} (h : FamilyEventApprox first later)
    {R M k Δ} (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (known : Bool) (path : List Nat) (calls : List Decl)
    (s : RStmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    EventApprox (StatementStep.old G F n nps ph (first.statementCalls known) path calls s locals)
      (StatementStep.old G F (n + 1) nps ph (later.statementCalls known) path calls s locals) := by
  cases s
  case placeholder eq =>
    cases eq
    exact placeholder h G.pipeline n F known ph locals
  all_goals simp only [Family.blockCalls, Family.itemsCalls,
    Family.statementCalls, StatementStep.old, StatementStep.block, StatementStep.branch,
    StatementStep.whileLoop, StatementStep.doWhile, StatementStep.forLoop,
    StatementStep.tryLibrary, StatementStep.tryCall, AM.lift_bind]
  all_goals repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact halt _)
    | (with_reducible exact lift_fixed (Grow.lift _))
    | (with_reducible exact lift_fixed (getV_grow _))
    | (with_reducible exact lift_fixed (heapBytes_grow _))
    | (with_reducible exact lift_fixed (allocRef_grow _))
    | (with_reducible exact lift_fixed (instanceAt_grow _ _))
    | (with_reducible exact lift_fixed Grow.st)
    | (with_reducible exact lift_fixed (Grow.modSt _ (fun _ => List.prefix_refl _)))
    | (with_reducible exact cb_expression h _ known _ _ _)
    | (with_reducible exact cb_statement h _ known _ _ _ _ _ _)
    | (with_reducible exact cb_items h _ known _ _ _ _ _ _)
    | (with_reducible exact cb_loop h _ known _ _ _ _ _ _ _ _)
    | (with_reducible exact cb_converted h _ known _ _ _)
    | (with_reducible exact cb_library h _ _ _ _ _ _)
    | (with_reducible exact cb_address h _ _ _ _ _ _ _)
    | (with_reducible exact lift_const_below (zeroVal_below _ _) (zeroVal_const _ _) (zeroVal_const _ _))
    | (with_reducible exact lift_const_below (convRV_below _ _ _ _) (convRV_const _ _ _ _) (convRV_const _ _ _ _))
    | (with_reducible exact lift_const_below (pushVals_below _ _ _ _ _) (pushVals_const _ _ _ _ _) (pushVals_const _ _ _ _ _))
    | (with_reducible exact lift_const_below (encodeVals_below _ _ _ _) (encodeVals_const _ _ _ _) (encodeVals_const _ _ _ _))
    | apply EventApprox.sub
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

/-- The statement successor retains completed results, exact refusals and
selected branches. Timeouts retain the event-prefix relation at their actual state. -/
theorem statement {first later : Family E} (h : FamilyEventApprox first later)
    {R M k Δ} (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    EventApprox (StatementStep.run G F n nps ph plan known (first.statementCalls known) path calls s locals)
      (StatementStep.run G F (n + 1) nps ph plan known (later.statementCalls known) path calls s locals) := by
  cases s
  case legacy s => exact statement_old h G F n nps ph known path calls s locals
  case assume guard next =>
    simp only [Family.blockCalls, Family.itemsCalls, Family.statementCalls, StatementStep.run]
    apply EventApprox.bind
    · apply EventApprox.sub
      apply EventApprox.check
      exact boolean h _ _ _ _ _
    · intro after
      exact cb_statement h _ known _ _ _ _ _ _
  all_goals simp only [Family.blockCalls, Family.itemsCalls,
    Family.statementCalls, StatementStep.run, StatementStep.block, StatementStep.branch,
    StatementStep.whileLoop, StatementStep.doWhile, StatementStep.forLoop,
    StatementStep.tryLibrary, StatementStep.tryCall, AM.lift_bind]
  all_goals repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact halt _)
    | (with_reducible exact lift_fixed (Grow.lift _))
    | (with_reducible exact lift_fixed (getV_grow _))
    | (with_reducible exact lift_fixed (allocRef_grow _))
    | (with_reducible exact lift_fixed (instanceAt_grow _ _))
    | (with_reducible exact lift_fixed Grow.st)
    | (with_reducible exact cb_expression h _ known _ _ _)
    | (with_reducible exact cb_statement h _ known _ _ _ _ _ _)
    | (with_reducible exact cb_items h _ known _ _ _ _ _ _)
    | (with_reducible exact cb_loop h _ known _ _ _ _ _ _ _ _)
    | (with_reducible exact cb_converted h _ known _ _ _)
    | (with_reducible exact cb_library h _ _ _ _ _ _)
    | (with_reducible exact cb_address h _ _ _ _ _ _ _)
    | (with_reducible exact lift_const_below (encodeVals_below _ _ _ _) (encodeVals_const _ _ _ _) (encodeVals_const _ _ _ _))
    | apply EventApprox.sub
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

/-- Actual modifier execution, including the saved function locals, retained
placeholder continuation, ordinary timeout cleanup and refusal before cleanup. -/
theorem modifiers {first later : Family E} (h : FamilyEventApprox first later)
    (G : Glob E) (F : Fr) (program : Program G.prog) (known : Bool)
    (b : RBody E) (decorated : Body b) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    EventApprox (ModifierStep.run G F program (first.modifierCalls F known calls)
      b decorated mods locals bodyPath modsPath calls)
      (ModifierStep.run G F program (later.modifierCalls F known calls)
      b decorated mods locals bodyPath modsPath calls) := by
  cases mods <;> simp only [ Family.modifierCalls, ModifierStep.run]
  all_goals repeat' first
    | (with_reducible exact pure _)
    | (with_reducible exact halt _)
    | (with_reducible exact lift_fixed (Grow.lift _))
    | (with_reducible exact lift_fixed Grow.st)
    | (with_reducible exact lift_fixed (Grow.modSt _ (fun _ => List.prefix_refl _)))
    | (with_reducible exact cb_items h _ known _ _ _ _ _ _)
    | (with_reducible exact EventApprox.sub _ (cb_converted h _ known _ _ _))
    | (with_reducible apply EventApprox.attempt_bind (cb_items h _ known _ _ _ _ _ _))
    | exact ⟨rfl, rfl⟩
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split

/-- Control fields of the successor, ready for the closed family induction.
The hypothesis remains solely the common open callback comparison. -/
structure ControlEventApprox (first later : Family E) : Prop where
  statement : ∀ {R M k Γ Δ} F known path calls nps ph (s : Stmt E R M k Γ Δ) locals,
    EventApprox (first.statement F known path calls nps ph s locals)
      (later.statement F known path calls nps ph s locals)
  items : ∀ {R M k Γ Δ} F known path calls nps ph (s : Items E R M k Γ Δ) locals,
    EventApprox (first.items F known path calls nps ph s locals)
      (later.items F known path calls nps ph s locals)
  loop : ∀ {R M u Γ Δ} F known path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals,
    EventApprox (first.loop F known path calls nps ph cond post body locals)
      (later.loop F known path calls nps ph cond post body locals)
  modifiers : ∀ F known b decorated mods locals bodyPath modsPath calls,
    EventApprox (first.modifiers F known b decorated mods locals bodyPath modsPath calls)
      (later.modifiers F known b decorated mods locals bodyPath modsPath calls)

theorem successor {first later : Family E} (h : FamilyEventApprox first later)
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat) :
    ControlEventApprox (Family.successor G program plan n first)
      (Family.successor G program plan (n + 1) later) where
  statement F known path calls nps ph s locals := statement h G F n nps ph plan known path calls s locals
  items F known path calls nps ph s locals := items h G F nps ph plan known path calls s locals
  loop F known path calls nps ph cond post body locals := loop h F known nps ph path calls cond post body locals
  modifiers F known b decorated mods locals bodyPath modsPath calls :=
    modifiers h G F program known b decorated mods locals bodyPath modsPath calls

/-- info: 'Solidity.Source.AssumptionV2.EventControl.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop
/-- info: 'Solidity.Source.AssumptionV2.EventControl.items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms items
/-- info: 'Solidity.Source.AssumptionV2.EventControl.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms statement
/-- info: 'Solidity.Source.AssumptionV2.EventControl.modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modifiers
/-- info: 'Solidity.Source.AssumptionV2.EventControl.successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successor

end EventControl
end Solidity.Source.AssumptionV2
