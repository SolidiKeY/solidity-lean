import Solidity.Source.AssumptionV2.EventApproximation.Callbacks

/-! Event-prefix successor proofs for the actual recursive runtime operations. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env}

namespace RuntimeEvent

private theorem pure {Γ : RCtx} {α : Type} (value : α) :
    EventApprox (pure value : AM E Γ α) (pure value) :=
  EventApprox.refl fun _ => List.prefix_refl _

private theorem halt {Γ : RCtx} {α : Type} (why : Solidity.Source.Halt) :
    EventApprox (AM.halt why : AM E Γ α) (AM.halt why) :=
  EventApprox.refl fun _ => List.prefix_refl _

private theorem liftConst {Γ : RCtx} {α : Type} {action : Solidity.Source.EM E Γ α}
    (h : Solidity.Source.Const action) : EventApprox (AM.lift action) (AM.lift action) :=
  EventApprox.lift (Solidity.Source.Approx.of_below (Solidity.Source.Below.refl _) h h)

private theorem preflight {Γ : RCtx} {α : Type} (plan : FailureExecution.RuntimePlan)
    {first later : AM E Γ α} (h : EventApprox first later) :
    EventApprox (AM.preflight plan first) (AM.preflight plan later) := by
  cases plan with
  | none => exact h
  | some points =>
    exact EventApprox.bind
      (EventApprox.lift (Solidity.Source.Approx.refl (FailureExecution.check_grow _)))
      (fun _ => h)

private theorem liftGrow {Γ : RCtx} {α : Type} {action : Solidity.Source.EM E Γ α}
    (h : Solidity.Source.Grow action) : EventApprox (AM.lift action) (AM.lift action) :=
  EventApprox.lift (Solidity.Source.Approx.refl h)

local macro "runtime_fixed" : tactic => `(tactic| first
  | (with_reducible exact pure _)
  | (with_reducible exact halt _)
  | (with_reducible apply liftGrow; exact FailureExecution.emit_plan_grow _ _)
  | (with_reducible apply liftConst
     const_go [instanceAt_const, mark_const, credit_const, debit_const, rollbackTo_const,
       readAt_const, decodeArgs_const]
     done))

/-- Actual internal lookup and return allocation preserve event prefixes under
only the predecessor callback hypothesis, including missing-body/frame errors. -/
theorem internal (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (d : Decl) {ps : List STy}
    (values : Vals E.layout ps) (rs : List STy) :
    EventApprox ((Family.successor G program plan n first).internal F known path calls d values rs)
      ((Family.successor G program plan (n + 1) later).internal F known path calls d values rs) := by
  change EventApprox (InternalStep.run G F n known _ path d values rs)
    (InternalStep.run G F (n + 1) known _ path d values rs)
  unfold InternalStep.run
  split
  · exact halt _
  · apply EventApprox.bind (EventApprox.lift (Solidity.Source.Approx.of_below
      (zeroVals_below n rs) (zeroVals_const n rs) (zeroVals_const (n + 1) rs)))
    intro rv
    split
    · dsimp only [Family.bodyCall]
      apply EventApprox.bind
      · rename_i b hb h
        exact ih (.modifiers { F with checked := true } known b
          (program.body (G.dispatchFn F.contract d) b hb) b.mods
          (h ▸ rv.onto (values.onto (L0 E))) (path ++ [0] ++ [0])
          (path ++ [0] ++ [1]) (calls ++ [G.dispatchFn F.contract d]))
      intro locals
      apply EventApprox.bind (liftConst (Solidity.Source.Const.lift _))
      intro out
      exact pure _
    · exact halt _

/-- Instance entry keeps the actual entered frame and refusal receipt. Ordinary
completion restores the heap; revert rolls back; timeout preserves its events. -/
theorem entry (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) (path : List Nat) (calls : List Decl)
    (a sender : Roadmap.Address) (value : Roadmap.Word) (input : Roadmap.Bytes)
    (static : Bool) (contract : String) (depth : Nat) (saved : Nat × Nat × Heap E.layout) :
    EventApprox ((Family.successor G program plan n first).entry
      path calls a sender value input static contract depth saved)
      ((Family.successor G program plan (n + 1) later).entry
      path calls a sender value input static contract depth saved) := by
  dsimp only [Family.successor]
  unfold EntryStep.run
  apply EventApprox.bind
  · apply liftConst
    apply Solidity.Source.Const.modSt
    intro _
    rfl
  intro cleared
  have dispatchH := ih (.dispatch
    { this := a, sender := sender, value := value, static := static,
      contract := contract, depth := depth, cd := input } (path ++ [0]) calls input)
  simp only [Traversal.Invocation.inFamily] at dispatchH
  refine EventApprox.attempt_bind (EventApprox.frame plan dispatchH) ?_ (fun _ => ⟨rfl, rfl⟩)
  intro result
  apply EventApprox.bind
  · apply liftConst
    apply Solidity.Source.Const.modSt
    intro _
    rfl
  intro restored
  cases result with
  | ok data => exact preflight plan (pure _)
  | error why =>
    cases why with
    | timeout => exact halt _
    | stuck message => exact halt _
    | revert data =>
      apply EventApprox.bind (liftConst (rollbackTo_const saved))
      intro rolledBack
      exact preflight plan (pure _)

/-- Environment answers, credits and reentry retain actual observations and
ordered emitted events, using only the predecessor entry/environment callbacks. -/
theorem environment (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) (path : List Nat) (calls : List Decl)
    (depth : Nat) (static : Bool) :
    EventApprox ((Family.successor G program plan n first).environment path calls depth static)
      ((Family.successor G program plan (n + 1) later).environment path calls depth static) := by
  have envH := fun p depth static => ih (.environment p calls depth static)
  have entryH := fun p a sender v input static c depth saved =>
    ih (.entry p calls a sender v input static c depth saved)
  simp only [Traversal.Invocation.inFamily] at envH entryH
  dsimp only [Family.successor, EnvironmentStep.run, Family.addressCalls]
  repeat' first
    | runtime_fixed
    | exact envH _ _ _
    | exact entryH _ _ _ _ _ _ _ _ _
    | apply EventApprox.bind
    | intro value
    | split

/-- Address dispatch preserves the actual instance lookup, debit/transfer,
call event, environment observation and rollback in the production order. -/
theorem address (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) (F : Fr) (path : List Nat) (calls : List Decl)
    (a : Roadmap.Address) (value : Roadmap.Word) (input : Roadmap.Bytes) (static : Bool) :
    EventApprox ((Family.successor G program plan n first).address F path calls a value input static)
      ((Family.successor G program plan (n + 1) later).address F path calls a value input static) := by
  have envH := fun p depth static => ih (.environment p calls depth static)
  have entryH := fun p a sender v input static c depth saved =>
    ih (.entry p calls a sender v input static c depth saved)
  simp only [Traversal.Invocation.inFamily] at envH entryH
  dsimp only [Family.successor, AddressStep.run, Family.addressCalls]
  apply preflight
  repeat' first
    | runtime_fixed
    | exact envH _ _ _
    | exact entryH _ _ _ _ _ _ _ _ _
    | apply EventApprox.bind
    | intro value
    | split

/-- Library entry retains ABI checks and actual calldata, executes the internal
callback in its resource frame, and preserves ordinary cleanup versus refusal. -/
theorem library (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) (F : Fr) (path : List Nat) (calls : List Decl)
    (d : Decl) {ps : List STy} (values : Vals E.layout ps) (rs : List STy) :
    EventApprox ((Family.successor G program plan n first).library F path calls d values rs)
      ((Family.successor G program plan (n + 1) later).library F path calls d values rs) := by
  have internalH := fun p F known d {ps} (vs : Vals E.layout ps) rs =>
    ih (.internal F known p calls d vs rs)
  simp only [Traversal.Invocation.inFamily] at internalH
  dsimp only [Family.successor, LibraryStep.run]
  apply preflight
  repeat' first
    | runtime_fixed
    | exact internalH _ _ _ _ _ _
    | (with_reducible exact EventApprox.lift (Solidity.Source.Approx.of_below
        (encodeVals_below F n false values.toR)
        (encodeVals_const F n false values.toR) (encodeVals_const F (n + 1) false values.toR)))
    | apply preflight plan
    | refine EventApprox.attempt_bind (EventApprox.frame plan (internalH _ _ _ _ _ _)) ?_ ?_
    | apply EventApprox.bind
    | exact ⟨rfl, rfl⟩
    | intro value
    | split

/-- Dispatch covers named functions, getters, receive and fallback bodies with
actual lookup witnesses, input bytes, locals and return conversion at both fuels. -/
theorem dispatch (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) (F : Fr) (path : List Nat) (calls : List Decl)
    (input : Roadmap.Bytes) :
    EventApprox ((Family.successor G program plan n first).dispatch F path calls input)
      ((Family.successor G program plan (n + 1) later).dispatch F path calls input) := by
  have internalH := fun p d {ps} (vs : Vals E.layout ps) rs =>
    ih (.internal F true p calls d vs rs)
  have expressionH := fun p {τ} (e : RExpr E [] τ) => ih (.expression F true p calls e)
  have bodyH := fun p d b (found : G.prog.body d = some b) locals =>
    ih (.modifiers F true b (program.body d b found) b.mods locals
      (p ++ [0]) (p ++ [1]) (calls ++ [d]))
  simp only [Traversal.Invocation.inFamily] at internalH expressionH bodyH
  dsimp only [Family.successor, DispatchStep.run, Family.dispatchCalls, Family.bodyCall]
  repeat' first
    | runtime_fixed
    | exact internalH _ _ _ _
    | exact expressionH _ _
    | exact bodyH _ _ _ _ _
    | (with_reducible apply EventApprox.lift
       apply Solidity.Source.Approx.of_below
       · first | apply encodeVals_below | apply zeroVals_below | apply getterPath_below | apply bytesOfRV_below
       · const_go [encodeVals_const, zeroVals_const, getterPath_const, bytesOfRV_const]
         done
       · const_go [encodeVals_const, zeroVals_const, getterPath_const, bytesOfRV_const]
         done)
    | apply EventApprox.sub
    | apply EventApprox.bind
    | intro value
    | split

end RuntimeEvent
end Solidity.Source.AssumptionV2
