import Solidity.Source.AssumptionV2.EventApproximation.Expressions
import Solidity.Source.AssumptionV2.EventApproximation.Runtime

/-! Successor assembly of the event-prefix comparison for the whole recursive
family. The fourteen expression and runtime arms reuse the landed successor
theorems; the four control arms (statement, items, loop, modifiers) are named
hypotheses with exactly the shape of those theorems, discharged by their owner.
No evaluator is copied and no premise is added to the closed Source evaluator. -/
namespace Solidity.Source.AssumptionV2
namespace EventSuccessor

variable {E : Env}

/-- Statement arm: every actual statement invocation of the successor at
horizon `n` approximates the one at horizon `n + 1`. -/
def StatementArm (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (first later : Family E) : Prop :=
  ∀ {R : List STy} {M : Bool} {k : SCtx} {Γ Δ : RCtx} (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E))
    (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ),
    EventApprox ((Family.successor G program plan n first).statement F known path calls nps ph s locals)
      ((Family.successor G program plan (n + 1) later).statement F known path calls nps ph s locals)

/-- Item-list arm, with the same arguments as the `items` field. -/
def ItemsArm (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (first later : Family E) : Prop :=
  ∀ {R : List STy} {M : Bool} {k : SCtx} {Γ Δ : RCtx} (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E))
    (s : Items E R M k Γ Δ) (locals : Locals E.layout Γ),
    EventApprox ((Family.successor G program plan n first).items F known path calls nps ph s locals)
      ((Family.successor G program plan (n + 1) later).items F known path calls nps ph s locals)

/-- Loop arm, with the same arguments as the `loop` field. -/
def LoopArm (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (first later : Family E) : Prop :=
  ∀ {R : List STy} {M u : Bool} {Γ Δ : RCtx} (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E))
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ),
    EventApprox ((Family.successor G program plan n first).loop F known path calls nps ph cond post body locals)
      ((Family.successor G program plan (n + 1) later).loop F known path calls nps ph cond post body locals)

/-- Modifier arm, with the same arguments as the `modifiers` field. -/
def ModifiersArm (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (first later : Family E) : Prop :=
  ∀ (F : Fr) (known : Bool) (body : RBody E) (decorated : Body body)
    (mods : List (RModInv E body.locals)) (locals : Locals E.layout body.locals)
    (bodyPath modsPath : List Nat) (calls : List Decl),
    EventApprox ((Family.successor G program plan n first).modifiers F known body decorated mods
        locals bodyPath modsPath calls)
      ((Family.successor G program plan (n + 1) later).modifiers F known body decorated mods
        locals bodyPath modsPath calls)

/-- Successor assembly: the predecessor comparison and the four named control
arms give the comparison of the successor families for every invocation. -/
theorem successor (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later)
    (hStatement : StatementArm G program plan n first later)
    (hItems : ItemsArm G program plan n first later)
    (hLoop : LoopArm G program plan n first later)
    (hModifiers : ModifiersArm G program plan n first later) :
    FamilyEventApprox (Family.successor G program plan n first)
      (Family.successor G program plan (n + 1) later) := by
  intro Γ α invocation
  cases invocation with
  | expression F known path calls e =>
    exact EventExpressions.expression ih G program plan n F known path calls e
  | pair F known path calls a b =>
    exact EventExpressions.pair ih G program plan n F known path calls a b
  | args F known path calls es =>
    exact EventExpressions.args ih G program plan n F known path calls es
  | converted F known path calls es =>
    exact EventExpressions.converted ih G program plan n F known path calls es
  | reversed F known path calls es =>
    exact EventExpressions.reversed ih G program plan n F known path calls es
  | location F known path calls l =>
    exact EventExpressions.location ih G program plan n F known path calls l
  | builtin F known path calls b es τ =>
    exact EventExpressions.builtin ih G program plan n F known path calls b es τ
  | pay F known path calls a value =>
    exact EventExpressions.pay ih G program plan n F known path calls a value
  | statement F known path calls nps ph s locals =>
    exact hStatement F known path calls nps ph s locals
  | items F known path calls nps ph s locals =>
    exact hItems F known path calls nps ph s locals
  | loop F known path calls nps ph cond post body locals =>
    exact hLoop F known path calls nps ph cond post body locals
  | modifiers F known body decorated mods locals bodyPath modsPath calls =>
    exact hModifiers F known body decorated mods locals bodyPath modsPath calls
  | internal F known path calls d values rs =>
    exact RuntimeEvent.internal G program plan n ih F known path calls d values rs
  | library F path calls d values rs =>
    exact RuntimeEvent.library G program plan n ih F path calls d values rs
  | address F path calls a value input static =>
    exact RuntimeEvent.address G program plan n ih F path calls a value input static
  | entry path calls a sender value input static c depth saved =>
    exact RuntimeEvent.entry G program plan n ih path calls a sender value input static c depth saved
  | environment path calls depth static =>
    exact RuntimeEvent.environment G program plan n ih path calls depth static
  | dispatch F path calls input =>
    exact RuntimeEvent.dispatch G program plan n ih F path calls input

/-- Actual-family step: the comparison of horizons `n` and `n + 1` and the four
control arms at those families give the comparison of `n + 1` and `n + 2`. -/
theorem family_step (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat)
    (hStatement : StatementArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (hItems : ItemsArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (hLoop : LoopArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (hModifiers : ModifiersArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (ih : FamilyEventApprox (family G program plan n) (family G program plan (n + 1))) :
    FamilyEventApprox (family G program plan (n + 1)) (family G program plan (n + 2)) :=
  successor G program plan n ih hStatement hItems hLoop hModifiers

end EventSuccessor
end Solidity.Source.AssumptionV2
