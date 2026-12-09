import Solidity.Source.AssumptionV2.StatementTraversal
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-!
Exact branch executions for the if/then and if/else arms of the loop-lowering
control simulation (`Solidity.Goals.lowerLoopsCorrect`, step
w3l-control-branch-execution).

Source side: the actual successor `Solidity.Source.AssumptionV2.StatementStep.branch` (reached from
`StatementStep.run` and the closed `family` at horizon `n+1` through
`StatementBranch`) is computed from the actual guard run at horizon `n` and the
actual selected arm run, started at the exact post-condition locals and state
(events and logs of the condition retained), followed by the real scope close.
Intrinsic side: `TRun.ite` (equal to `Stmt.runC`/`Stmt.runR` of `.ite`) is the
condition read followed by the selected branch and its local drop.

`compose` combines both under explicit per-guard and per-branch correspondence
hypotheses for an arbitrary result relation. No decoder, state relation,
policy or horizon abstraction is chosen here; mixed guard outcomes are left to
the exact equations `branch_run` and `ite_run`.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch

open Solidity.Source (Env RCtx STy Locals RExpr RVal Fr Decl Glob)
open Solidity.Source.AssumptionV2 (AM Refusal StatementCalls Continuation family)
open Solidity.Source.AssumptionV2.Traversal (StatementBranch)

/-! ## Source branch -/

section Source

variable {E : Env} {R : List STy} {M : Bool} {k : Solidity.Source.SCtx} {Γ Δ Θ : RCtx}

/-- The actual Source guard outcome: evaluation under the caller's locals, then
the actual Boolean read. A decision carries the exact post-condition locals and
state; a failure carries the exact halt and state (refusals included). -/
inductive GuardOutcome (E : Env) (Γ : RCtx) where
  | decided (b : Bool) (next : Locals E.layout Γ) (after : Solidity.Source.AssumptionV2.State E [])
  | failed (why : Solidity.Source.AssumptionV2.Halt E) (after : Solidity.Source.AssumptionV2.State E [])

/-- The guard as run by `Solidity.Source.AssumptionV2.StatementStep.branch`. -/
def guard (ops : StatementCalls E) (F : Fr) (path : List Nat) (calls : List Decl)
    (cond : RExpr E Γ .bool) (locals : Locals E.layout Γ)
    (before : Solidity.Source.AssumptionV2.State E []) : GuardOutcome E Γ :=
  match (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before with
  | (.error why, after) => .failed why after
  | (.ok (value, next), middle) =>
    match value.get with
    | .ok (.bool b) => .decided b next middle
    | .error why => .failed (.source why) middle

/-- The real Source scope close of an arm result: a normal exit restores the
caller scope (or halts with `stuck "scope"`); abrupt exits and failures pass. -/
def closeArm (r : Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Δ)) :
    Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Γ) :=
  match r with
  | (.ok out, after) =>
    match out.close with
    | .ok closed => (.ok closed, after)
    | .error why => (.error (.source why), after)
  | (.error why, after) => (.error why, after)

/-- The false arm: the actual fallthrough when absent. -/
def noArm (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ))
    (next : Locals E.layout Γ) (after : Solidity.Source.AssumptionV2.State E []) :
    Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Γ) :=
  match no with
  | none => (.ok (.normal next), after)
  | some no => closeArm ((ops.statement F (path ++ [2]) calls nps ph no next).run after)

/-- The selected arm from a decision. -/
def select (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ)) (b : Bool)
    (next : Locals E.layout Γ) (after : Solidity.Source.AssumptionV2.State E []) :
    Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Γ) :=
  if b then closeArm ((ops.statement F (path ++ [1]) calls nps ph yes next).run after)
  else noArm ops F nps ph path calls no next after

/-- The whole result from the guard outcome. -/
def outcome (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ)) :
    GuardOutcome E Γ → Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Γ)
  | .failed why after => (.error why, after)
  | .decided b next after => select ops F nps ph path calls yes no b next after

/-- A Source Boolean value is a literal: the reference constructors are
excluded by their location index. -/
theorem bool_val {D : Solidity.Source.Layout} (v : Solidity.Source.Val D .bool) :
    ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | memRef h => cases h
  | storRef h => cases h
  | cdRef h => cases h

theorem closeArm_run (action : AM E [] (Solidity.Source.Out E.layout Γ Δ))
    (before : Solidity.Source.AssumptionV2.State E []) :
    ((action >>= fun out => AM.lift (Solidity.Source.EM.lift out.close)) :
        AM E [] (Solidity.Source.Out E.layout Γ Γ)).run before =
      closeArm (action.run before) := by
  rw [AM.run_bind]
  rcases action.run before with ⟨result, after⟩
  cases result with
  | error why => rfl
  | ok out =>
    show (AM.lift (Solidity.Source.EM.lift out.close)).run after = _
    rw [AM.lift_run]
    simp only [closeArm]
    cases out.close <;> rfl

/-- Decisions are exactly the successful guard evaluations followed by a
successful read; `next` and `after` are the actual post-condition locals and
state (with the condition's events and logs). -/
theorem guard_decided_iff (ops : StatementCalls E) (F : Fr) (path : List Nat) (calls : List Decl)
    (cond : RExpr E Γ .bool) (locals next : Locals E.layout Γ)
    (before after : Solidity.Source.AssumptionV2.State E []) (b : Bool) :
    guard ops F path calls cond locals before = .decided b next after ↔
      ∃ value, (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before =
        (.ok (value, next), after) ∧ value.get = .ok (.bool b) := by
  unfold guard
  rcases (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before with
    ⟨result, middle⟩
  cases result with
  | error why =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | ok pair =>
    rcases pair with ⟨value, next'⟩
    constructor
    · intro h
      cases hget : value.get with
      | error why => simp only [hget] at h; cases h
      | ok v =>
        obtain ⟨b', rfl⟩ := bool_val v
        simp only [hget] at h
        cases h
        exact ⟨value, rfl, hget⟩
    · rintro ⟨value', h, read⟩
      cases h
      simp only [read]

/-- Complete result equation of the actual branch successor. -/
theorem branch_run (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool)
    (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ)) (locals : Locals E.layout Γ)
    (before : Solidity.Source.AssumptionV2.State E []) :
    (Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no locals).run before =
      outcome ops F nps ph path calls yes no (guard ops F path calls cond locals before) := by
  unfold Solidity.Source.AssumptionV2.StatementStep.branch guard
  rw [AM.run_bind]
  rcases (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before with
    ⟨result, middle⟩
  cases result with
  | error why => rfl
  | ok pair =>
    rcases pair with ⟨value, next⟩
    show (AM.lift (Solidity.Source.getV value) >>= _).run middle = _
    rw [AM.run_bind, AM.lift_run]
    simp only [Solidity.Source.getV]
    cases hget : value.get with
    | error why => rfl
    | ok v =>
      obtain ⟨b, rfl⟩ := bool_val v
      cases b with
      | true => exact closeArm_run _ _
      | false =>
        cases no with
        | none => rfl
        | some no => exact closeArm_run _ _

/-- The closed family at horizon `n+1` runs `if` through the guard and arms of
horizon `n`, for decorated and legacy spellings alike. -/
theorem family_branch_run (G : Glob E) (program : Solidity.Source.AssumptionV2.Program G.prog)
    (plan : Solidity.Source.FailureExecution.RuntimePlan) (n : Nat) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (nps : Nat) (ph : Option (Continuation E))
    (parent : Solidity.Source.AssumptionV2.Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
    (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ))
    (shape : StatementBranch parent cond yes no) (locals : Locals E.layout Γ)
    (before : Solidity.Source.AssumptionV2.State E []) :
    ((family G program plan (n + 1)).statement F known path calls nps ph parent locals).run before =
      outcome ((family G program plan n).statementCalls known) F nps ph path calls yes no
        (guard ((family G program plan n).statementCalls known) F path calls cond locals before) := by
  have step : (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      Solidity.Source.AssumptionV2.StatementStep.branch ((family G program plan n).statementCalls known) F nps ph path calls
        cond yes no locals := by
    cases shape <;> rfl
  rw [step, branch_run]

/-- The scope close never creates a refusal. -/
theorem closeArm_refused_iff
    (r : Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Δ))
    (receipt : Refusal E) :
    (closeArm r).1 = .error (.refused receipt) ↔ r.1 = .error (.refused receipt) := by
  rcases r with ⟨result, after⟩
  cases result with
  | error why => simp [closeArm]
  | ok out =>
    simp only [closeArm]
    cases out.close <;> simp

/-- Source refusal of an `if`: at the guard, or in the selected arm only. -/
theorem branch_refused_iff (ops : StatementCalls E) (F : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool)
    (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ)) (locals : Locals E.layout Γ)
    (before : Solidity.Source.AssumptionV2.State E []) (receipt : Refusal E) :
    ((Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no locals).run before).1 =
        .error (.refused receipt) ↔
      (∃ after, guard ops F path calls cond locals before = .failed (.refused receipt) after) ∨
      (∃ next after, guard ops F path calls cond locals before = .decided true next after ∧
        ((ops.statement F (path ++ [1]) calls nps ph yes next).run after).1 =
          .error (.refused receipt)) ∨
      (∃ no' next after, no = some no' ∧
        guard ops F path calls cond locals before = .decided false next after ∧
        ((ops.statement F (path ++ [2]) calls nps ph no' next).run after).1 =
          .error (.refused receipt)) := by
  rw [branch_run]
  cases guard ops F path calls cond locals before with
  | failed why after =>
    simp only [outcome]
    constructor
    · intro h; exact .inl ⟨after, by cases h; rfl⟩
    · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h; rfl
  | decided b next after =>
    cases b with
    | true =>
      simp only [outcome, select, if_true, closeArm_refused_iff]
      constructor
      · intro h; exact .inr (.inl ⟨next, after, rfl, h⟩)
      · rintro (⟨_, h⟩ | ⟨_, _, h, r⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h
        exact r
    | false =>
      cases no with
      | none =>
        simp only [outcome, select, noArm, Bool.false_eq_true, if_false]
        constructor
        · intro h; cases h
        · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _, _⟩) <;> cases h
      | some no =>
        simp only [outcome, select, noArm, Bool.false_eq_true, if_false, closeArm_refused_iff]
        constructor
        · intro h; exact .inr (.inr ⟨no, next, after, rfl, rfl, h⟩)
        · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, g, r⟩) <;> cases h
          cases g
          exact r

end Source

/-! ## Intrinsic branch -/

section Intrinsic

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

/-- The actual intrinsic arm drop. -/
def dropArm {H : HTy} (h : Ext Γ Γ₁) (r : TRes (Solidity.Out C H Γ₁)) : TRes (Solidity.Out C H Γ) :=
  r.map fun o => ⟨o.st.drop h, o.ext⟩

/-- Complete result equation of `TRun.ite`. -/
theorem ite_run (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : TStep C Γ Γ₁)
    (h₂ : Ext Γ Γ₂) (els : TStep C Γ Γ₂) (σ : State C Γ) :
    TRun.ite c h₁ thn h₂ els σ =
      match c.evalT σ with
      | .error e => .error e
      | .ok v => if boolT v then dropArm h₁ (thn σ) else dropArm h₂ (els σ) := by
  unfold TRun.ite
  cases c.evalT σ <;> rfl

/-- The compiled and recursor runs of `.ite` are `TRun.ite` over the branch runs. -/
theorem runC_ite (c : Val C Γ .bool) (thn : Prog C Γ Γ₁) (els : Prog C Γ Γ₂) :
    Stmt.runC (.ite c thn els) = TRun.ite c thn.ext (Prog.runC thn) els.ext (Prog.runC els) :=
  rfl

theorem runR_ite (c : Val C Γ .bool) (thn : Prog C Γ Γ₁) (els : Prog C Γ Γ₂) :
    Stmt.runR (.ite c thn els) = TRun.ite c thn.ext (Prog.runC thn) els.ext (Prog.runC els) := by
  rw [Stmt.runR_eq]; rfl

/-- An absent else branch (`Prog.nil`) takes the actual fallthrough: the
unchanged state with the reflexive heap extension. -/
theorem ite_nil_false (c : Val C Γ .bool) (thn : Prog C Γ Γ₁) (σ : State C Γ)
    (v : Bool) (read : c.evalT σ = .ok v) (hv : boolT v = false) :
    Stmt.runC (.ite c thn .nil) σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  rw [runC_ite, ite_run, read]
  simp only [hv, Bool.false_eq_true, if_false]
  rfl

/-- The result never depends on the unselected arm, so an arm that would
exhaust is irrelevant when not selected. -/
theorem ite_unselected_else (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : TStep C Γ Γ₁)
    {Γ₃ : Ctx} (h₂ : Ext Γ Γ₂) (els : TStep C Γ Γ₂) (h₃ : Ext Γ Γ₃) (els' : TStep C Γ Γ₃)
    (σ : State C Γ) (v : Bool) (read : c.evalT σ = .ok v) (hv : boolT v = true) :
    TRun.ite c h₁ thn h₂ els σ = TRun.ite c h₁ thn h₃ els' σ := by
  simp only [ite_run, read, hv, if_true]

theorem ite_unselected_then (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : TStep C Γ Γ₁)
    {Γ₃ : Ctx} (h₂ : Ext Γ Γ₂) (els : TStep C Γ Γ₂) (h₃ : Ext Γ Γ₃) (thn' : TStep C Γ Γ₃)
    (σ : State C Γ) (v : Bool) (read : c.evalT σ = .ok v) (hv : boolT v = false) :
    TRun.ite c h₁ thn h₂ els σ = TRun.ite c h₃ thn' h₂ els σ := by
  simp only [ite_run, read, hv, Bool.false_eq_true, if_false]

/-- Intrinsic exhaustion of an `if` is exhaustion of the selected arm
(re-export of `IntrinsicExhaustionSites.ite_exhausted_iff`). -/
theorem ite_exhausted_iff (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : TStep C Γ Γ₁)
    (h₂ : Ext Γ Γ₂) (els : TStep C Γ Γ₂) (σ : State C Γ) :
    TRun.ite c h₁ thn h₂ els σ = .error .exhausted ↔
      ∃ v, c.evalT σ = .ok v ∧
        (if boolT v then thn σ = .error .exhausted else els σ = .error .exhausted) :=
  IntrinsicExhaustionSites.ite_exhausted_iff c h₁ thn h₂ els σ

end Intrinsic

/-! ## Composition -/

section Compose

variable {E : Env} {R : List STy} {M : Bool} {k : Solidity.Source.SCtx} {Γ Δ Θ : RCtx}
variable {C : Contract} {Γi Γ₁ Γ₂ : Ctx}

/-- Local per-guard agreement: both sides decide the same Boolean, or both fail. -/
def GuardAgree (g : GuardOutcome E Γ) (i : TRes Bool) : Prop :=
  match g, i with
  | .decided b _ _, .ok b' => b = b'
  | .failed _ _, .error _ => True
  | _, _ => False

/-- Reusable composition: an arbitrary result relation is carried from the
guard and the selected arm (after the real scope close and local drop) to the
whole `if`. The hypotheses are local to this lemma. -/
theorem compose (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool)
    (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ)) (locals : Locals E.layout Γ)
    (before : Solidity.Source.AssumptionV2.State E [])
    (c : Val C Γi .bool) (h₁ : Ext Γi Γ₁) (thn : TStep C Γi Γ₁) (h₂ : Ext Γi Γ₂)
    (els : TStep C Γi Γ₂) (σ : State C Γi)
    (Rel : Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Γ) →
      TRes (Solidity.Out C σ.H Γi) → Prop)
    (hguard : GuardAgree (guard ops F path calls cond locals before) ((c.evalT σ).map boolT))
    (hfail : ∀ why after e, guard ops F path calls cond locals before = .failed why after →
      c.evalT σ = .error e → Rel (.error why, after) (.error e))
    (hyes : ∀ next after, guard ops F path calls cond locals before = .decided true next after →
      Rel (closeArm ((ops.statement F (path ++ [1]) calls nps ph yes next).run after))
        (dropArm h₁ (thn σ)))
    (hno : ∀ next after, guard ops F path calls cond locals before = .decided false next after →
      Rel (noArm ops F nps ph path calls no next after) (dropArm h₂ (els σ))) :
    Rel ((Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no locals).run before)
      (TRun.ite c h₁ thn h₂ els σ) := by
  rw [branch_run, ite_run]
  revert hguard hfail hyes hno
  cases g : guard ops F path calls cond locals before with
  | failed why after =>
    cases r : c.evalT σ with
    | error e => intro _ hfail _ _; exact hfail why after e rfl rfl
    | ok v => intro hguard; simp [GuardAgree, Except.map] at hguard
  | decided b next after =>
    cases r : c.evalT σ with
    | error e => intro hguard; simp [GuardAgree, Except.map] at hguard
    | ok v =>
      intro hguard _ hyes hno
      simp only [GuardAgree, Except.map] at hguard
      cases v <;> cases b <;> simp only [boolT, Bool.false_eq_true, reduceCtorEq] at hguard
      · simp only [outcome, select, boolT, Bool.false_eq_true, if_false]
        exact hno next after rfl
      · simp only [outcome, select, boolT, if_true]
        exact hyes next after rfl

/-- Arm-level form: arm relations on raw results plus the scope correspondence
of close and drop, proved once per relation by the parent. -/
theorem compose_scoped (ops : StatementCalls E) (F : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool)
    (yes : Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ)
    (no : Option (Solidity.Source.AssumptionV2.Stmt E R M k Γ Θ)) (locals : Locals E.layout Γ)
    (before : Solidity.Source.AssumptionV2.State E [])
    (c : Val C Γi .bool) (h₁ : Ext Γi Γ₁) (thn : TStep C Γi Γ₁) (h₂ : Ext Γi Γ₂)
    (els : TStep C Γi Γ₂) (σ : State C Γi)
    (Rel : Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Γ) →
      TRes (Solidity.Out C σ.H Γi) → Prop)
    (RelYes : Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Δ) →
      TRes (Solidity.Out C σ.H Γ₁) → Prop)
    (RelNo : Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Θ) →
      TRes (Solidity.Out C σ.H Γ₂) → Prop)
    (closeYes : ∀ r o, RelYes r o → Rel (closeArm r) (dropArm h₁ o))
    (closeNo : ∀ r o, RelNo r o → Rel (closeArm r) (dropArm h₂ o))
    (hguard : GuardAgree (guard ops F path calls cond locals before) ((c.evalT σ).map boolT))
    (hfail : ∀ why after e, guard ops F path calls cond locals before = .failed why after →
      c.evalT σ = .error e → Rel (.error why, after) (.error e))
    (hyes : ∀ next after, guard ops F path calls cond locals before = .decided true next after →
      RelYes ((ops.statement F (path ++ [1]) calls nps ph yes next).run after) (thn σ))
    (hno : ∀ no' next after, no = some no' →
      guard ops F path calls cond locals before = .decided false next after →
      RelNo ((ops.statement F (path ++ [2]) calls nps ph no' next).run after) (els σ))
    (hfall : ∀ next after, no = none →
      guard ops F path calls cond locals before = .decided false next after →
      Rel (.ok (.normal next), after) (dropArm h₂ (els σ))) :
    Rel ((Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no locals).run before)
      (TRun.ite c h₁ thn h₂ els σ) := by
  apply compose ops F nps ph path calls cond yes no locals before c h₁ thn h₂ els σ Rel
    hguard hfail
  · intro next after g
    exact closeYes _ _ (hyes next after g)
  · intro next after g
    cases no with
    | none => exact hfall next after rfl g
    | some no' => exact closeNo _ _ (hno no' next after rfl g)

end Compose

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
