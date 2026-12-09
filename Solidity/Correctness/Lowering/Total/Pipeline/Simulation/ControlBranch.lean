import Solidity.Source.AssumptionV2.StatementTraversal
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-!
Exact branch executions for the if/then and if/else arms of the loop-lowering
control simulation (`Solidity.Goals.lowerLoopsCorrect`, step
w3l-control-branch-execution).

Source: the actual successor `StatementStep.branch` (reached from the closed
`family` at horizon `n+1` through `StatementBranch`) is the actual guard run at
horizon `n`, then the selected arm started at the exact post-condition locals
and state (the condition's events and logs retained), then the real scope
close. Intrinsic: `TRun.ite` (`Stmt.runC` of `.ite`) is the condition read,
the selected branch and its local drop.

`compose_total` combines both for an arbitrary result relation under local
per-guard and per-branch hypotheses, one for every pairing of guard outcomes
(including a Source timeout or refusal while the intrinsic guard decides);
`compose` specializes it to agreeing guards. No decoder, state relation,
policy or horizon abstraction is chosen here.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch

open Solidity.Source (Env RCtx STy Locals RExpr Fr Decl Glob SCtx)
open Solidity.Source.AssumptionV2 (AM Refusal StatementCalls Continuation family)
open Solidity.Source.AssumptionV2.Traversal (StatementBranch)

abbrev SrcState (E : Env) := Solidity.Source.AssumptionV2.State E []
abbrev SrcResult (E : Env) (Γ Δ : RCtx) :=
  Solidity.Source.AssumptionV2.Result E [] (Solidity.Source.Out E.layout Γ Δ)
abbrev SrcStmt (E : Env) (R : List STy) (M : Bool) (k : SCtx) (Γ Δ : RCtx) :=
  Solidity.Source.AssumptionV2.Stmt E R M k Γ Δ

/-! ## Source branch -/

section Source

variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
variable (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
  (path : List Nat) (calls : List Decl)

/-- The actual Source guard outcome: evaluation under the caller's locals, then
the actual Boolean read. A decision carries the exact post-condition locals and
state; a failure carries the exact halt and state (refusals included). -/
inductive GuardOutcome (E : Env) (Γ : RCtx) where
  | decided (b : Bool) (next : Locals E.layout Γ) (after : SrcState E)
  | failed (why : Solidity.Source.AssumptionV2.Halt E) (after : SrcState E)

/-- The guard as run by `StatementStep.branch`. -/
def guard (cond : RExpr E Γ .bool) (locals : Locals E.layout Γ) (before : SrcState E) :
    GuardOutcome E Γ :=
  match (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before with
  | (.error why, after) => .failed why after
  | (.ok (value, next), middle) =>
    match value.get with
    | .ok (.bool b) => .decided b next middle
    | .error why => .failed (.source why) middle

/-- The real Source scope close of an arm result: a normal exit restores the
caller scope (or halts with `stuck "scope"`); abrupt exits and failures pass. -/
def closeArm : SrcResult E Γ Δ → SrcResult E Γ Γ
  | (.ok out, after) =>
    match out.close with
    | .ok closed => (.ok closed, after)
    | .error why => (.error (.source why), after)
  | (.error why, after) => (.error why, after)

/-- The false arm: the actual fallthrough when absent. -/
def noArm (no : Option (SrcStmt E R M k Γ Θ)) (next : Locals E.layout Γ) (after : SrcState E) :
    SrcResult E Γ Γ :=
  match no with
  | none => (.ok (.normal next), after)
  | some no => closeArm ((ops.statement F (path ++ [2]) calls nps ph no next).run after)

/-- The selected arm from a decision. -/
def select (yes : SrcStmt E R M k Γ Δ) (no : Option (SrcStmt E R M k Γ Θ)) (b : Bool)
    (next : Locals E.layout Γ) (after : SrcState E) : SrcResult E Γ Γ :=
  if b then closeArm ((ops.statement F (path ++ [1]) calls nps ph yes next).run after)
  else noArm ops F nps ph path calls no next after

/-- The whole result from the guard outcome. -/
def outcome (yes : SrcStmt E R M k Γ Δ) (no : Option (SrcStmt E R M k Γ Θ)) :
    GuardOutcome E Γ → SrcResult E Γ Γ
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

theorem closeArm_run (action : AM E [] (Solidity.Source.Out E.layout Γ Δ)) (before : SrcState E) :
    ((action >>= fun out => AM.lift (Solidity.Source.EM.lift out.close)) :
        AM E [] (Solidity.Source.Out E.layout Γ Γ)).run before = closeArm (action.run before) := by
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
theorem guard_decided_iff (cond : RExpr E Γ .bool) (locals next : Locals E.layout Γ)
    (before after : SrcState E) (b : Bool) :
    guard ops F path calls cond locals before = .decided b next after ↔
      ∃ value, (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before =
        (.ok (value, next), after) ∧ value.get = .ok (.bool b) := by
  unfold guard
  rcases (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before with
    ⟨result, middle⟩
  cases result with
  | error why => exact Iff.intro (fun h => by cases h) (fun ⟨_, h, _⟩ => by cases h)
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
theorem branch_run (cond : RExpr E Γ .bool) (yes : SrcStmt E R M k Γ Δ)
    (no : Option (SrcStmt E R M k Γ Θ)) (locals : Locals E.layout Γ) (before : SrcState E) :
    (Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no
        locals).run before =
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
    (plan : Solidity.Source.FailureExecution.RuntimePlan) (n : Nat) (known : Bool)
    (parent : SrcStmt E R M k Γ Γ) (cond : RExpr E Γ .bool) (yes : SrcStmt E R M k Γ Δ)
    (no : Option (SrcStmt E R M k Γ Θ)) (shape : StatementBranch parent cond yes no)
    (locals : Locals E.layout Γ) (before : SrcState E) :
    ((family G program plan (n + 1)).statement F known path calls nps ph parent locals).run before =
      outcome ((family G program plan n).statementCalls known) F nps ph path calls yes no
        (guard ((family G program plan n).statementCalls known) F path calls cond locals before) := by
  have step : (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      Solidity.Source.AssumptionV2.StatementStep.branch
        ((family G program plan n).statementCalls known) F nps ph path calls cond yes no locals := by
    cases shape <;> rfl
  rw [step, branch_run]

/-- The scope close never creates a refusal. -/
theorem closeArm_refused_iff (r : SrcResult E Γ Δ) (receipt : Refusal E) :
    (closeArm r).1 = .error (.refused receipt) ↔ r.1 = .error (.refused receipt) := by
  rcases r with ⟨result, after⟩
  cases result with
  | error why => simp [closeArm]
  | ok out =>
    simp only [closeArm]
    cases out.close <;> simp

/-- Source refusal of an `if`: at the guard, or in the selected arm only (an
absent else never refuses). -/
theorem branch_refused_iff (cond : RExpr E Γ .bool) (yes : SrcStmt E R M k Γ Δ)
    (no : Option (SrcStmt E R M k Γ Θ)) (locals : Locals E.layout Γ) (before : SrcState E)
    (receipt : Refusal E) :
    ((Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no
        locals).run before).1 = .error (.refused receipt) ↔
      match guard ops F path calls cond locals before with
      | .failed why _ => why = .refused receipt
      | .decided b next after =>
        if b then ((ops.statement F (path ++ [1]) calls nps ph yes next).run after).1 =
          .error (.refused receipt)
        else ∃ no', no = some no' ∧
          ((ops.statement F (path ++ [2]) calls nps ph no' next).run after).1 =
            .error (.refused receipt) := by
  rw [branch_run]
  cases guard ops F path calls cond locals before with
  | failed why after => simp [outcome]
  | decided b next after =>
    cases b
    · cases no <;> simp [outcome, select, noArm, closeArm_refused_iff]
    · simp [outcome, select, closeArm_refused_iff]

end Source

/-! ## Intrinsic branch -/

section Intrinsic

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

/-- The actual intrinsic arm drop. -/
def dropArm {H : HTy} (h : Ext Γ Γ₁) (r : TRes (Solidity.Out C H Γ₁)) : TRes (Solidity.Out C H Γ) :=
  r.map fun o => ⟨o.st.drop h, o.ext⟩

/-- Complete result equation of `TRun.ite`, which is `Stmt.runC` of `.ite`
(`Stmt.runR_eq` transports it to the recursor run). -/
theorem ite_run (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : TStep C Γ Γ₁)
    (h₂ : Ext Γ Γ₂) (els : TStep C Γ Γ₂) (σ : State C Γ) :
    TRun.ite c h₁ thn h₂ els σ =
      match c.evalT σ with
      | .error e => .error e
      | .ok v => if boolT v then dropArm h₁ (thn σ) else dropArm h₂ (els σ) := by
  unfold TRun.ite
  cases c.evalT σ <;> rfl

/-- An absent else branch (`Prog.nil`) takes the actual fallthrough: the
unchanged state with the reflexive heap extension. -/
theorem ite_nil_false (c : Val C Γ .bool) (thn : Prog C Γ Γ₁) (σ : State C Γ)
    (v : Bool) (read : c.evalT σ = .ok v) (hv : boolT v = false) :
    Stmt.runC (.ite c thn .nil) σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  show TRun.ite c thn.ext (Prog.runC thn) Ext.refl TRun.nil σ = _
  rw [ite_run, read]
  simp only [hv, Bool.false_eq_true, if_false]
  rfl

/-- The result never depends on the unselected arm, so an arm that would
exhaust (`IntrinsicExhaustionSites.ite_exhausted_iff`) is irrelevant when not
selected. -/
theorem ite_unselected (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : TStep C Γ Γ₁)
    {Γ₃ : Ctx} (h₂ : Ext Γ Γ₂) (els : TStep C Γ Γ₂) (h₃ : Ext Γ Γ₃) (els' : TStep C Γ Γ₃)
    (σ : State C Γ) (v : Bool) (read : c.evalT σ = .ok v) (hv : boolT v = true) :
    TRun.ite c h₁ thn h₂ els σ = TRun.ite c h₁ thn h₃ els' σ := by
  simp only [ite_run, read, hv, if_true]

end Intrinsic

/-! ## Composition -/

section Compose

variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
variable {C : Contract} {Γi Γ₁ Γ₂ : Ctx}
variable (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
  (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool) (yes : SrcStmt E R M k Γ Δ)
  (no : Option (SrcStmt E R M k Γ Θ)) (locals : Locals E.layout Γ) (before : SrcState E)
  (c : Val C Γi .bool) (h₁ : Ext Γi Γ₁) (thn : TStep C Γi Γ₁) (h₂ : Ext Γi Γ₂)
  (els : TStep C Γi Γ₂) (σ : State C Γi) (Rel : SrcResult E Γ Γ → TRes (Solidity.Out C σ.H Γi) → Prop)

/-- Reusable composition, total in the guard outcomes: an arbitrary result
relation is carried to the whole `if` from local hypotheses, one per pairing of
Source and intrinsic guard outcomes, with each agreeing decision taken through
its selected arm after the real scope close and local drop. -/
theorem compose_total
    (hfail : ∀ why after e, guard ops F path calls cond locals before = .failed why after →
      c.evalT σ = .error e → Rel (.error why, after) (.error e))
    (hfailDecided : ∀ why after v, guard ops F path calls cond locals before = .failed why after →
      c.evalT σ = .ok v →
      Rel (.error why, after) (if boolT v then dropArm h₁ (thn σ) else dropArm h₂ (els σ)))
    (hdecidedFail : ∀ b next after e,
      guard ops F path calls cond locals before = .decided b next after → c.evalT σ = .error e →
      Rel (select ops F nps ph path calls yes no b next after) (.error e))
    (hcross : ∀ b next after v,
      guard ops F path calls cond locals before = .decided b next after → c.evalT σ = .ok v →
      b ≠ boolT v → Rel (select ops F nps ph path calls yes no b next after)
        (if boolT v then dropArm h₁ (thn σ) else dropArm h₂ (els σ)))
    (hyes : ∀ next after v, guard ops F path calls cond locals before = .decided true next after →
      c.evalT σ = .ok v → boolT v = true →
      Rel (closeArm ((ops.statement F (path ++ [1]) calls nps ph yes next).run after))
        (dropArm h₁ (thn σ)))
    (hno : ∀ next after v, guard ops F path calls cond locals before = .decided false next after →
      c.evalT σ = .ok v → boolT v = false →
      Rel (noArm ops F nps ph path calls no next after) (dropArm h₂ (els σ))) :
    Rel ((Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no
        locals).run before) (TRun.ite c h₁ thn h₂ els σ) := by
  rw [branch_run, ite_run]
  cases g : guard ops F path calls cond locals before with
  | failed why after =>
    cases r : c.evalT σ with
    | error e => exact hfail why after e g r
    | ok v => exact hfailDecided why after v g r
  | decided b next after =>
    cases r : c.evalT σ with
    | error e => exact hdecidedFail b next after e g r
    | ok v =>
      by_cases same : b = boolT v
      · cases b with
        | true =>
          simp only [outcome, select, if_true, ← same]
          exact hyes next after v g r same.symm
        | false =>
          simp only [outcome, select, Bool.false_eq_true, if_false, ← same]
          exact hno next after v g r same.symm
      · exact hcross b next after v g r same

/-- Local per-guard agreement: both sides decide the same Boolean, or both fail. -/
def GuardAgree (g : GuardOutcome E Γ) (i : TRes Bool) : Prop :=
  match g, i with
  | .decided b _ _, .ok b' => b = b'
  | .failed _ _, .error _ => True
  | _, _ => False

/-- `compose_total` under the local hypothesis `GuardAgree`, which discharges
the mixed obligations. -/
theorem compose
    (hguard : GuardAgree (guard ops F path calls cond locals before) ((c.evalT σ).map boolT))
    (hfail : ∀ why after e, guard ops F path calls cond locals before = .failed why after →
      c.evalT σ = .error e → Rel (.error why, after) (.error e))
    (hyes : ∀ next after, guard ops F path calls cond locals before = .decided true next after →
      Rel (closeArm ((ops.statement F (path ++ [1]) calls nps ph yes next).run after))
        (dropArm h₁ (thn σ)))
    (hno : ∀ next after, guard ops F path calls cond locals before = .decided false next after →
      Rel (noArm ops F nps ph path calls no next after) (dropArm h₂ (els σ))) :
    Rel ((Solidity.Source.AssumptionV2.StatementStep.branch ops F nps ph path calls cond yes no
        locals).run before) (TRun.ite c h₁ thn h₂ els σ) := by
  apply compose_total ops F nps ph path calls cond yes no locals before c h₁ thn h₂ els σ Rel hfail
  · intro _ _ _ g r; rw [g, r] at hguard; exact hguard.elim
  · intro _ _ _ _ g r; rw [g, r] at hguard; exact hguard.elim
  · intro _ _ _ _ g r ne; rw [g, r] at hguard; exact (ne hguard).elim
  · intro next after _ g _ _; exact hyes next after g
  · intro next after _ g _ _; exact hno next after g

end Compose

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
