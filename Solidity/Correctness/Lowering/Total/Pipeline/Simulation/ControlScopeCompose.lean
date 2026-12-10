import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScope

/-! Relation-generic scope composition. Child agreements concern complete results,
including Source journals and intrinsic heap extensions. No decoder or pipeline
admission condition is selected. Target continuations run with the body's locals
still present; use `Tgt.place_wk_run` to discharge their local agreement. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScopeCompose

open Solidity.Source Solidity.Source.EM
open ControlScope

abbrev Result (E : Env) (Γ Δ : RCtx) :=
  Except Halt (Source.Out E.layout Γ Δ) × EMState E []

section Close
variable {E : Env} {Γ Δ : RCtx} {I : Type}

/-- Transport a child agreement through the actual Source scope close. Normal
locals restore (possibly failing); break, continue, return and errors keep the
complete child state. The target result is untouched, with no local drop. -/
theorem close_compose (Child : Result E Γ Δ → I → Prop)
    (Rel : Result E Γ Γ → I → Prop) (s : Result E Γ Δ) (t : I)
    (child : Child s t)
    (normal : ∀ l y i, Child (.ok (.normal l), y) i →
      ∀ l₀, l.restore Γ = .ok l₀ → Rel (.ok (.normal l₀), y) i)
    (restoreError : ∀ l y i, Child (.ok (.normal l), y) i →
      ∀ h, l.restore Γ = .error h → Rel (.error h, y) i)
    (brk : ∀ l y i, Child (.ok (.brk l), y) i → Rel (.ok (.brk l), y) i)
    (cont : ∀ l y i, Child (.ok (.cont l), y) i → Rel (.ok (.cont l), y) i)
    (ret : ∀ l y i, Child (.ok (.ret l), y) i → Rel (.ok (.ret l), y) i)
    (error : ∀ h y i, Child (.error h, y) i → Rel (.error h, y) i) :
    Rel (Src.closeResult s) t := by
  rcases s with ⟨r, y⟩
  cases r with
  | error h => exact error h y t child
  | ok out =>
    cases out with
    | brk l => exact brk l y t child
    | cont l => exact cont l y t child
    | ret l => exact ret l y t child
    | normal l =>
      rw [Src.close_normal_eq]
      cases h : l.restore Γ with
      | ok l₀ => exact normal l y t child l₀ h
      | error e => exact restoreError l y t child e h


/-- Compose the actual block execution from the local child and close agreements.
The intrinsic block is its emitted body, with its complete result unchanged. -/
theorem block_compose {Rs : List STy} {M : Bool} {k : SCtx}
    {C : Contract} {Γi Δi : Ctx}
    (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    (b : RItems E Rs M k Γ Δ) (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E [])
    (body : Prog C Γi Δi) (σ : State C Γi)
    (Child : Result E Γ Δ → TRes (Solidity.Out C σ.H Δi) → Prop)
    (Rel : Result E Γ Γ → TRes (Solidity.Out C σ.H Δi) → Prop)
    (s : Result E Γ Δ) (t : TRes (Solidity.Out C σ.H Δi))
    (source : (execItems G F n nps ph b l plan known).run x = s)
    (target : body.run σ = t) (child : Child s t)
    (normal : ∀ l y i, Child (.ok (.normal l), y) i →
      ∀ l₀, l.restore Γ = .ok l₀ → Rel (.ok (.normal l₀), y) i)
    (restoreError : ∀ l y i, Child (.ok (.normal l), y) i →
      ∀ h, l.restore Γ = .error h → Rel (.error h, y) i)
    (brk : ∀ l y i, Child (.ok (.brk l), y) i → Rel (.ok (.brk l), y) i)
    (cont : ∀ l y i, Child (.ok (.cont l), y) i → Rel (.ok (.cont l), y) i)
    (ret : ∀ l y i, Child (.ok (.ret l), y) i → Rel (.ok (.ret l), y) i)
    (error : ∀ h y i, Child (.error h, y) i → Rel (.error h, y) i) :
    Rel ((execS G F (n + 1) nps ph (.block b) l plan known).run x) (body.run σ) := by
  rw [Src.block_run G F n nps ph b l plan known x source, target]
  exact close_compose Child Rel s t child normal restoreError brk cont ret error

end Close

section Continue
variable {E : Env} {Γ Δ Θ : RCtx} {C : Contract} {Γi Δi Θi : Ctx}
variable {σ : State C Γi}

/-- Local unchecked-scope composition, total in the child results. A successful
Source restore invokes its continuation exactly once, from the reached journal;
the intrinsic continuation runs from the complete child state, keeping its extra
locals and composing heap extensions in execution order. Mixed child outcomes
remain explicit obligations (e.g. Source timeout against target success).
`Child` may encode abrupt control by flags in a successful intrinsic state. -/
theorem unchecked_compose
    (Child : Result E Γ Δ → TRes (Solidity.Out C σ.H Δi) → Prop)
    (Rel : Result E Γ Θ → TRes (Solidity.Out C σ.H Θi) → Prop)
    (rest : Source.Locals E.layout Γ → EMState E [] → Result E Γ Θ)
    (tail : Prog C Δi Θi) (s : Result E Γ Δ) (t : TRes (Solidity.Out C σ.H Δi))
    (child : Child s t)
    (normal : ∀ l y o, Child (.ok (.normal l), y) (.ok o) →
      ∀ l₀, l.restore Γ = .ok l₀ →
      Rel (rest l₀ y) ((tail.run o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩))
    (normalError : ∀ l y e, Child (.ok (.normal l), y) (.error e) →
      ∀ l₀, l.restore Γ = .ok l₀ → Rel (rest l₀ y) (.error e))
    (restoreError : ∀ l y i, Child (.ok (.normal l), y) i →
      ∀ h, l.restore Γ = .error h → Rel (.error h, y) (Tgt.thenRest i tail))
    (brk : ∀ l y i, Child (.ok (.brk l), y) i →
      Rel (.ok (.brk l), y) (Tgt.thenRest i tail))
    (cont : ∀ l y i, Child (.ok (.cont l), y) i →
      Rel (.ok (.cont l), y) (Tgt.thenRest i tail))
    (ret : ∀ l y i, Child (.ok (.ret l), y) i →
      Rel (.ok (.ret l), y) (Tgt.thenRest i tail))
    (error : ∀ h y i, Child (.error h, y) i →
      Rel (.error h, y) (Tgt.thenRest i tail)) :
    Rel (Src.uncheckedResult rest s) (Tgt.thenRest t tail) := by
  rcases s with ⟨r, y⟩
  cases r with
  | error h => exact error h y t child
  | ok out =>
    cases out with
    | brk l => exact brk l y t child
    | cont l => exact cont l y t child
    | ret l => exact ret l y t child
    | normal l =>
      simp only [Src.uncheckedResult]
      cases h : l.restore Γ with
      | error e => exact restoreError l y t child e h
      | ok l₀ =>
        cases t with
        | error e => exact normalError l y e child l₀ h
        | ok o => exact normal l y o child l₀ h


/-- Compose the actual unchecked execution from local child-result and
continuation agreements. The child runs unchecked, the Source continuation in
`F`, and the target continuation at its actual extended local context. -/
theorem unchecked_run_compose {Rs : List STy} {M lp : Bool}
    (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    (inner : RItems E Rs M ⟨lp, true⟩ Γ Δ)
    (restItems : RItems E Rs M ⟨lp, false⟩ Γ Θ) (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E [])
    (body : Prog C Γi Δi) (tail : Prog C Δi Θi)
    (Child : Result E Γ Δ → TRes (Solidity.Out C σ.H Δi) → Prop)
    (Rel : Result E Γ Θ → TRes (Solidity.Out C σ.H Θi) → Prop)
    (s : Result E Γ Δ) (t : TRes (Solidity.Out C σ.H Δi))
    (source : (execItems G { F with checked := false } n nps ph inner l plan known).run x = s)
    (target : body.run σ = t) (child : Child s t)
    (normal : ∀ l y o, Child (.ok (.normal l), y) (.ok o) →
      ∀ l₀, l.restore Γ = .ok l₀ →
      Rel ((execItems G F n nps ph restItems l₀ plan known).run y) ((tail.run o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩))
    (normalError : ∀ l y e, Child (.ok (.normal l), y) (.error e) →
      ∀ l₀, l.restore Γ = .ok l₀ → Rel ((execItems G F n nps ph restItems l₀ plan known).run y) (.error e))
    (restoreError : ∀ l y i, Child (.ok (.normal l), y) i →
      ∀ h, l.restore Γ = .error h → Rel (.error h, y) (Tgt.thenRest i tail))
    (brk : ∀ l y i, Child (.ok (.brk l), y) i →
      Rel (.ok (.brk l), y) (Tgt.thenRest i tail))
    (cont : ∀ l y i, Child (.ok (.cont l), y) i →
      Rel (.ok (.cont l), y) (Tgt.thenRest i tail))
    (ret : ∀ l y i, Child (.ok (.ret l), y) i →
      Rel (.ok (.ret l), y) (Tgt.thenRest i tail))
    (error : ∀ h y i, Child (.error h, y) i →
      Rel (.error h, y) (Tgt.thenRest i tail)) :
    Rel ((execItems G F (n + 1) nps ph (.unchecked inner restItems) l plan known).run x)
      ((body.join tail).run σ) := by
  rw [Src.unchecked_run G F n nps ph inner restItems l plan known x source,
    Tgt.scope_run body tail σ target]
  exact unchecked_compose Child Rel _ tail s t child normal normalError restoreError brk cont ret error

end Continue

/-- Discharge a placed continuation agreement using the landed weakening law.
The agreement receives `TWkRel`, including the retained off-thinning locals,
actual lifted state, equal halt and heap extension; it must not posit a drop. -/
theorem placed_continuation {C : Contract} (p : SStmt C) {Δ : Ctx}
    (th : Thin p.Γ.ctx Δ) (τ : State C p.Γ.ctx) (d : TEnv C τ.H Δ)
    (Rel : TRes (Solidity.Out C τ.H (p.s.wk th).1) → Prop)
    (agree : ∀ r, TWkRel (p.s.wk th).2.1 (TEnv.off th d) (p.s.run τ) r → Rel r) :
    Rel ((p.s.wk th).2.2.run (τ.lift th d)) :=
  agree _ (Tgt.place_wk_run p th τ d)

/-- Actual placement and its continuation agreement together: the emitted
statement is precisely the landed `place_wk`, with no target local removal. -/
theorem place_wk_compose {C : Contract} [FreshNames] (p : SStmt C)
    (ns : List Var) (Δ : Ctx) (hne : ¬(p.Γ.ctx = Δ ∧ p.Γ.names = ns))
    {th : Thin p.Γ.ctx Δ} (hth : NCtx.thinInto p.Γ ns Δ = some th)
    (τ : State C p.Γ.ctx) (d : TEnv C τ.H Δ)
    (Rel : TRes (Solidity.Out C τ.H (p.s.wk th).1) → Prop)
    (agree : ∀ r, TWkRel (p.s.wk th).2.1 (TEnv.off th d) (p.s.run τ) r → Rel r) :
    p.place ns Δ = pure ⟨(p.s.wk th).1, (p.s.wk th).2.2⟩ ∧
      Rel ((p.s.wk th).2.2.run (τ.lift th d)) :=
  ⟨Tgt.place_wk p ns Δ hne hth, placed_continuation p th τ d Rel agree⟩

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScopeCompose
