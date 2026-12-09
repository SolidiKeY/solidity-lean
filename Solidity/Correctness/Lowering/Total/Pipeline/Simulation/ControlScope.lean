import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
import Solidity.Syntax.Checked
import Solidity.Source.Hoare

/-! # Scope executions for the loop-lowering simulation (w3l-control-scope-execution)

Decoder- and relation-independent complete result equations for `{ … }`,
`unchecked { … }` and `checked(o) { … }`, on `Source.execS`/`execItems` and on
`Prog.run` (and `runC`). Bodies enter only as named hypotheses giving their
own complete results; no agreement, decoder or relation is assumed.

Source: a block runs its items in the same frame, then `Out.close` restores
the outer locals; `unchecked` runs its inner items with `checked := false` and
the rest in the original frame. The `EMState` (heap, globals, events, logs)
is the body's; a failure keeps its exact halt and reached state (rollback is a
frame's, at calls). Fuel exhaustion is `.timeout`, never produced by a close.

Intrinsic: no scope statement is emitted. `elabBranch` returns the body's
statements, spliced after what precedes them; it restores only the *name*
context, so what follows is weakened past the body's locals (`SStmt.place`),
which stay in the typed state: there is no local drop. `checked(o)` guards each
emitted statement (`SStmt.withOF`): a failing guard panics (`checking`),
reverts with panic `0x11` data (`checking` in a self-call frame) or exhausts
(`ignoring`), never diverges. An error carries no state. -/

namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScope

/-! ## Source side -/

namespace Src

open Solidity.Source Solidity.Source.EM

variable {E : Env} {Rs : List STy} {M : Bool}

/-- A scope's locals restored at a position: `Source.Locals.restore` at the drop
count `k`. -/
private def restoreAt {D : Source.Layout} {Γ' : RCtx} (l : Source.Locals D Γ') (Γ : RCtx) (k : Nat) :
    R (Source.Locals D Γ) :=
  if h : Γ'.drop k = Γ then pure (h ▸ l.drop k) else stuck "scope"

private theorem restore_eq {D : Source.Layout} {Γ' : RCtx} (l : Source.Locals D Γ') (Γ : RCtx) :
    l.restore Γ = restoreAt l Γ (Γ'.length - Γ.length) := rfl

/-- Closing a scope that declared nothing restores the same locals. -/
theorem restore_self {D : Source.Layout} {Γ : RCtx} (l : Source.Locals D Γ) : l.restore Γ = .ok l := by
  rw [restore_eq, Nat.sub_self]
  simp only [restoreAt, List.drop_zero, dite_true]
  rfl

/-- Closing a scope pops its innermost declaration and goes on. -/
theorem restore_cons {D : Source.Layout} {Γ Γ' : RCtx} {τ : STy} (v : Source.Val D τ) (l : Source.Locals D Γ')
    (le : Γ.length ≤ Γ'.length) :
    (Source.Locals.cons v l : Source.Locals D (τ :: Γ')).restore Γ = l.restore Γ := by
  have hk : (τ :: Γ').length - Γ.length = (Γ'.length - Γ.length) + 1 := by
    simp only [List.length_cons]; omega
  rw [restore_eq, restore_eq, hk]
  rfl

/-- A scope close fails only by being stuck: never by fuel exhaustion. -/
theorem restore_not_timeout {D : Source.Layout} {Γ Γ' : RCtx} (l : Source.Locals D Γ') :
    l.restore Γ ≠ .error .timeout := by
  rw [restore_eq]
  unfold restoreAt
  split <;> simp only [pure, Except.pure, stuck, ne_eq, reduceCtorEq, Except.error.injEq,
    not_false_eq_true]

/-- A body's result, its scope closed: the complete result of a block. -/
def closeResult {Γ Γ' : RCtx} :
    Except Halt (Source.Out E.layout Γ Γ') × EMState E [] → Except Halt (Source.Out E.layout Γ Γ) × EMState E []
  | (.ok out, y) => match out.close with
    | .ok o => (.ok o, y)
    | .error h => (.error h, y)
  | (.error h, y) => (.error h, y)

/-- **Block.** The body's items run in the same frame from the same state;
the scope is closed on their result. -/
theorem block_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E)) {k : SCtx}
    {Γ Γ' : RCtx} (b : RItems E Rs M k Γ Γ') (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E [])
    {body : Except Halt (Source.Out E.layout Γ Γ') × EMState E []}
    (hbody : (execItems G F n nps ph b l plan known).run x = body) :
    (execS G F (n + 1) nps ph (.block b) l plan known).run x = closeResult body := by
  rw [execS, Hoare.run_bind, hbody]
  rcases body with ⟨r, y⟩
  cases r with
  | error h => rfl
  | ok out =>
    show (lift out.close).run y = _
    cases hc : out.close <;> simp only [closeResult, hc] <;> rfl

/-- A block with no fuel left times out in its starting state. -/
theorem block_zero (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E)) {k : SCtx}
    {Γ Γ' : RCtx} (b : RItems E Rs M k Γ Γ') (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E []) :
    (execS G F 0 nps ph (.block b) l plan known).run x = (.error .timeout, x) := rfl

/-- A normally completed body, its scope closed by `Locals.restore`. -/
theorem close_normal_eq {Γ Γ' : RCtx} (l₁ : Source.Locals E.layout Γ') (y : EMState E []) :
    closeResult ((.ok (.normal l₁), y) : Except Halt (Source.Out E.layout Γ Γ') × EMState E []) =
      match l₁.restore Γ with
      | .ok l₀ => (.ok (.normal l₀), y)
      | .error h => (.error h, y) := by
  simp only [closeResult, Source.Out.close]
  cases l₁.restore Γ <;> rfl

/-- Normal completion: the outer locals restored, the state the body left. -/
theorem close_normal {Γ Γ' : RCtx} (l₁ : Source.Locals E.layout Γ') {l₀ : Source.Locals E.layout Γ}
    (y : EMState E []) (h : l₁.restore Γ = .ok l₀) :
    closeResult ((.ok (.normal l₁), y) : Except Halt (Source.Out E.layout Γ Γ') × EMState E []) =
      (.ok (.normal l₀), y) := by
  rw [close_normal_eq, h]

/-- A failure inside the body leaves the block with its exact halt and the
state it reached: the scope rolls nothing back. -/
theorem close_error {Γ Γ' : RCtx} (h : Halt) (y : EMState E []) :
    closeResult ((.error h, y) : Except Halt (Source.Out E.layout Γ Γ') × EMState E []) =
      (.error h, y) := rfl

/-- The block's heap, globals, events and logs are the body's: closing a scope
changes the locals alone. -/
theorem close_state {Γ Γ' : RCtx} (body : Except Halt (Source.Out E.layout Γ Γ') × EMState E []) :
    (closeResult body).2 = body.2 := by
  rcases body with ⟨r, y⟩
  cases r with
  | error => rfl
  | ok out => simp only [closeResult]; split <;> rfl

/-- Exhaustion, not divergence: a block times out exactly when its body does. -/
theorem close_timeout_iff {Γ Γ' : RCtx} (body : Except Halt (Source.Out E.layout Γ Γ') × EMState E []) :
    (closeResult body).1 = .error .timeout ↔ body.1 = .error .timeout := by
  rcases body with ⟨r, y⟩
  cases r with
  | error h => simp only [closeResult, Except.error.injEq]
  | ok out =>
    cases out with
    | normal l =>
      have nt := restore_not_timeout (Γ := Γ) l
      rw [close_normal_eq]
      cases hr : l.restore Γ <;> simp_all
    | brk | cont | ret => simp only [closeResult, Source.Out.close, pure, Except.pure, reduceCtorEq]

/-- The complete result of `unchecked { inner } rest`, from the inner items'. -/
def uncheckedResult {Γ Γ₁ Γ₂ : RCtx}
    (rest : Source.Locals E.layout Γ → EMState E [] → Except Halt (Source.Out E.layout Γ Γ₂) × EMState E []) :
    Except Halt (Source.Out E.layout Γ Γ₁) × EMState E [] → Except Halt (Source.Out E.layout Γ Γ₂) × EMState E []
  | (.ok (.normal l₁), y) => match l₁.restore Γ with
    | .ok l₀ => rest l₀ y
    | .error h => (.error h, y)
  | (.ok (.brk l), y) => (.ok (.brk l), y)
  | (.ok (.cont l), y) => (.ok (.cont l), y)
  | (.ok (.ret l), y) => (.ok (.ret l), y)
  | (.error h, y) => (.error h, y)

/-- **Unchecked.** The inner items run in the frame with `checked := false`
(so `+ - * **` wrap, `binVal false`); on normal completion the scope is
closed and the rest runs in the original frame `F`, its mode restored.
Abrupt completion and failure pass through with the inner state. -/
theorem unchecked_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E)) {lp : Bool}
    {Γ Γ₁ Γ₂ : RCtx} (inner : RItems E Rs M ⟨lp, true⟩ Γ Γ₁)
    (rest : RItems E Rs M ⟨lp, false⟩ Γ Γ₂) (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E [])
    {body : Except Halt (Source.Out E.layout Γ Γ₁) × EMState E []}
    (hbody : (execItems G { F with checked := false } n nps ph inner l plan known).run x = body) :
    (execItems G F (n + 1) nps ph (.unchecked inner rest) l plan known).run x =
      uncheckedResult (fun l₀ y => (execItems G F n nps ph rest l₀ plan known).run y) body := by
  rw [execItems, Hoare.run_bind, hbody]
  rcases body with ⟨r, y⟩
  cases r with
  | error h => rfl
  | ok out =>
    cases out with
    | brk | cont | ret => rfl
    | normal l₁ =>
      show (lift (l₁.restore Γ) >>= _).run y = _
      rw [Hoare.run_bind]
      cases hr : l₁.restore Γ <;> simp only [uncheckedResult, hr] <;> rfl

/-- An unchecked scope with no fuel left times out in its starting state. -/
theorem unchecked_zero (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E)) {lp : Bool}
    {Γ Γ₁ Γ₂ : RCtx} (inner : RItems E Rs M ⟨lp, true⟩ Γ Γ₁)
    (rest : RItems E Rs M ⟨lp, false⟩ Γ Γ₂) (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E []) :
    (execItems G F 0 nps ph (.unchecked inner rest) l plan known).run x = (.error .timeout, x) :=
  rfl

/-- An unchecked scope alone: the inner state, the outer locals restored. -/
theorem unchecked_close (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E)) {lp : Bool}
    {Γ Γ₁ : RCtx} (inner : RItems E Rs M ⟨lp, true⟩ Γ Γ₁) (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x y : EMState E [])
    {l₁ : Source.Locals E.layout Γ₁} {l₀ : Source.Locals E.layout Γ}
    (hbody : (execItems G { F with checked := false } (n + 1) nps ph inner l plan known).run x =
      (.ok (.normal l₁), y)) (hr : l₁.restore Γ = .ok l₀) :
    (execItems G F (n + 2) nps ph (.unchecked inner .nil) l plan known).run x =
      (.ok (.normal l₀), y) := by
  rw [unchecked_run G F (n + 1) nps ph inner .nil l plan known x hbody]
  simp only [uncheckedResult, hr]
  rfl

/-- Exhaustion, not divergence: before the rest, an unchecked scope times out
exactly when its inner items do. -/
theorem unchecked_timeout_iff {Γ Γ₁ Γ₂ : RCtx}
    (rest : Source.Locals E.layout Γ → EMState E [] → Except Halt (Source.Out E.layout Γ Γ₂) × EMState E [])
    (body : Except Halt (Source.Out E.layout Γ Γ₁) × EMState E []) :
    (uncheckedResult rest body).1 = .error .timeout ↔
      body.1 = .error .timeout ∨
      ∃ l₁ l₀ y, body = (.ok (.normal l₁), y) ∧ l₁.restore Γ = .ok l₀ ∧
        (rest l₀ y).1 = .error .timeout := by
  rcases body with ⟨r, y⟩
  cases r with
  | error h =>
    simp only [uncheckedResult, Except.error.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
      exists_false, or_false]
  | ok out =>
    cases out with
    | brk | cont | ret =>
      simp only [uncheckedResult, reduceCtorEq, Prod.mk.injEq, Except.ok.injEq, false_and,
        exists_false, or_self]
    | normal l₁ =>
      simp only [uncheckedResult, reduceCtorEq, false_or, Prod.mk.injEq, Except.ok.injEq,
        Source.Out.normal.injEq]
      have := restore_not_timeout (Γ := Γ) l₁
      cases hr : l₁.restore Γ with
      | error h =>
        simp only [hr, ne_eq, Except.error.injEq] at this ⊢
        refine ⟨fun e => absurd e this, ?_⟩
        rintro ⟨_, _, _, ⟨rfl, rfl⟩, h', _⟩
        rw [hr] at h'; cases h'
      | ok l₀ =>
        dsimp only
        refine ⟨fun e => ⟨l₁, l₀, y, ⟨rfl, rfl⟩, hr, e⟩, ?_⟩
        rintro ⟨_, _, _, ⟨rfl, rfl⟩, h', e⟩
        rw [hr] at h'; cases h'; exact e

/-- **Checked.** `checked(o) { … }` has no source statement: its source run
is `block_run` in the ambient frame `F`, unchanged for what follows. The source
arithmetic mode is `F.checked`, whatever `o`: `true` in a function body
(`callInternal`), so an overflow panics (`binVal true`), and `false` inside
`unchecked`, where only `checked(.ignoring)` is accepted (`uncheckStmts`) and
the source wraps while the intrinsic guard exhausts. -/
theorem checked_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E)) {k : SCtx}
    {Γ Γ' : RCtx} (b : RItems E Rs M k Γ Γ') (l : Source.Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E [])
    {body : Except Halt (Source.Out E.layout Γ Γ') × EMState E []}
    (hbody : (execItems G F n nps ph b l plan known).run x = body) :
    (execS G F (n + 1) nps ph (.block b) l plan known).run x = closeResult body :=
  block_run G F n nps ph b l plan known x hbody

end Src

/-! ## Intrinsic side -/

namespace Tgt

variable {C : Contract}

/-- A body's result, the rest run from its state (its locals still there). -/
def thenRest {Γ Δ Ε : Ctx} {σ : State C Γ} (r : TRes (Out C σ.H Δ)) (rest : Prog C Δ Ε) :
    TRes (Out C σ.H Ε) :=
  match r with
  | .ok o => (rest.run o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩
  | .error e => .error e

/-- **Spliced scope**: the body's emitted statements, then the rest. -/
theorem scope_run {Γ Δ Ε : Ctx} (body : Prog C Γ Δ) (rest : Prog C Δ Ε) (σ : State C Γ)
    {r : TRes (Out C σ.H Δ)} (hbody : body.run σ = r) :
    (body.join rest).run σ = thenRest r rest := by
  subst hbody
  rw [DeferredSource.join_run]
  rfl

/-- The compiled run agrees (`Prog.runR_eq`). -/
theorem scope_runC {Γ Ε : Ctx} (P : Prog C Γ Ε) (σ : State C Γ) : P.runC σ = P.run σ := by
  rw [← Prog.runR_eq]

/-- A scope ending the block: exactly the body's result, its locals kept. -/
theorem scope_alone {Γ Δ : Ctx} (body : Prog C Γ Δ) (σ : State C Γ) :
    (body.join .nil).run σ = body.run σ := by
  rw [scope_run body .nil σ rfl]
  unfold thenRest
  cases body.run σ <;> rfl

/-- Failure: the body's exact halt (revert data, panic, exhaustion or
divergence), the rest unrun, or the rest's from the body's state. -/
theorem scope_error_iff {Γ Δ Ε : Ctx} (body : Prog C Γ Δ) (rest : Prog C Δ Ε)
    (σ : State C Γ) (e : THalt) :
    (body.join rest).run σ = .error e ↔
      body.run σ = .error e ∨ ∃ o, body.run σ = .ok o ∧ rest.run o.st = .error e := by
  rw [scope_run body rest σ rfl]
  unfold thenRest
  cases body.run σ with
  | error e' => simp only [Except.error.injEq, reduceCtorEq, false_and, exists_false, or_false]
  | ok o =>
    simp only [reduceCtorEq, Except.ok.injEq, false_or]
    cases hr : rest.run o.st <;>
      simp only [Except.map, reduceCtorEq, Except.error.injEq, exists_eq_left', hr]

/-- `unchecked`'s operators (`uncheckStmts`: `+ - * **` to `+% -% *% **%`)
wrap modulo `2^256`. -/
theorem wrap_ops (x y : Int) :
    BinOp.arithInt .addW x y = some ((x + y) % Semantics.uintBound) ∧
      BinOp.arithInt .subW x y = some ((x - y) % Semantics.uintBound) ∧
      BinOp.arithInt .mulW x y = some (x * y % Semantics.uintBound) ∧
      (¬y < 0 → BinOp.arithInt .powW x y = some (x ^ y.toNat % Semantics.uintBound)) :=
  ⟨rfl, rfl, rfl, fun h => by simp only [BinOp.arithInt, h, if_false]⟩

/-- The halt of a failing overflow guard in each mode. -/
def overflowHalt : OFMode → Bool → THalt
  | .checking, false => .panic
  | .checking, true => THalt.ofData (Semantics.encodePanic 0x11)
  | .ignoring, _ => .exhausted

/-- A guard's complete result: the state unchanged where it reads `true`,
the mode's halt where `false`. -/
theorem guard_run {Γ : Ctx} (o : OFMode) (sf : Bool) (g : Val C Γ .bool) (σ : State C Γ) :
    (o.guardStmt g sf).run σ = (g.evalT σ >>= fun v =>
      if boolT v then .ok ⟨σ, List.prefix_refl _⟩ else .error (overflowHalt o sf)) := by
  cases o <;> cases sf <;>
    simp only [OFMode.guardStmt, Stmt.run, Stmt.runR, TRun.assert, TRun.ite] <;>
    cases g.evalT σ <;> try rfl
  all_goals rename_i v; cases v <;> rfl

/-- A program nested in a guarded statement (`Stmt.withOF` of a branch, a
loop body, …): each statement's guard first where it has one. -/
theorem withOF_cons_run {Γ Γ₁ Γ₂ : Ctx} (o : OFMode) (sf : Bool) (s : Stmt C Γ Γ₁)
    (P : Prog C Γ₁ Γ₂) (σ : State C Γ) :
    ((Prog.cons s P).withOF o sf).run σ =
      match s.guard with
      | none => TRun.seq (s.withOF o sf).runR (P.withOF o sf).runR σ
      | some g => TRun.seq (o.guardStmt g sf).runR
          (TRun.seq (s.withOF o sf).runR (P.withOF o sf).runR) σ := by
  cases h : s.guard <;> simp only [Prog.withOF, h] <;> rfl

/-- A guard that holds leaves the run of what follows from the same state. -/
theorem guard_pass {Γ Γ₁ : Ctx} (o : OFMode) (sf : Bool) (g : Val C Γ .bool)
    (k : TStep C Γ Γ₁) (σ : State C Γ) (hg : g.evalT σ = .ok true) :
    TRun.seq (o.guardStmt g sf).runR k σ = k σ := by
  have := guard_run o sf g σ
  simp only [Stmt.run, hg, ok_bind, boolT, if_true] at this
  simp only [TRun.seq, this]
  cases k σ <;> rfl

/-- A guard that fails halts with its mode's halt, whatever follows. -/
theorem guard_fail {Γ Γ₁ : Ctx} (o : OFMode) (sf : Bool) (g : Val C Γ .bool)
    (k : TStep C Γ Γ₁) (σ : State C Γ) (hg : g.evalT σ = .ok false) :
    TRun.seq (o.guardStmt g sf).runR k σ = .error (overflowHalt o sf) := by
  have := guard_run o sf g σ
  simp only [Stmt.run, hg, ok_bind, boolT, Bool.false_eq_true, if_false] at this
  simp only [TRun.seq, this]

/-- A guard whose condition fails to evaluate halts with that failure. -/
theorem guard_halt {Γ Γ₁ : Ctx} (o : OFMode) (sf : Bool) (g : Val C Γ .bool)
    (k : TStep C Γ Γ₁) (σ : State C Γ) (e : THalt) (hg : g.evalT σ = .error e) :
    TRun.seq (o.guardStmt g sf).runR k σ = .error e := by
  have := guard_run o sf g σ
  simp only [Stmt.run, hg, error_bind] at this
  simp only [TRun.seq, this]

end Tgt

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScope
