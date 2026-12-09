import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
import Solidity.Syntax.Checked
import Solidity.Source.Hoare

/-! # Scope executions for the loop-lowering simulation (w3l-control-scope-execution)

Decoder- and relation-independent complete result equations for `{ … }`,
`unchecked { … }` and `checked(o) { … }`, on `Source.execS`/`execItems` and on
`Stmt.run`/`Prog.run` (and `runC`). Bodies enter only as named hypotheses
giving their own complete results; no agreement, decoder or relation is assumed.

Source: a block runs its items in the same frame, then `Out.close` restores
the outer locals; `unchecked` runs its inner items with `checked := false` and
the rest in the original frame. The `EMState` (heap, globals, events, logs)
is the body's; a failure keeps its exact halt and reached state (rollback is a
frame's, at calls). Fuel exhaustion is `.timeout`, never produced by a close.
Checkedness is lexical (`Fr.checked`), so `checked(o)`'s source run is a block.

Intrinsic: all three lower to `Stmt.block` (`elabBranch`), its locals dropped
after the body (`State.drop`). `checked(o)` wraps the body in `Prog.withOF`,
whose failing guards panic (`checking`), revert with panic `0x11` data
(`checking` in a self-call frame) or exhaust (`ignoring`), never diverge. An
error carries no state. -/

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

/-- **Checked.** The source has no `checked(o)` statement: checkedness is the
lexical `Fr.checked`, so a checked scope's source run is `block_run` in its
ambient frame `F`, which the items after it see unchanged. -/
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

/-- **Block.** The body's run, its locals dropped. -/
theorem block_run {Γ Γ₁ : Ctx} (body : Prog C Γ Γ₁) (σ : State C Γ)
    {r : TRes (Out C σ.H Γ₁)} (hbody : body.run σ = r) :
    (Stmt.block body).run σ = r.map fun o => ⟨o.st.drop body.ext, o.ext⟩ := by
  subst hbody; rfl

/-- The compiled run agrees (`Stmt.runR_eq`). -/
theorem block_runC {Γ Γ₁ : Ctx} (body : Prog C Γ Γ₁) (σ : State C Γ)
    {r : TRes (Out C σ.H Γ₁)} (hbody : body.runC σ = r) :
    (Stmt.block body).runC σ = r.map fun o => ⟨o.st.drop body.ext, o.ext⟩ := by
  subst hbody; rfl

/-- Success: exactly the body's, with its scope's locals popped. -/
theorem block_ok_iff {Γ Γ₁ : Ctx} (body : Prog C Γ Γ₁) (σ : State C Γ) (o : Out C σ.H Γ) :
    (Stmt.block body).run σ = .ok o ↔
      ∃ o₁, body.run σ = .ok o₁ ∧ o = ⟨o₁.st.drop body.ext, o₁.ext⟩ := by
  rw [block_run body σ rfl]
  cases body.run σ with
  | error => simp only [Except.map, reduceCtorEq, false_and, exists_false]
  | ok o₁ =>
    simp only [Except.map, Except.ok.injEq]
    exact ⟨fun h => ⟨o₁, rfl, h.symm⟩, fun ⟨_, h, e⟩ => by cases h; exact e.symm⟩

/-- Failure: exactly the body's halt, payload included (a revert's data, a
panic, exhaustion or divergence); no state survives it. -/
theorem block_error_iff {Γ Γ₁ : Ctx} (body : Prog C Γ Γ₁) (σ : State C Γ) (e : THalt) :
    (Stmt.block body).run σ = .error e ↔ body.run σ = .error e := by
  rw [block_run body σ rfl]
  cases body.run σ <;> simp only [Except.map, reduceCtorEq, Except.error.injEq]

/-- Exhaustion, not divergence, as the body's (`block_exhausted_iff`). -/
theorem block_exhausted_iff {Γ Γ₁ : Ctx} (body : Prog C Γ Γ₁) (σ : State C Γ) :
    (Stmt.block body).run σ = .error .exhausted ↔ body.run σ = .error .exhausted :=
  IntrinsicExhaustionSites.block_exhausted_iff body.ext body.runR σ

/-- The local drop: the body's storage, heap, net, balance and transaction,
the locals cut back to the outer context. -/
theorem drop_glob {Γ Γ₁ : Ctx} (h : Ext Γ Γ₁) (σ : State C Γ₁) :
    (σ.drop h).glob = σ.glob ∧ (σ.drop h).env = TEnv.drop h σ.env := ⟨rfl, rfl⟩

/-- The scope `checked(o)` emits: a block of the guarded body
(`SStmt.withOF` on the block `elabBranch` builds; a block has no guard). -/
theorem checked_scope {Γ Γ₁ : Ctx} (o : OFMode) (sf : Bool) (body : Prog C Γ Γ₁) :
    (Stmt.block body).guard = none ∧
      (Stmt.block body).withOF o sf = .block (body.withOF o sf) := ⟨rfl, rfl⟩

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

/-- **Mode-wrapped body**, one statement: its guard first where it has one,
then the statement guarded, then the rest guarded. -/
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

/-- **Checked scope**: the block of the mode-wrapped body, from that body's
complete result. -/
theorem checked_run {Γ Γ₁ : Ctx} (o : OFMode) (sf : Bool) (body : Prog C Γ Γ₁)
    (σ : State C Γ) {r : TRes (Out C σ.H Γ₁)} (hbody : (body.withOF o sf).run σ = r) :
    ((Stmt.block body).withOF o sf).run σ =
      r.map fun o' => ⟨o'.st.drop (body.withOF o sf).ext, o'.ext⟩ :=
  block_run (body.withOF o sf) σ hbody

end Tgt

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScope
