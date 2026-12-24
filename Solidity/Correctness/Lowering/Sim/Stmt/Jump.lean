import Solidity.Correctness.Lowering.Sim.Smoke

/-!
# Statement cases: the jumps

`jump_cases`: the `jump` conjunct of `StmtCases` (`return`, `break`,
`continue`, `_`), for both arms at every callback record.

* `elabStmt1With` refuses a jump (`jump_arm`, `Sim/Smoke.lean`).
* `elabStmtPWith` at an arbitrary record returns whatever the record's
  callbacks return, so its case is read at the site: `SiteSim` has the receipt
  of the actual elaboration of `[s]` as a premise, and the actual knot refuses
  a jump (`Stmt.jump_refuses`, at the record `elabRec C ()` by the equations of
  `elabKernelTotal`: the rewriting passes keep a jump, `hoistStmtWith`
  captures nothing of it and `elabStmt1With` throws). No body is elaborated
  to the output of a jump, so the obligations hold of no run.
-/

namespace Solidity.Correctness.Lowering.Sim

open Solidity.Goals (ElabRan elabKernelTotal)

/-- `x` refuses: no run of it succeeds. -/
def Stmt.Refuses {α : Type} (x : ElabM α) : Prop :=
  ∀ (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo),
    ∃ e, ((x.run sc).run st).run m = .error e

/-- A step followed by a refusal refuses. -/
theorem Stmt.Refuses.bind {α β : Type} (x : ElabM α) (k : α → ElabM β)
    (h : ∀ a, Stmt.Refuses (k a)) :
    Stmt.Refuses (x >>= k) := by
  intro sc st m
  cases hx : x sc st m with
  | error e => exact ⟨e, by show (x sc st m >>= _) = _; rw [hx]; rfl⟩
  | ok r =>
    obtain ⟨⟨a, st'⟩, m'⟩ := r
    obtain ⟨e, he⟩ := h a sc st' m'
    exact ⟨e, by show (x sc st m >>= _) = _; rw [hx]; exact he⟩

/-- A refusal followed by anything refuses. -/
theorem Stmt.Refuses.first {α β : Type} {x : ElabM α} (h : Stmt.Refuses x)
    (k : α → ElabM β) :
    Stmt.Refuses (x >>= k) := by
  intro sc st m
  obtain ⟨e, he⟩ := h sc st m
  exact ⟨e, by show (x sc st m >>= _) = _; rw [show x sc st m = .error e from he]; rfl⟩

theorem Stmt.lift_pure {α : Type} (x : α) : ElabM.lift (pure x) = pure x := rfl

theorem Stmt.lift_bind {α β : Type} (x : Except String α) (f : α → Except String β) :
    ElabM.lift (x >>= f) = ElabM.lift x >>= fun a => ElabM.lift (f a) := by
  cases x <;> rfl

variable [FreshNames] (C : Contract)

/-- The record's statement-capture and statement fields are their arms
(two clauses of `ElabKernelFix`). -/
def Stmt.Tied (rc : ElabRec C) : Prop :=
  rc.hoistStmt = hoistStmtWith C rc ∧ rc.elabStmt1 = elabStmt1With C rc

theorem Stmt.ret_capture (rc : ElabRec C) (i : Option RawExpr) :
    hoistStmtWith C rc (.ret i) = pure ([], .ret i) := rfl

theorem Stmt.ret_refused (rc : ElabRec C) (i : Option RawExpr) :
    elabStmt1With C rc (.ret i) = throw "`return` outside a function's body" := rfl

omit [FreshNames] in
/-- A pure step hands over its value. -/
theorem Stmt.Refuses.pure {α β : Type} (a : α) (k : α → ElabM β) (h : Stmt.Refuses (k a)) :
    Stmt.Refuses (Pure.pure a >>= k) := h

omit [FreshNames] in
/-- A refuted test takes its other branch. -/
theorem Stmt.Refuses.els {α : Type} {c : Prop} [Decidable c] (hc : ¬c) (x : ElabM α)
    {y : ElabM α} (h : Stmt.Refuses y) : Stmt.Refuses (if c then x else y) := by
  rwa [if_neg hc]

omit [FreshNames] in
/-- A test whose branches agree is skipped. -/
theorem Stmt.Refuses.same {α : Type} {c : Prop} [Decidable c] {x : ElabM α}
    (h : Stmt.Refuses x) : Stmt.Refuses (if c then x else x) := by
  rwa [ite_self]

omit [FreshNames] in
/-- A pass over the expressions of a `return` leaves a `return`. -/
theorem Stmt.Refuses.retPass {β : Type} (f : RawExpr → Except String RawExpr) (i : Option RawExpr)
    (k : RawStmt → ElabM β) (h : ∀ i, Stmt.Refuses (k (.ret i))) :
    Stmt.Refuses (ElabM.lift (RawStmt.mapExprsM f (.ret i)) >>= k) := by
  rw [RawStmt.mapExprsM, Stmt.lift_bind, bind_assoc]
  exact .bind _ _ h

/-- `bytesStmt` leaves a `return`. -/
theorem Stmt.Refuses.retBytes {β : Type} (Γ : ECtx) (i : Option RawExpr)
    (k : RawStmt → ElabM β) (h : ∀ i, Stmt.Refuses (k (.ret i))) :
    Stmt.Refuses (ElabM.lift (bytesStmt C Γ (.ret i)) >>= k) := by
  rw [bytesStmt, Stmt.lift_bind, bind_assoc]
  exact .retPass _ i _ h

/-- A statement without captures is handed over by the record's capture. -/
theorem Stmt.Refuses.capture {β : Type} {rc : ElabRec C} (tied : Stmt.Tied C rc) {s : RawStmt}
    (captureless : hoistStmtWith C rc s = Pure.pure ([], s)) (k : SProg C × RawStmt → ElabM β)
    (h : Stmt.Refuses (k ([], s))) : Stmt.Refuses (rc.hoistStmt s >>= k) := by
  rwa [tied.1, captureless]

/-- A statement whose arm throws is refused by the record's arm. -/
theorem Stmt.Refuses.arm {β : Type} {rc : ElabRec C} (tied : Stmt.Tied C rc) {s : RawStmt}
    (throws : ∃ e : String, elabStmt1With C rc s = throw e) (k : SProg C → ElabM β) :
    Stmt.Refuses (rc.elabStmt1 s >>= k) := by
  obtain ⟨_, throws⟩ := throws
  rw [tied.2, throws]
  exact .first (fun _ _ _ => ⟨_, rfl⟩) k

/-- `elabStmtPWith` on the jump `s`, at a tied record: one step lemma per step up to the
refusal. Reduction alone matches the steps against the body (the shape of `s` decides its
`match`es); a `simp only` of the whole body gives far larger proof terms. -/
macro "refuse_jump" tied:ident s:term : tactic => `(tactic| (
  unfold elabStmtPWith
  repeat first
    | with_reducible refine Stmt.Refuses.arm _ $tied ?throws _
      case throws => exact ⟨_, rfl⟩
    | with_reducible refine Stmt.Refuses.capture _ $tied ?captureless _ ?_
      case captureless => exact rfl
    | with_reducible first
        | refine Stmt.Refuses.pure _ _ ?_
        | refine Stmt.Refuses.els Bool.false_ne_true _ ?_
        | refine Stmt.Refuses.same ?_
        | refine Stmt.Refuses.retPass _ _ _ fun _ => ?_
        | refine Stmt.Refuses.retBytes _ _ _ _ fun _ => ?_
    | refine Stmt.Refuses.pure (α := RawStmt) $s _ ?_
    | with_reducible refine Stmt.Refuses.bind _ _ fun _ => ?_))

theorem Stmt.brk_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) :
    Stmt.Refuses (elabStmtPWith C rc .brk) := by
  refuse_jump tied .brk

theorem Stmt.cont_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) :
    Stmt.Refuses (elabStmtPWith C rc .cont) := by
  refuse_jump tied .cont

theorem Stmt.hole_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) :
    Stmt.Refuses (elabStmtPWith C rc .hole) := by
  refuse_jump tied .hole

/-- A `return`, with or without a value. -/
theorem Stmt.anyRet_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) (i : Option RawExpr) :
    Stmt.Refuses (elabStmtPWith C rc (.ret i)) := by
  refuse_jump tied (.ret i)

theorem Stmt.ret_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) :
    Stmt.Refuses (elabStmtPWith C rc (.ret none)) :=
  Stmt.anyRet_refuses C rc tied none

theorem Stmt.retValue_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) (e : RawExpr) :
    Stmt.Refuses (elabStmtPWith C rc (.ret (some e))) :=
  Stmt.anyRet_refuses C rc tied (some e)

omit [FreshNames] in
/-- The statements of the jump family. -/
theorem Stmt.jump_shape {s : RawStmt} (family : stmtFamily s = .jump) :
    s = .brk ∨ s = .cont ∨ s = .hole ∨ ∃ i, s = .ret i := by
  unfold stmtFamily at family
  split at family <;> first
    | (cases family; done) | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr ⟨_, rfl⟩))

/-- **A tied record refuses every jump** in `elabStmtPWith`. -/
theorem Stmt.jump_refuses (rc : ElabRec C) (tied : Stmt.Tied C rc) (s : RawStmt)
    (family : stmtFamily s = .jump) : Stmt.Refuses (elabStmtPWith C rc s) := by
  obtain rfl | rfl | rfl | ⟨i, rfl⟩ := Stmt.jump_shape family
  · exact Stmt.brk_refuses C rc tied
  · exact Stmt.cont_refuses C rc tied
  · exact Stmt.hole_refuses C rc tied
  · cases i
    · exact Stmt.ret_refuses C rc tied
    · exact Stmt.retValue_refuses C rc tied _

/-- **The jump case** of `StmtCases`: both arms, at every record. -/
theorem jump_cases (kernel : elabKernelTotal) (rc : ElabRec C) : StmtArm C rc .jump := by
  refine ⟨fun s family sc st P st' _ b Γ o m run => ?_, jump_arm C rc⟩
  obtain ⟨raw, _, _, _, _, ran, _⟩ := run
  obtain ⟨⟨_, cons, stmtP, stmt1, capture, _⟩, names, _⟩ := kernel.1 C
  have block : (elabRec C ()).elabStmtsP = elabStmtsP C :=
    names.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [raw, ← block, cons, stmtP] at ran
  obtain ⟨e, refused⟩ := (Stmt.jump_refuses C _ ⟨capture, stmt1⟩ s family).first
    (fun P => do let Q ← (elabRec C ()).elabStmtsP []; pure (P ++ Q))
    o.elabScope o.beforeElab.locals o.beforeElab.memo
  cases refused.symm.trans ran

end Solidity.Correctness.Lowering.Sim
