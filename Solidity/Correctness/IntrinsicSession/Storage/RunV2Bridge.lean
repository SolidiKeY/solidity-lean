import Solidity.Semantics.Run

/-!
# Version 2 of the typed loop

Additive next to the frozen `TLoop.run`. `V2.run` is one definition, a least
fixed point, compiled from its own recursion with no override attribute;
`V2.run_eq` proves it equal to the frozen logical loop on every
input. `Prog.runCV2` is the compiled typed run with that loop, equal to
`Prog.runR` (`Prog.runCV2_eq_runR`). `V2.observe` gives the finite-turn reading.
No tool calls `Prog.runCV2` yet.
-/

namespace Solidity.TLoop.V2
variable {α : Type}

/-- Finite-turn logical observations; compiled callback dependencies remain separate. -/
def observe (body : α → TRes α) (cond : α → TRes Bool) (n : Nat) (s : α) :
    α ⊕ TRes α := TLoop.iterN body cond n s

/-- Every finite event agrees in both directions, including a finite divergence result. -/
theorem finite_iff (body : α → TRes α) (cond : α → TRes Bool) (s : α) (r : TRes α) :
    (∃ n, observe body cond n s = .inr r) ↔
      (∃ n, TLoop.iterN body cond n s = .inr r) := Iff.rfl

/-- Absence of all terminal observations is distinct from a finite terminal event. -/
def Limit (observations : Nat → α ⊕ TRes α) (r : TRes α) : Prop :=
  (∃ n, observations n = .inr r) ∨
    (r = .error .diverge ∧ ∀ n out, observations n ≠ .inr out)

/-- Full-domain agreement with the frozen logical loop, including divergence.
This does not interpret opaque partial code or certify supplied compiled callbacks. -/
theorem limit_iff (body : α → TRes α) (cond : α → TRes Bool) (s : α) (r : TRes α) :
    Limit (fun n => observe body cond n s) r ↔ TLoop.run body cond s = r := by
  classical
  constructor
  · rintro (⟨n, hn⟩ | ⟨rfl, hn⟩)
    · exact TLoop.run_of_iterN hn
    · have h : ¬ ∃ out n, TLoop.iterN body cond n s = .inr out := by
        rintro ⟨out, n, he⟩
        exact hn n out he
      simp only [TLoop.run, h, dite_false]
  · intro h
    by_cases done : ∃ out n, TLoop.iterN body cond n s = .inr out
    · obtain ⟨out, n, hn⟩ := done
      have eq : out = r := (TLoop.run_of_iterN hn).symm.trans h
      exact Or.inl ⟨n, eq ▸ hn⟩
    · refine Or.inr ⟨?_, fun n out hn => done ⟨out, n, hn⟩⟩
      simpa only [TLoop.run, done, dite_false] using h.symm

/-- A false guard returns the unchanged state. -/
example (s : Nat) :
    TLoop.run (fun n => .ok (n + 1)) (fun _ => .ok false) s = .ok s :=
  (limit_iff _ _ _ _).mp (Or.inl ⟨1, rfl⟩)

/-- A callback's finite divergence result is retained as a terminal observation. -/
example (s : Nat) :
    ∃ n, observe (fun x => .ok x) (fun _ => .error .diverge) n s =
      .inr (.error .diverge) :=
  (finite_iff _ _ _ _).mpr ⟨1, rfl⟩

/-- An infinite identity loop has no terminal observation, and has the old limit. -/
example (s : Nat) :
    TLoop.run (fun x => .ok x) (fun _ => .ok true) s = .error .diverge := by
  apply (limit_iff _ _ _ _).mp
  refine Or.inr ⟨rfl, ?_⟩
  intro n out
  induction n with
  | zero => intro h; cases h
  | succ n ih => exact ih

/-! ## The loop as one definition -/

open Lean.Order
/-- The loop in the flat order whose least element is `diverge`. It is compiled
from this recursion, with no override attribute. -/
def runFlat (body : α → TRes α) (cond : α → TRes Bool) (s : α) :
    FlatOrder (Except.error THalt.diverge : TRes α) :=
  match TLoop.step body cond s with
  | .inl t => runFlat body cond t
  | .inr r => r
partial_fixpoint

/-- **The loop's outcome, version 2**: one definition for the compiler and the
kernel, with no compiler override. -/
def run (body : α → TRes α) (cond : α → TRes Bool) (s : α) : TRes α :=
  runFlat body cond s

/-- One step either ends the loop or continues from the next state. -/
theorem run_step (body : α → TRes α) (cond : α → TRes Bool) (s : α) :
    run body cond s = match TLoop.step body cond s with
      | .inl t => run body cond t
      | .inr r => r := by
  unfold run; rw [runFlat]; rfl

/-- A loop some number of iterations ends has that outcome. -/
theorem run_of_iterN {body : α → TRes α} {cond : α → TRes Bool} {n : Nat} {s : α}
    {r : TRes α} (h : TLoop.iterN body cond n s = .inr r) : run body cond s = r := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [run_step]
    simp only [TLoop.iterN] at h
    split <;> rename_i heq <;> rw [heq] at h
    · exact ih h
    · exact Sum.inr.inj h


/-- The frozen logical loop is unchanged by one continuing step. -/
theorem legacy_step {body : α → TRes α} {cond : α → TRes Bool} {s t : α}
    (h : TLoop.step body cond s = .inl t) :
    TLoop.run body cond s = TLoop.run body cond t := by
  classical
  by_cases done : ∃ r n, TLoop.iterN body cond n t = .inr r
  · obtain ⟨r, n, hn⟩ := done
    have hs : TLoop.iterN body cond (n + 1) s = .inr r := by
      simp only [TLoop.iterN, h, hn]
    rw [TLoop.run_of_iterN hn, TLoop.run_of_iterN hs]
  · have done' : ¬ ∃ r n, TLoop.iterN body cond n s = .inr r := by
      rintro ⟨r, n, hn⟩
      cases n with
      | zero => cases hn
      | succ n =>
        simp only [TLoop.iterN, h] at hn
        exact done ⟨r, n, hn⟩
    simp only [TLoop.run, done, done', dite_false]

/-- The fixed point never exceeds the frozen loop: it is `diverge` or equal. -/
theorem runFlat_approx (body : α → TRes α) (cond : α → TRes Bool) (s : α) :
    runFlat body cond s = .error .diverge ∨ runFlat body cond s = TLoop.run body cond s := by
  refine runFlat.fixpoint_induct body cond
    (fun f => ∀ s, f s = .error .diverge ∨ f s = TLoop.run body cond s) ?_ ?_ s
  · exact admissible_pi_apply
      (fun s (y : FlatOrder (Except.error THalt.diverge : TRes α)) =>
        y = .error .diverge ∨ y = TLoop.run body cond s)
      (fun s => admissible_flatOrder _ (Or.inl rfl))
  · intro f ih s
    dsimp only
    split <;> rename_i heq
    · rw [legacy_step heq]
      exact ih _
    · exact Or.inr (TLoop.run_of_iterN (n := 1) (by simp only [TLoop.iterN, heq])).symm

/-- **Version 2 equals the frozen logical loop on every input**, including a
loop no number of iterations ends (`diverge` in both). -/
theorem run_eq (body : α → TRes α) (cond : α → TRes Bool) (s : α) :
    run body cond s = TLoop.run body cond s := by
  classical
  by_cases done : ∃ r n, TLoop.iterN body cond n s = .inr r
  · obtain ⟨r, n, hn⟩ := done
    rw [run_of_iterN hn, TLoop.run_of_iterN hn]
  · rcases runFlat_approx body cond s with h | h
    · simp only [run, h, TLoop.run, done, dite_false]
    · exact h

-- `#guard` runs the version-2 loop; the kernel transfers its value to the frozen loop.
#guard (run (fun n : Nat => .ok (n + 1)) (fun n => .ok (decide (n < 10))) 0).toOption
  == some 10
example :
    TLoop.run (fun n : Nat => .ok (n + 1)) (fun n => .ok (decide (n < 10))) 0 = .ok 10 :=
  (run_eq _ _ _).symm.trans (run_of_iterN (n := 11) rfl)

end Solidity.TLoop.V2

/-! ## The typed run with the version-2 loop -/

namespace Solidity
variable {C : Contract}

/-- `while` run by `TLoop.V2.run`. -/
def TRun.loopV2 {Γ Γ₁ : Ctx} (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) :
    TStep C Γ Γ :=
  fun σ => TLoop.V2.run
    (fun o : Out C σ.H Γ => (body o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩)
    (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩

/-- The version-2 `while` is the frozen one. -/
theorem TRun.loopV2_eq {Γ Γ₁ : Ctx} (c : Val C Γ .bool) (h : Ext Γ Γ₁)
    (body : TStep C Γ Γ₁) : TRun.loopV2 c h body = TRun.loop c h body :=
  funext fun _ => TLoop.V2.run_eq _ _ _

mutual

/-- The compiled typed run of a statement with version-2 loops; a statement
with no nested program is the frozen `Stmt.runC`. -/
def Stmt.runCV2 : {Γ Γ' : Ctx} → Stmt C Γ Γ' → TStep C Γ Γ'
  | _, _, .ite c thn els => TRun.ite c thn.ext (Prog.runCV2 thn) els.ext (Prog.runCV2 els)
  | _, _, .call _ args ret body => TRun.call args ret body.ext (Prog.runCV2 body)
  | _, _, .callReceiver _ args r body op =>
    TRun.callReceiver args r body.ext (Prog.runCV2 body) op
  | _, _, .callReceiverPush _ args r body code value =>
    TRun.callReceiverPush args r body.ext (Prog.runCV2 body) code.ext (Prog.runCV2 code) value
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    TRun.tryCall call rets ok.ext (Prog.runCV2 ok) err.ext (Prog.runCV2 err) code pnc.ext
      (Prog.runCV2 pnc) other.ext (Prog.runCV2 other) sargs sbody.ext (Prog.runCV2 sbody) self
  | _, _, .loop _ c body => TRun.loopV2 c body.ext (Prog.runCV2 body)
  | _, _, .block body => TRun.block body.ext (Prog.runCV2 body)
  | _, _, .callRec _ _ args ret body =>
    TRun.call args ret (body ()).ext (Prog.runCV2 (body ()))
  | _, _, .catchData c rets sargs sbody self kind _ body =>
    TRun.catchData c rets sargs sbody.ext (Prog.runCV2 sbody) self kind body.ext
      (Prog.runCV2 body)
  | _, _, s => Stmt.runC s

/-- The compiled typed run of a sequence with version-2 loops. -/
def Prog.runCV2 : {Γ Γ' : Ctx} → Prog C Γ Γ' → TStep C Γ Γ'
  | _, _, .nil => TRun.nil
  | _, _, .cons s P => TRun.seq (Stmt.runCV2 s) (Prog.runCV2 P)

end

mutual

/-- A statement's version-2 run is its frozen compiled run. -/
theorem Stmt.runCV2_eq : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → Stmt.runCV2 s = Stmt.runC s
  | _, _, .ite c thn els => by
    show TRun.ite c thn.ext thn.runCV2 els.ext els.runCV2 = Stmt.runC (.ite c thn els)
    rw [Prog.runCV2_eq thn, Prog.runCV2_eq els]; rfl
  | _, _, .call f args ret body => by
    show TRun.call args ret body.ext body.runCV2 = Stmt.runC (.call f args ret body)
    rw [Prog.runCV2_eq body]; rfl
  | _, _, .callRec f d args ret body => by
    show TRun.call args ret (body ()).ext (body ()).runCV2 =
      Stmt.runC (.callRec f d args ret body)
    rw [Prog.runCV2_eq (body ())]; rfl
  | _, _, .callReceiver f args r body op => by
    show TRun.callReceiver args r body.ext body.runCV2 op =
      Stmt.runC (.callReceiver f args r body op)
    rw [Prog.runCV2_eq body]; rfl
  | _, _, .callReceiverPush f args r body code value => by
    show TRun.callReceiverPush args r body.ext body.runCV2 code.ext code.runCV2 value =
      Stmt.runC (.callReceiverPush f args r body code value)
    rw [Prog.runCV2_eq body, Prog.runCV2_eq code]; rfl
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self => by
    show TRun.tryCall call rets ok.ext ok.runCV2 err.ext err.runCV2 code pnc.ext pnc.runCV2
        other.ext other.runCV2 sargs sbody.ext sbody.runCV2 self =
      Stmt.runC (.tryCall call rets ok err code pnc other sargs sbody self)
    rw [Prog.runCV2_eq ok, Prog.runCV2_eq err, Prog.runCV2_eq pnc, Prog.runCV2_eq other,
      Prog.runCV2_eq sbody]; rfl
  | _, _, .loop a c body => by
    show TRun.loopV2 c body.ext body.runCV2 = Stmt.runC (.loop a c body)
    rw [Prog.runCV2_eq body, TRun.loopV2_eq]; rfl
  | _, _, .block body => by
    show TRun.block body.ext body.runCV2 = Stmt.runC (.block body)
    rw [Prog.runCV2_eq body]; rfl
  | _, _, .catchData c rets sargs sbody self kind hk body => by
    show TRun.catchData c rets sargs sbody.ext sbody.runCV2 self kind body.ext body.runCV2 =
      Stmt.runC (.catchData c rets sargs sbody self kind hk body)
    rw [Prog.runCV2_eq sbody, Prog.runCV2_eq body]; rfl
  | _, _, .assign .. | _, _, .rebind .. | _, _, .assignLocal .. | _, _, .declLocal ..
  | _, _, .declStorage .. | _, _, .opAssign .. | _, _, .incDec .. | _, _, .assignIncDec ..
  | _, _, .pushOpAssign .. | _, _, .pushIncDec ..
  | _, _, .assignLocalPush .. | _, _, .push .. | _, _, .pop .. | _, _, .transfer ..
  | _, _, .send .. | _, _, .declMem ..
  | _, _, .rebindMem .. | _, _, .assignFromMem .. | _, _, .assignMem .. | _, _, .delete ..
  | _, _, .deleteMem .. | _, _, .assignNew .. | _, _, .require .. | _, _, .assert ..
  | _, _, .revert | _, _, .assumeFalse | _, _, .revertData _ => rfl

/-- A sequence's version-2 run is its frozen compiled run. -/
theorem Prog.runCV2_eq : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → Prog.runCV2 P = Prog.runC P
  | _, _, .nil => rfl
  | _, _, .cons s P => by
    show TRun.seq s.runCV2 P.runCV2 = TRun.seq s.runC P.runC
    rw [Stmt.runCV2_eq s, Prog.runCV2_eq P]

end

/-- **The version-2 compiled run is the typed run**: every loop is one
definition, with no compiled loop twin between this run and `Prog.runR`. -/
theorem Prog.runCV2_eq_runR {Γ Γ' : Ctx} (P : Prog C Γ Γ') : Prog.runCV2 P = Prog.runR P :=
  (Prog.runCV2_eq P).trans (Prog.runR_eq P).symm

/-- A client running a program through the version-2 interpreter gets the typed
run's result from every state. -/
example {Γ Γ' : Ctx} (P : Prog C Γ Γ') (σ : State C Γ) : P.runCV2 σ = P.run σ :=
  congrFun (Prog.runCV2_eq_runR P) σ

end Solidity
