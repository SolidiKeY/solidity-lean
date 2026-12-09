import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScope

/-! Relation-generic check composition for `Solidity.Goals.lowerLoopsCorrect`.
Operand equations and compatibility of the selected results are local obligations;
no decoder or whole-run agreement is assumed. Source message evaluation is eager,
and its post-message state is used even on success. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlCheckCompose
open Solidity.Source
open ControlAbrupt

abbrev Result (E : Env) (Γ : RCtx) :=
  Except Halt (RVal E.layout (.tuple [])) × EMState E Γ

section Checks
variable {E : Env} {Γ : RCtx} {C : Contract} {Δ : Ctx}
variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)
  (c : RExpr E Γ .bool) (v : Solidity.Val C Δ .bool) (s : State C Δ)
  (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ) → Prop)

/-- `require(c)` composes from the actual operand runs, Boolean agreement,
and compatibility at the reached state or exact empty revert. -/
theorem require_compose {x y : EMState E Γ} {rv : RVal E.layout .bool} {b : Bool}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.ok rv, y))
    (hv : rv.get = .ok (.bool b)) (ht : v.evalT s = .ok b)
    (ok : b = true → Rel (.ok RVal.unit, y) (.ok ⟨s, List.prefix_refl _⟩))
    (err : b = false → Rel (.error (.revert []), y) (.error .revert)) :
    Rel ((evalBuiltin G F (n + 3) .require (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.require v)) := by
  rw [Src.require_eq G F n plan ck c hc hv, (Tgt.check_eq v s ht).1]
  cases b <;> first | exact err rfl | exact ok rfl

/-- `assert(c)` keeps the Source panic payload and target code-less panic
separate in the compatibility obligation. -/
theorem assert_compose {x y : EMState E Γ} {rv : RVal E.layout .bool} {b : Bool}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.ok rv, y))
    (hv : rv.get = .ok (.bool b)) (ht : v.evalT s = .ok b)
    (ok : b = true → Rel (.ok RVal.unit, y) (.ok ⟨s, List.prefix_refl _⟩))
    (err : b = false → Rel (.error (.revert (panicData .assert)), y) (.error .panic)) :
    Rel ((evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.assert v)) := by
  rw [Src.assert_eq G F n plan ck c hc hv, (Tgt.check_eq v s ht).2]
  cases b <;> first | exact err rfl | exact ok rfl

/-- Operand errors compose only with their exact halt compatibility, including
Source timeout versus target exhaustion or divergence as distinct obligations. -/
theorem check_error_compose {x y : EMState E Γ} {h : Halt} {e : THalt}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.error h, y))
    (ht : v.evalT s = .error e) (agree : Rel (.error h, y) (.error e)) :
    Rel ((evalBuiltin G F (n + 3) .require (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.require v)) ∧
    Rel ((evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.assert v)) := by
  rw [(Src.check_operand G F n plan ck c hc).1, (Src.check_operand G F n plan ck c hc).2,
    (Tgt.check_operand v s ht).1, (Tgt.check_operand v s ht).2]
  exact ⟨agree, agree⟩

/-- A self-call assert selects its real branch. The false branch must agree
with `Panic(1)`; an arbitrary unselected branch needs no premise. -/
theorem assert_branch_compose {Δ₁ Δ₂ : Ctx} (yes : Prog C Δ Δ₁) (no : Prog C Δ Δ₂)
    {x y : EMState E Γ} {rv : RVal E.layout .bool} {b : Bool}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.ok rv, y))
    (hv : rv.get = .ok (.bool b)) (ht : v.evalT s = .ok b)
    (ok : b = true → Rel (.ok RVal.unit, y)
      ((Prog.run s yes).map fun o => ⟨o.st.drop yes.ext, o.ext⟩))
    (err : b = false → Rel (.error (.revert (panicData .assert)), y)
      ((Prog.run s no).map fun o => ⟨o.st.drop no.ext, o.ext⟩)) :
    Rel ((evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.ite v yes no)) := by
  rw [Src.assert_eq G F n plan ck c hc hv, Tgt.ite_eq v yes no s ht]
  cases b <;> first | exact err rfl | exact ok rfl
/-- The self-call assert also propagates operand errors before branch selection. -/
theorem assert_branch_error {Δ₁ Δ₂ : Ctx} (yes : Prog C Δ Δ₁) (no : Prog C Δ Δ₂)
    {x y : EMState E Γ} {h : Halt} {e : THalt}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.error h, y))
    (ht : v.evalT s = .error e) (agree : Rel (.error h, y) (.error e)) :
    Rel ((evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.ite v yes no)) := by
  rw [(Src.check_operand G F n plan ck c hc).2, Tgt.guard_operand v yes no s ht]
  exact agree

/-- Total pairing after a successful Source operand: target read failure and
both target decisions are explicit. No Boolean agreement is imposed here;
unmatched pairs must satisfy their own exact local compatibility. -/
theorem check_selected_total (assertion : Bool) {x y : EMState E Γ}
    {rv : RVal E.layout .bool} {b : Bool}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.ok rv, y))
    (hv : rv.get = .ok (.bool b))
    (localResult : ∀ t,
      (match v.evalT s with
       | .error e => t = .error e
       | .ok bt => t = if boolT bt then .ok ⟨s, List.prefix_refl _⟩
                      else .error (if assertion then .panic else .revert)) →
      (b = true → Rel (.ok RVal.unit, y) t) ∧
      (b = false → Rel (.error (.revert (if assertion then panicData .assert else [])), y) t)) :
    Rel ((evalBuiltin G F (n + 3) (if assertion then .assert else .require)
      (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (if assertion then .assert v else .require v)) := by
  cases assertion with
  | false =>
    simp only [Bool.false_eq_true, if_false] at localResult ⊢
    rw [Src.require_eq G F n plan ck c hc hv]
    cases ht : v.evalT s with
    | error e =>
      rw [(Tgt.check_operand v s ht).1]
      have h := localResult (.error e) (by rw [ht])
      cases b <;> first | exact h.2 rfl | exact h.1 rfl
    | ok bt =>
      rw [(Tgt.check_eq v s ht).1]
      have h := localResult _ (by rw [ht])
      cases b <;> first | exact h.2 rfl | exact h.1 rfl
  | true =>
    simp only [if_true] at localResult ⊢
    rw [Src.assert_eq G F n plan ck c hc hv]
    cases ht : v.evalT s with
    | error e =>
      rw [(Tgt.check_operand v s ht).2]
      have h := localResult (.error e) (by rw [ht])
      cases b <;> first | exact h.2 rfl | exact h.1 rfl
    | ok bt =>
      rw [(Tgt.check_eq v s ht).2]
      have h := localResult _ (by rw [ht])
      cases b <;> first | exact h.2 rfl | exact h.1 rfl

/-- Source operand failure paired with a decided target: compatibility is
explicit, rather than silently excluding this unmatched case. -/
theorem check_error_decided {x y : EMState E Γ} {h : Halt} {b : Bool}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.error h, y))
    (ht : v.evalT s = .ok b)
    (hr : Rel (.error h, y) (if b then .ok ⟨s, List.prefix_refl _⟩ else .error .revert))
    (ha : Rel (.error h, y) (if b then .ok ⟨s, List.prefix_refl _⟩ else .error .panic)) :
    Rel ((evalBuiltin G F (n + 3) .require (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.require v)) ∧
    Rel ((evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x)
      (Stmt.run s (.assert v)) := by
  rw [(Src.check_operand G F n plan ck c hc).1, (Src.check_operand G F n plan ck c hc).2,
    (Tgt.check_eq v s ht).1, (Tgt.check_eq v s ht).2]
  exact ⟨hr, ha⟩
end Checks

section Message
variable {E : Env} {Γ : RCtx} {C : Contract} {Δ Δ₁ Δ₂ : Ctx} {τ : STy}
variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)
  (c : RExpr E Γ .bool) (m : RExpr E Γ τ)
  (v : Solidity.Val C Δ .bool) (yes : Prog C Δ Δ₁) (no : Prog C Δ Δ₂) (s : State C Δ)
  (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ) → Prop)

/-- Eager message evaluation precedes selection. Compatibility on success
uses `z`, not the pre-message state `y`. Conversion runs only on false. Its
exact result is kept explicit, including conversion failures and state effects.
The Source and target decisions may differ: each selected pair needs compatibility. -/
theorem requireMsg_compose {x y z : EMState E Γ} {rv : RVal E.layout .bool}
    {mv : RVal E.layout τ} {b bt : Bool}
    (hc : (evalE G F (n + 2) c plan ck).run x = (.ok rv, y))
    (hm : (evalE G F (n + 1) m plan ck).run y = (.ok mv, z))
    (hv : rv.get = .ok (.bool b)) (ht : v.evalT s = .ok bt)
    (ok : b = true → Rel (.ok RVal.unit, z)
      (if bt then (Prog.run s yes).map (fun o => ⟨o.st.drop yes.ext, o.ext⟩)
       else (Prog.run s no).map fun o => ⟨o.st.drop no.ext, o.ext⟩))
    (err : b = false → Rel
      ((do EM.halt (.revert (errorData (← bytesOfRV F (n + 3) mv))) :
        EM E Γ (RVal E.layout (.tuple []))).run z)
      (if bt then (Prog.run s yes).map (fun o => ⟨o.st.drop yes.ext, o.ext⟩)
       else (Prog.run s no).map fun o => ⟨o.st.drop no.ext, o.ext⟩)) :
    Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
      (Stmt.run s (.ite v yes no)) := by
  rw [Src.requireMsg_eq G F n plan ck c m hc hm hv, Tgt.ite_eq v yes no s ht]
  cases b <;> first | exact err rfl | exact ok rfl

/-- Successful conversion discharges the false-message obligation using the
exact encoded payload and reached state. -/
theorem reason_compat {mv : RVal E.layout τ} {z w : EMState E Γ} {bs : Roadmap.Bytes}
    {t : TRes (Solidity.Out C s.H Δ)}
    (hb : (bytesOfRV F (n + 3) mv).run z = (.ok bs, w))
    (agree : Rel (.error (.revert (errorData bs)), w) t) :
    Rel ((do EM.halt (.revert (errorData (← bytesOfRV F (n + 3) mv))) :
      EM E Γ (RVal E.layout (.tuple []))).run z) t := by
  rw [Src.run_bind_ok hb]
  exact agree

/-- Failed conversion preserves its own halt, rather than manufacturing an
Error payload. -/
theorem reason_error_compat {mv : RVal E.layout τ} {z w : EMState E Γ} {h : Halt}
    {t : TRes (Solidity.Out C s.H Δ)}
    (hb : (bytesOfRV F (n + 3) mv).run z = (.error h, w))
    (agree : Rel (.error h, w) t) :
    Rel ((do EM.halt (.revert (errorData (← bytesOfRV F (n + 3) mv))) :
      EM E Γ (RVal E.layout (.tuple []))).run z) t := by
  rw [Src.run_bind_err hb]
  exact agree

/-- Message evaluation failure can match a selected target branch only if that
branch's result agrees with the exact error. This also exposes the unmatched
true-condition/skipped-message case instead of excluding it. -/
theorem requireMsg_error_branch {x y z : EMState E Γ} {rv : RVal E.layout .bool}
    {h : Halt} {b : Bool}
    (hc : (evalE G F (n + 2) c plan ck).run x = (.ok rv, y))
    (hm : (evalE G F (n + 1) m plan ck).run y = (.error h, z))
    (ht : v.evalT s = .ok b)
    (agree : Rel (.error h, z)
      (if b then (Prog.run s yes).map (fun o => ⟨o.st.drop yes.ext, o.ext⟩)
       else (Prog.run s no).map fun o => ⟨o.st.drop no.ext, o.ext⟩)) :
    Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
      (Stmt.run s (.ite v yes no)) := by
  rw [(Src.requireMsg_operand G F n plan ck c m).2 hc hm, Tgt.ite_eq v yes no s ht]
  exact agree

/-- A failing condition stops before the message. -/
theorem requireMsg_condition_error {x y : EMState E Γ} {h : Halt} {e : THalt}
    (hc : (evalE G F (n + 2) c plan ck).run x = (.error h, y))
    (ht : v.evalT s = .error e) (agree : Rel (.error h, y) (.error e)) :
    Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
      (Stmt.run s (.ite v yes no)) := by
  rw [(Src.requireMsg_operand G F n plan ck c m (rv := .val (.bool true)) (x₂ := y)).1 hc,
    Tgt.guard_operand v yes no s ht]
  exact agree
/-- Source operands can succeed while the target guard read fails. Both
Source decisions keep their local compatibility obligation, with no exclusion. -/
theorem requireMsg_target_error {x y z : EMState E Γ} {rv : RVal E.layout .bool}
    {mv : RVal E.layout τ} {b : Bool} {e : THalt}
    (hc : (evalE G F (n + 2) c plan ck).run x = (.ok rv, y))
    (hm : (evalE G F (n + 1) m plan ck).run y = (.ok mv, z))
    (hv : rv.get = .ok (.bool b)) (ht : v.evalT s = .error e)
    (ok : b = true → Rel (.ok RVal.unit, z) (.error e))
    (err : b = false → Rel
      ((do EM.halt (.revert (errorData (← bytesOfRV F (n + 3) mv))) :
        EM E Γ (RVal E.layout (.tuple []))).run z) (.error e)) :
    Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
      (Stmt.run s (.ite v yes no)) := by
  rw [Src.requireMsg_eq G F n plan ck c m hc hm hv, Tgt.guard_operand v yes no s ht]
  cases b <;> first | exact err rfl | exact ok rfl

/-- The remaining mixed operand pairs: a failed Source condition against a
decided target, and a failed message against a failed target guard. -/
theorem requireMsg_operand_mixed {x y z : EMState E Γ} {rv : RVal E.layout .bool}
    {h : Halt} {e : THalt} {b : Bool} :
    ((evalE G F (n + 2) c plan ck).run x = (.error h, y) →
      v.evalT s = .ok b →
      Rel (.error h, y) (if b then (Prog.run s yes).map (fun o => ⟨o.st.drop yes.ext, o.ext⟩)
        else (Prog.run s no).map (fun o => ⟨o.st.drop no.ext, o.ext⟩)) →
      Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
        (Stmt.run s (.ite v yes no))) ∧
    ((evalE G F (n + 2) c plan ck).run x = (.ok rv, y) →
      (evalE G F (n + 1) m plan ck).run y = (.error h, z) → v.evalT s = .error e →
      Rel (.error h, z) (.error e) →
      Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
        (Stmt.run s (.ite v yes no))) := by
  constructor
  · intro hc ht agree
    rw [(Src.requireMsg_operand G F n plan ck c m (rv := rv) (x₂ := z)).1 hc,
      Tgt.ite_eq v yes no s ht]
    exact agree
  · intro hc hm ht agree
    rw [(Src.requireMsg_operand G F n plan ck c m).2 hc hm, Tgt.guard_operand v yes no s ht]
    exact agree

/-- A message capture failure precedes the target guard, just as Source message
failure precedes the Boolean test. The next statement is never executed. -/
theorem requireMsg_capture_error (cap : Stmt C Δ Δ₁) (next : Stmt C Δ₁ Δ₂)
    {x y z : EMState E Γ} {rv : RVal E.layout .bool} {h : Halt} {e : THalt}
    (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ₂) → Prop)
    (hc : (evalE G F (n + 2) c plan ck).run x = (.ok rv, y))
    (hm : (evalE G F (n + 1) m plan ck).run y = (.error h, z))
    (ht : Stmt.run s cap = .error e) (agree : Rel (.error h, z) (.error e)) :
    Rel ((evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x)
      (Prog.run s (.cons cap (.cons next .nil))) := by
  rw [(Src.requireMsg_operand G F n plan ck c m).2 hc hm,
    (Tgt.capture_then cap next s).1 ht]
  exact agree

end Message

/-- A successful target capture runs the continuation on its reached state.
The local compatibility obligation includes the real heap-extension transport;
this permits eager captures before applying the message/branch lemmas. -/
theorem capture_prefix {α : Type} {C : Contract} {Γ Δ Ω : Ctx}
    (cap : Stmt C Γ Δ) (k : TStep C Δ Ω) (s : State C Γ)
    (r : α) (Rel : α → TRes (Solidity.Out C s.H Ω) → Prop)
    (o : Solidity.Out C s.H Δ) (hc : cap.run s = .ok o)
    (agree : Rel r ((k o.st).map fun out => ⟨out.st, o.ext.trans out.ext⟩)) :
    Rel r (TRun.seq cap.runR k s) := by
  simp only [TRun.seq, show cap.runR s = .ok o from hc]
  exact agree

section Overflow
variable {C : Contract} {Γ Δ : Ctx} {α : Type}

/-- Overflow guard composition is relative to an explicit local Source result.
Checking, self-call checking and ignoring retain their distinct failure halts.
The continuation is needed only for a passing guard. -/
theorem overflow_compose (mode : OFMode) (self : Bool) (g : Solidity.Val C Γ .bool)
    (k : TStep C Γ Δ) (s : State C Γ) (r : α)
    (Rel : α → TRes (Solidity.Out C s.H Δ) → Prop) {b : Bool}
    (hg : g.evalT s = .ok b)
    (pass : b = true → Rel r (k s))
    (fail : b = false → Rel r (.error (ControlScope.Tgt.overflowHalt mode self))) :
    Rel r (TRun.seq (mode.guardStmt g self).runR k s) := by
  cases b with
  | true => rw [ControlScope.Tgt.guard_pass mode self g k s hg]; exact pass rfl
  | false => rw [ControlScope.Tgt.guard_fail mode self g k s hg]; exact fail rfl

/-- A guard operand error propagates before either overflow mode or body. -/
theorem overflow_error_compose (mode : OFMode) (self : Bool) (g : Solidity.Val C Γ .bool)
    (k : TStep C Γ Δ) (s : State C Γ) (r : α)
    (Rel : α → TRes (Solidity.Out C s.H Δ) → Prop) {e : THalt}
    (hg : g.evalT s = .error e) (agree : Rel r (.error e)) :
    Rel r (TRun.seq (mode.guardStmt g self).runR k s) := by
  have h := ControlScope.Tgt.guard_run mode self g s
  simp only [Stmt.run, hg, error_bind] at h
  simp only [TRun.seq, h]
  exact agree
end Overflow
end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlCheckCompose
