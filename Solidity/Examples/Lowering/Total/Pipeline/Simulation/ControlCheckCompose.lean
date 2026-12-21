import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Source.AssumptionV2.Execution
/-! Positive and separating controls for check composition. These are intrinsic
model claims, not bytecode or external EVM tests. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlCheckCompose
open Solidity.Source
open Correctness.Lowering.Total.Pipeline.Simulation
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlCheckCompose
variable {E : Env} {Γ : RCtx} (G : Glob E) (F : Fr) (n : Nat) (x : EMState E Γ)
  {C : Contract} {Δ : Ctx} (s : State C Δ)
/-- `require(true)` carries an arbitrary local success relation to both runs. -/
example (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ) → Prop)
    (ok : Rel (.ok RVal.unit, x) (.ok ⟨s, List.prefix_refl _⟩)) :
    Rel ((evalBuiltin G F (n + 3) .require (.cons (.bool true) .nil) (.tuple [])).run x)
      (Stmt.run s (.require (.simple (.bool true)))) :=
  require_compose G F n none true (.bool true) _ s Rel rfl rfl rfl
    (fun _ => ok) (fun h => nomatch h)
/-- `assert(false)` composes with the code-less target panic, preserving the
Source panic bytes in the relation's premise. -/
example (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ) → Prop)
    (err : Rel (.error (.revert (panicData .assert)), x) (.error .panic)) :
    Rel ((evalBuiltin G F (n + 3) .assert (.cons (.bool false) .nil) (.tuple [])).run x)
      (Stmt.run s (.assert (.simple (.bool false)))) :=
  assert_compose G F n none true (.bool false) _ s Rel rfl rfl rfl
    (fun h => nomatch h) (fun _ => err)
/-- A retained false message composes through conversion and the selected
revert-data branch, with no premise on the unselected branch. -/
example (bs : Roadmap.Bytes) (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ) → Prop)
    (err : Rel (.error (.revert (errorData bs)), x)
      (.error (THalt.ofData (Semantics.encodeError bs)))) :
    Rel ((evalBuiltin G F (n + 4) .require
      (.cons (.bool false) (.cons (.str bs) .nil)) (.tuple [])).run x)
      (Stmt.run s (.ite (.simple (.bool false)) .nil
        (.cons (.revertData [.bytes (Semantics.encodeError bs)]) .nil))) := by
  apply requireMsg_compose G F n none true (.bool false) (.str bs) _ _ _ s Rel
    rfl rfl rfl rfl
  · intro h; cases h
  · intro _
    apply reason_compat F n s Rel (bs := bs) rfl
    change Rel (.error (.revert (errorData bs)), x) (.error (THalt.ofData (Semantics.encodeError bs ++ [])))
    simpa only [List.append_nil] using err
/-- The selected self-call assert branch carries Panic(1), not the overflow
panic code. -/
example (Rel : Result E Γ → TRes (Solidity.Out C s.H Δ) → Prop)
    (err : Rel (.error (.revert (panicData .assert)), x)
      (.error (THalt.ofData (Semantics.encodePanic 1)))) :
    Rel ((evalBuiltin G F (n + 3) .assert (.cons (.bool false) .nil) (.tuple [])).run x)
      (Stmt.run s (.ite (.simple (.bool false)) .nil
        (.cons (.revertData [.bytes (Semantics.encodePanic 1)]) .nil))) := by
  apply assert_branch_compose G F n none true (.bool false) _ s Rel _ _ rfl rfl rfl
  · intro h; cases h
  · intro _; exact err
/-- Successful eager message evaluation uses the concrete post-message state
in the relation even when the target true branch is empty. -/
example (bs : Roadmap.Bytes) :
    let r := (evalBuiltin G F (n + 4) .require
      (.cons (.bool true) (.cons (.str bs) .nil)) (.tuple [])).run x
    let t := Stmt.run s (.ite (.simple (.bool true)) .nil (.cons .revert .nil))
    r.2 = x ∧ t = .ok ⟨s, List.prefix_refl _⟩ := by
  apply requireMsg_compose G F n none true (.bool true) (.str bs) _ _ _ s
    (fun r t => r.2 = x ∧ t = .ok ⟨s, List.prefix_refl _⟩) rfl rfl rfl rfl
  · intro _; exact ⟨rfl, rfl⟩
  · intro h; cases h
/-- A well-typed string message times out even though the condition is true.
The target branch that skips it succeeds: unconditional matching is false. -/
example :
    (evalBuiltin G F 4 .require (.cons (.bool true)
      (.cons (.cond (.bool true) (.str []) (.str [])) .nil)) (.tuple [])).run x =
        (.error .timeout, x) ∧
    Stmt.run s (.ite (.simple (.bool true)) .nil (.cons .revert .nil)) =
      .ok ⟨s, List.prefix_refl _⟩ :=
  requireMsg_error_branch G F 0 none true (.bool true) _ _ .nil (.cons .revert .nil) s
    (fun r t => r = (.error .timeout, x) ∧ t = .ok ⟨s, List.prefix_refl _⟩)
    rfl rfl rfl ⟨rfl, rfl⟩
/-- `require(true, a = b)` updates the first memory-string reference before
succeeding. Success does not license discarding the message's local effects. -/
example {Γ₀ : RCtx} (l : Locals E.layout Γ₀) (st : St E) (a b : Nat) :
    (evalBuiltin G F (n + 6) .require
      (.cons (.bool true) (.cons
        (.assign (.local .here) (.local (.there .here))) .nil)) (.tuple [])).run
      ((.cons (.memRef (τ := .string .memory) rfl a)
        (.cons (.memRef (τ := .string .memory) rfl b) l)), st) =
      (.ok RVal.unit, (.cons (.memRef rfl b) (.cons (.memRef rfl b) l), st)) :=
  (ControlAbrupt.Src.requireMsg_eq G F (n + 2) none true (.bool true) _
    (b := true) rfl rfl rfl).trans rfl
/-- Distinct references make the eager update observationally different from
the unchanged locals of a skipped evaluation. -/
example {Γ₀ : RCtx} (l : Locals E.layout Γ₀) :
    (Locals.cons (.memRef (τ := .string .memory) rfl 1)
      (.cons (.memRef (τ := .string .memory) rfl 1) l)) ≠
    (.cons (.memRef rfl 0) (.cons (.memRef rfl 1) l)) := by
  intro h; cases h
/-- Concrete payload agreement for `require(false)` is derived, not supplied
as a whole-run premise. -/
example :
    let r := (evalBuiltin G F (n + 3) .require (.cons (.bool false) .nil) (.tuple [])).run x
    let t := Stmt.run s (.require (.simple (.bool false)))
    ∃ d, r.1 = .error (.revert d) ∧ t = .error (THalt.ofData d) := by
  apply check_selected_total G F n none true (.bool false) _ s
    (fun r t => ∃ d, r.1 = .error (.revert d) ∧ t = .error (THalt.ofData d)) false rfl rfl
  intro t ht; exact ⟨(fun h => nomatch h), fun _ => ⟨[], rfl, ht⟩⟩
/-- The intrinsic Boolean expression `8 / 0 == 0` fails while reading its operand. -/
private def badGuard : Solidity.Val C Δ .bool :=
  .binop .eqB (p := .uint) rfl rfl
    (.binop .div rfl rfl (.simple (.lit 8 rfl)) (.simple (.lit 0 rfl)))
    (.simple (.lit 0 rfl))
/-- Concrete operand failures compose without identifying timeout and revert. -/
example :
    ((evalBuiltin G F 3 .require
      (.cons (.cond (.bool true) (.bool true) (.bool false)) .nil) (.tuple [])).run x).1 =
        .error .timeout ∧ Stmt.run s (.require badGuard) = .error .revert :=
  (check_error_compose G F 0 none true _ badGuard s
    (fun r t => r.1 = .error .timeout ∧ t = .error .revert) rfl rfl ⟨rfl, rfl⟩).1
private def delay {τ : STy} (e : RExpr E Γ τ) : RExpr E Γ τ := .cond (.bool true) e e
private abbrev fails (s : State C Δ) (r : Result E Γ) (t : TRes (Solidity.Out C s.H Δ)) :=
  r.1 = .error .timeout ∧ t = .error .revert
private abbrev skips (s : State C Δ) (r : Result E Γ) (t : TRes (Solidity.Out C s.H Δ)) :=
  r.1 = .error .timeout ∧ t = .ok ⟨s, List.prefix_refl _⟩
/-- An assert guard error prevents branch selection. -/
example : fails s ((evalBuiltin G F 3 .assert (.cons (delay (.bool true)) .nil) (.tuple [])).run x)
    (Stmt.run s (.ite badGuard .nil .nil)) :=
  assert_branch_error G F 0 none true _ badGuard s (fails s) .nil .nil rfl rfl ⟨rfl, rfl⟩
/-- A timed-out Source operand and a decided true target remain different. -/
example : skips s ((evalBuiltin G F 3 .require (.cons (delay (.bool true)) .nil) (.tuple [])).run x)
    (Stmt.run s (.require (.simple (.bool true)))) :=
  (check_error_decided G F 0 none true _ _ s (skips s) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1
/-- The Source condition can fail before its message, while the target read reverts. -/
example : fails s ((evalBuiltin G F 4 .require
    (.cons (delay (delay (.bool true))) (.cons (.str []) .nil)) (.tuple [])).run x)
    (Stmt.run s (.ite badGuard .nil .nil)) :=
  requireMsg_condition_error G F 0 none true _ _ badGuard .nil .nil s (fails s) rfl rfl ⟨rfl, rfl⟩
/-- Source success is not identified with a target guard error. -/
example : ((evalBuiltin G F 4 .require (.cons (.bool true) (.cons (.str []) .nil)) (.tuple [])).run x).1 =
    .ok RVal.unit ∧ Stmt.run s (.ite badGuard .nil .nil) = .error .revert :=
  requireMsg_target_error G F 0 none true _ _ badGuard .nil .nil s
    (fun r t => r.1 = .ok RVal.unit ∧ t = .error .revert) rfl rfl rfl rfl
    (fun _ => ⟨rfl, rfl⟩) (fun h => nomatch h)
/-- Both mixed operand pairs are exposed without excluding either execution. -/
example : skips s ((evalBuiltin G F 4 .require
    (.cons (delay (delay (.bool true))) (.cons (.str []) .nil)) (.tuple [])).run x)
    (Stmt.run s (.ite (.simple (.bool true)) .nil .nil)) :=
  (requireMsg_operand_mixed G F 0 none true _ _ _ .nil .nil s (skips s)
    (rv := .val (.bool true)) (z := x) (e := .revert)).1 rfl rfl ⟨rfl, rfl⟩
example : fails s ((evalBuiltin G F 4 .require
    (.cons (.bool true) (.cons (delay (.str [])) .nil)) (.tuple [])).run x)
    (Stmt.run s (.ite badGuard .nil .nil)) :=
  (requireMsg_operand_mixed G F 0 none true _ _ badGuard .nil .nil s (fails s)
    (b := true)).2 rfl rfl rfl ⟨rfl, rfl⟩
/-- A failed target capture stops before the following assertion. -/
example : fails s ((evalBuiltin G F 4 .require
    (.cons (.bool true) (.cons (delay (.str [])) .nil)) (.tuple [])).run x)
    (Prog.run s (.cons (.require badGuard) (.cons (.assert (.simple (.bool true))) .nil))) :=
  requireMsg_capture_error G F 0 none true _ _ s _ _ (fails s) rfl rfl rfl ⟨rfl, rfl⟩
/-- A successful local capture reaches the actual reverting continuation. -/
example : TRun.seq (Stmt.declLocal .bool (.user "captured") (some (.simple (.bool true)))).runR
    (fun st => (.error .revert : TRes (Solidity.Out C st.H (.val .bool :: Δ)))) s = .error .revert :=
  capture_prefix _ _ s () (fun _ t => t = .error .revert) _ rfl rfl
/-- A conversion failure and a target guard operand failure retain their exact
halts, as local propagation obligations; the operand halt is a revert, not exhaustion. -/
example {τ : STy} (mv : RVal E.layout τ) (y : EMState E Γ)
    (hb : (bytesOfRV F (n + 3) mv).run x = (.error .timeout, y))
    (g : Solidity.Val C Δ .bool) (hg : g.evalT s = .error .revert) (k : TStep C Δ Δ) :
    ((do EM.halt (.revert (errorData (← bytesOfRV F (n + 3) mv))) :
      EM E Γ (RVal E.layout (.tuple []))).run x).1 = .error .timeout ∧
    TRun.seq (OFMode.ignoring.guardStmt g false).runR k s = .error .revert := by
  constructor
  · exact reason_error_compat F n s (fun r (_ : TRes (Solidity.Out C s.H Δ)) =>
      r.1 = .error .timeout) (t := .error .revert) hb rfl
  · exact overflow_error_compose .ignoring false g k s ()
      (fun _ t => t = .error .revert) hg rfl
/-- Retained versus unretained message payloads remain separated for every
message, even the empty string. -/
example (bs : Roadmap.Bytes) : ¬ ControlAbrupt.Agree.HaltAgrees (errorData bs) .revert :=
  ControlAbrupt.Agree.requireMsg_unretained bs
/-- The selected overflow failure composes in every mode without running the
continuation, whose result is unconstrained. -/
example (mode : OFMode) (self : Bool) (k : TStep C Δ Δ)
    (Rel : Unit → TRes (Solidity.Out C s.H Δ) → Prop)
    (err : Rel () (.error (ControlScope.Tgt.overflowHalt mode self))) :
    Rel () (TRun.seq (mode.guardStmt (.simple (.bool false)) self).runR k s) :=
  overflow_compose mode self _ k s () Rel rfl (fun h => nomatch h) (fun _ => err)
/-- Passing overflow guards preserve the actual continuation result in all
modes; ordinary and self-call failures carry different concrete halts. -/
example (mode : OFMode) (self : Bool) (k : TStep C Δ Δ) :
    TRun.seq (mode.guardStmt (.simple (.bool true)) self).runR k s = k s ∧
    TRun.seq (OFMode.checking.guardStmt (.simple (.bool false)) false).runR k s = .error .panic ∧
    TRun.seq (OFMode.checking.guardStmt (.simple (.bool false)) true).runR k s =
      .error (THalt.ofData (Semantics.encodePanic 0x11)) :=
  ⟨ControlScope.Tgt.guard_pass mode self _ k s rfl,
    ControlScope.Tgt.guard_fail .checking false _ k s rfl,
    ControlScope.Tgt.guard_fail .checking true _ k s rfl⟩
/-- Neither ignoring-mode exhaustion nor divergence matches any Source revert
payload under the existing exact halt compatibility. -/
example (d : Roadmap.Bytes) :
    ¬ ControlAbrupt.Agree.HaltAgrees d .exhausted ∧
    ¬ ControlAbrupt.Agree.HaltAgrees d .diverge := by
  cases d <;> simp [ControlAbrupt.Agree.HaltAgrees, THalt.ofData]
/-- Ignoring overflow exhausts and cannot be reclassified as divergence. -/
example (k : TStep C Δ Δ) :
    TRun.seq (OFMode.ignoring.guardStmt (.simple (.bool false)) false).runR k s =
      .error .exhausted ∧
    TRun.seq (OFMode.ignoring.guardStmt (.simple (.bool false)) false).runR k s ≠
      .error .diverge := by
  rw [ControlScope.Tgt.guard_fail .ignoring false _ k s rfl]
  exact ⟨rfl, nofun⟩
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlCheckCompose
