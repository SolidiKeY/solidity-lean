import Solidity.Syntax.Checked
import Solidity.Semantics.Run
import Solidity.Syntax.Elab.Stmt
/-!
Kernel controls for existing guard and loop-probe outcomes in unchecked-entry reconciliation.
These laws describe panic-guard continuations and complete loop-probe results.
They do not define a repaired entry or select an admission/error policy.
-/
namespace Solidity.Examples.ElabTotal.UncheckedEntryAdmissionV2
open Semantics

/-- Generated `if (!g) revert Panic(code)`: exact success and halt outcomes. -/
private theorem guard_complete_run {C : Contract} {Γ : Ctx}
    (σ : State C Γ) (code : Nat) (g : Val C Γ .bool) :
    (panicStmt code g).runR σ =
      match g.evalT σ with
      | .error h => .error h
      | .ok true => .ok ⟨σ, List.prefix_refl _⟩
      | .ok false => .error (THalt.ofData (encodePanic code)) := by
  change TRun.ite g .refl TRun.nil .refl
    (TRun.seq (TRun.revertData [.bytes (encodePanic code)]) TRun.nil) σ = _
  cases h : g.evalT σ with
  | error halt => simp only [TRun.ite, h, bind, Except.bind]
  | ok b =>
    cases b
    · simp [TRun.ite, h, boolT, TRun.seq, TRun.revertData,
        RevPart.evalT, bind, Except.bind, Except.map, pure, Except.pure]
    · simp only [TRun.ite, h, bind, Except.bind]
      rfl

/-- The guarded Solidity continuation runs in the identical full state on success. -/
private theorem guard_then_complete_run {C : Contract} {Γ Δ : Ctx}
    (σ : State C Γ) (code : Nat) (g : Val C Γ .bool) (tail : Prog C Γ Δ) :
    (Prog.cons (panicStmt code g) tail).runR σ =
      match g.evalT σ with
      | .error h => .error h
      | .ok true => tail.runR σ
      | .ok false => .error (THalt.ofData (encodePanic code)) := by
  change TRun.seq (panicStmt code g).runR tail.runR σ = _
  unfold TRun.seq
  rw [guard_complete_run]
  cases h : g.evalT σ with
  | error halt => rfl
  | ok b =>
    cases b
    · rfl
    · dsimp only
      cases tail.runR σ <;> rfl


/-- An ordered Solidity panic-check prefix retains the first halt and full continuation. -/
private theorem guards_then_complete_run {C : Contract} {Γ Δ : Ctx}
    (σ : State C Γ) (gs : Checked.PGuards C Γ) (tail : Prog C Γ Δ) :
    (gs.foldr (fun (code, g) rest => Prog.cons (panicStmt code g) rest) tail).runR σ =
      gs.foldr (fun (code, g) rest =>
        match g.evalT σ with
        | .error h => .error h
        | .ok true => rest
        | .ok false => .error (THalt.ofData (encodePanic code))) (tail.runR σ) := by
  induction gs with
  | nil => rfl
  | cons guard gs ih =>
    rcases guard with ⟨code, g⟩
    simp only [List.foldr_cons, guard_then_complete_run, ih]


/-- A Solidity loop probe restores locals/counter, retains its full memo, and checks the original expression. -/
private theorem loop_probe_complete_run (C : Contract) [FreshNames]
    (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (Γ : NCtx) (p : PrimTy) (e : RawExpr) (what : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    loopExprWith C hoist Γ p e what sc st memo =
      match hoist e sc st memo with
      | .error err => .error err
      | .ok (((P, _), _), afterMemo) =>
        if P.isEmpty then
          (check C Γ p e).map (fun v => ((v, st), afterMemo))
        else
          .error s!"{e.toStr}: a loop's {what} needs a statement before it (an effect, a call, \
            a cast, a narrow operation or a constructor), and is evaluated again each iteration" := by
  dsimp only [loopExprWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure]
  cases h : hoist e sc st memo with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨⟨P, rewritten⟩, after⟩, afterMemo⟩
    cases empty : P.isEmpty <;>
      simp [empty, checkIn, ElabM.lift, StateT.lift, Except.map]
    · rfl
    · cases check C Γ p e <;> rfl


/-- A quantified Solidity invariant restores its binder state but retains the body's complete memo. -/
private theorem invariant_binder_complete_run (C : Contract) [FreshNames]
    (loop : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p))
    (Γ : NCtx) (p : PrimTy) (x : String) (body : RawInv)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    loopQWith C loop Γ (.all p x body) sc st memo =
      match loopQWith C loop ((Var.ofName x, .val p) :: Γ) body
          sc ((x, .val p) :: st.1, st.2) memo with
      | .error err => .error err
      | .ok ((q, _), afterMemo) =>
        .ok ((.all (Var.ofName x) p q, st), afterMemo) := by
  dsimp only [loopQWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure]
  cases loopQWith C loop ((Var.ofName x, .val p) :: Γ) body
      sc ((x, .val p) :: st.1, st.2) memo <;> rfl

/-- Solidity quantified specifications consult only the Boolean invariant callback, even beneath binders. -/
private theorem invariant_callback_congr (C : Contract) [FreshNames]
    (left right : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p))
    (h : ∀ Γ e, left Γ .bool e "invariant" = right Γ .bool e "invariant")
    (Γ : NCtx) (body : RawInv) :
    loopQWith C left Γ body = loopQWith C right Γ body := by
  induction body generalizing Γ with
  | expr e => simp only [loopQWith, h]
  | imp a b => simp only [loopQWith, h]
  | all p x body ih => simp only [loopQWith, ih]

end Solidity.Examples.ElabTotal.UncheckedEntryAdmissionV2
