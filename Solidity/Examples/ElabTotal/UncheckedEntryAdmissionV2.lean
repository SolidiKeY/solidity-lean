import Solidity.Syntax.Checked
import Solidity.Semantics.Run
import Solidity.Syntax.Elab.Stmt
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Goals.LoweringDiagramV3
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

/-- The actual Solidity loop arm routes only its condition to a replacement callback.
Specifications retain their callbacks, but consume the replacement's returned state. -/
private theorem local_loop_condition_route (C : Contract) [FreshNames]
    (rc : ElabRec C)
    (replacement : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p))
    (annotation : RawLoopSpec) (condition : RawExpr) (body : List RawStmt) :
    elabStmt1With C
      { rc with loopExpr := fun Γ p e label =>
          if label = "condition" then replacement Γ p e label else rc.loopExpr Γ p e label }
      (.loop annotation condition body) = (do
        let Γ ← nctx
        let c ← replacement Γ .bool condition "condition"
        let a := if annotation.inv.isEmpty && !annotation.qinv.isEmpty then
            { annotation with inv := [.bool true] } else annotation
        let a : LoopAnn C Γ.ctx ← match a.inv, a.unwind with
          | [], u => do
            if a.dec.isSome then throw "a loop's `decreases` clause without an `invariant`"
            pure (u.map LoopAnn.unwind |>.getD LoopAnn.auto)
          | i :: is, none => do
            let I ← rc.loopExpr Γ .bool
              (RawExpr.andAll (i :: is).dropLast ((i :: is).getLast?.getD i)) "invariant"
            let qs ← a.qinv.mapM (rc.loopQ Γ)
            match a.dec with
            | some (.tuple (first :: second :: rest)) =>
              let first ← rc.loopExpr Γ .uint first "variant component"
              let second ← rc.loopExpr Γ .uint second "variant component"
              let rest ← rest.mapM fun d => rc.loopExpr Γ .uint d "variant component"
              pure (.invLex I (.cons first (.cons second (.ofList rest))) a.brk qs)
            | some (.tuple _) => throw "a loop's lexicographic variant needs at least two components"
            | dec => pure (.inv I
                (← dec.mapM fun d => rc.loopExpr Γ .uint d "variant") a.brk qs)
          | _ :: _, some _ => throw "a loop has an `invariant` or an `unwind` clause, not both"
        pure [.of Γ (.loop a c (← rc.elabScope Γ body).2)]) := by
  rfl

open Goals.Shrink.Lowering in
/-- Replacing Solidity output fields preserves exact input linkage at every caller site.
This does not supply an elaboration receipt, placement, acceptance or association. -/
private theorem output_linkage_update (b : Body) (u : Emitted)
    (after : Correctness.Lowering.Checker.Snapshot) (code : SProg u.C)
    (placed : Blk u.C u.Γ) :
    let changed : Emitted := { u with output :=
      { u.output with afterElab := after, elaborated := code, program := placed } }
    (Lowered b changed ↔ Lowered b u) ∧
    (Threaded b changed ↔ Threaded b u) ∧
    (ThreadedV2 b changed ↔ ThreadedV2 b u) := by
  cases b.site <;> exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Intrinsic condition at the full-width signed-loop boundary; no producer receipt is asserted. -/
private def signed_loop_boundary {C : Contract} {Γ : Ctx} (wrapping : Bool) : Val C Γ .bool :=
  let a : Val C Γ .int := .simple (.lit (2^255 - 1) (by decide +kernel))
  let b : Val C Γ .int := .simple (.lit 1 (by decide))
  let sum := if wrapping then
      UncheckedEntryV2.signedWord 256 (.binop .addW rfl rfl
        (.unop .toUint rfl rfl a) (.unop .toUint rfl rfl b))
    else .binop .add rfl rfl a b
  .binop .lt rfl rfl sum (.simple (.lit 0 (by decide)))

private instance {α : Type} [DecidableEq α] : DecidableEq (TRes α) := fun a b =>
  match a, b with
  | .error x, .error y => decidable_of_iff (x = y)
      (by constructor <;> intro h <;> cases h <;> rfl)
  | .ok x, .ok y => decidable_of_iff (x = y)
      (by constructor <;> intro h <;> cases h <;> rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- `(maxInt256 + 1) < 0`: wrapping returns true; ordinary intrinsic addition halts exactly. -/
private theorem signed_loop_boundary_run {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    (signed_loop_boundary true).evalT σ = .ok true ∧
    (signed_loop_boundary false).evalT σ = .error .revert := by
  have state_free (wrapping : Bool) :
      (signed_loop_boundary wrapping).evalT σ =
        (signed_loop_boundary (C := { vars := [] }) (Γ := []) wrapping).evalT
          (State.init { vars := [] }) := by
    cases wrapping <;> rfl
  rw [state_free true, state_free false]
  decide +kernel

end Solidity.Examples.ElabTotal.UncheckedEntryAdmissionV2
