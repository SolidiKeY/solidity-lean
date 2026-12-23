import Solidity.Calculus.Sound
import Solidity.Calculus.Symex
import Solidity.Calculus.Sound.LoopAnnUnwind

/-!
# An obligation with turns of its annotated loops unwound

Two forms of what the rule of `Calculus/Sound/LoopAnnUnwind.lean` gives of an obligation `f`,
both in the rules `Proves` has:

* `turns% k f`: every written invariant of `f` read as `unwind k`, also in a called body or a
  modifier.  It is `k` turns by the rule, then `loopExit`: `Stmt.step` gives such a loop the
  rule's own premise (`step_unwind_eq`).  A run reads no annotation, so `f` and `turns% k f`
  hold in the same states by `Iff.rfl`.
* `unwindFml n g φ`: each annotated loop of `φ`'s own program with `n` turns written out
  (`loopTurns`), the loop left annotated `g` of what was written.  `valid_of_unwindFml`: `φ`
  holds where it is derived.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity

variable {C : Contract} {Γ Γ₁ : Ctx}

open Lean Meta Elab Term in
/-- `turns% k f`: the formula `f` names, each `LoopAnn.inv …` in it `LoopAnn.unwind k`. -/
elab "turns% " k:num f:ident : term => do
  let e ← Symex.evaluable (Lean.mkConst (← realizeGlobalConstNoOverloadWithInfo f))
  return e.replace fun s =>
    if s.isAppOfArity ``LoopAnn.inv 6 then
      some (mkApp3 (Lean.mkConst ``LoopAnn.unwind) (s.getArg! 0) (s.getArg! 1)
        (mkNatLit k.getNat))
    else none

open Lean Elab Term in
/-- `written% f`: the formula `f` names, as a term with code. -/
elab "written% " f:ident : term => do
  Symex.evaluable (Lean.mkConst (← realizeGlobalConstNoOverloadWithInfo f))

/-- How a rule's use annotates the loop left: from the loop's condition and annotation. -/
abbrev Choice := {C : Contract} → {Γ : Ctx} → Val C Γ .bool → LoopAnn C Γ → LoopAnn C Γ

/-- The written annotation kept. -/
def kept : Choice := fun _ a => a

/-- The written invariant `I` kept past the first head of a lowered `do … while`, whose
condition is `first || c`: `I && !first`.  Any other annotation as it is. -/
def keptPastFirst : Choice
  | _, _, .binop .or _ _ (@Val.simple _ _ .bool (.local x)) _, .inv I dec brk qs =>
    .inv (.binop (p := .bool) .and rfl rfl I
      (.unop (p := .bool) .not rfl rfl (.simple (.local x)))) dec brk qs
  | _, _, _, a => a

/-- A loop with a written invariant, `n` turns written out; another statement as it is. -/
def unwindStmt (n : Nat) (g : Choice) : {Γ Γ₁ : Ctx} → Stmt C Γ Γ₁ → Stmt C Γ Γ₁
  | _, _, .loop (.inv I dec brk qs) c body => loopTurns (g c (.inv I dec brk qs)) c body n
  | _, _, s => s

theorem runSt_unwindStmt (n : Nat) (g : Choice) (s : Stmt C Γ Γ₁) (σ : State C Γ) :
    Stmt.runSt σ (unwindStmt n g s) = Stmt.runSt σ s := by
  cases s with
  | loop a c body => cases a <;> first | rfl | exact Stmt.runSt_loopTurns _ _ _ _ n σ
  | _ => rfl

/-- `unwindStmt` at each statement of a program, not inside them. -/
def unwindProg (n : Nat) (g : Choice) : {Γ Γ₁ : Ctx} → Prog C Γ Γ₁ → Prog C Γ Γ₁
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (unwindStmt n g s) (unwindProg n g P)

theorem runSt_unwindProg (n : Nat) (g : Choice) : {Γ Γ₁ : Ctx} → (P : Prog C Γ Γ₁) →
    ∀ σ : State C Γ, Prog.runSt σ (unwindProg n g P) = Prog.runSt σ P
  | _, _, .nil, _ => rfl
  | _, _, .cons s P, σ => by
    unfold unwindProg
    rw [Prog.runSt_cons, Prog.runSt_cons, runSt_unwindStmt]
    exact congrArg _ (funext fun τ => runSt_unwindProg n g P τ)

/-- `unwindProg` in the program of an obligation, behind its premises and parameters. -/
def unwindFml (n : Nat) (g : Choice) : {Γ : Ctx} → Fml C Γ → Fml C Γ
  | _, .imp a φ => .imp a (unwindFml n g φ)
  | _, .all x p φ => .all x p (unwindFml n g φ)
  | _, .modal m P κ φ => .modal m (unwindProg n g P) κ φ
  | _, φ => φ

theorem holds_unwindFml (n : Nat) (g : Choice) : {Γ : Ctx} → (φ : Fml C Γ) →
    ∀ σ : State C Γ, holds σ (unwindFml n g φ) → holds σ φ
  | _, .imp _ φ, σ, h => fun ha => holds_unwindFml n g φ σ (h ha)
  | _, .all _ _ φ, _, h => fun v => holds_unwindFml n g φ _ (h v)
  | _, .modal m P κ φ, σ, h => by
    unfold unwindFml at h
    rw [holds_modal_iff, runSt_unwindProg] at h
    exact (holds_modal_iff σ P κ φ).2 h
  | _, .tt, _, h | _, .eq .., _, h | _, .wellFormed _, _, h | _, .not _, _, h
  | _, .and .., _, h | _, .upd .., _, h | _, .havoc _, _, h | _, .bind .., _, h
  | _, .anon .., _, h | _, .allocAll .., _, h | _, .grow _, _, h => h

/-- **An obligation holds in the model where its unwound form is derived.** -/
theorem valid_of_unwindFml {n : Nat} {g : Choice} {φ : Fml C []}
    (h : Proves C .all [] .nil (unwindFml n g φ)) : Fml.Valid φ :=
  fun σ => holds_unwindFml n g φ σ (h.fmlValid σ)

end Solidity.Taclets.Remaining.LoopsUnwound
