import Solidity.Calculus.Sound.LoopAnnUnwind
import Solidity.Taclets.Remaining.LoopsDoWhile.FirstIteration
import Solidity.Calculus.ProvesDerive
import Solidity.Tools.Counterexample

/-!
# An obligation with its annotated loops unwound

What the rule of `Calculus/Sound/LoopAnnUnwind.lean` gives of an obligation, written so that
the rules `Proves` has now derive the rest:

* `turns% k f`: every written invariant of `f` read as `unwind k`, also in a called body or a
  modifier.  `k` turns and `loopExit`: at such a loop `Stmt.step` gives the rule's own premise
  with `unwind (k - 1)` left (`step_unwind_eq`).  A run reads no annotation, so `f` and
  `turns% k f` hold in the same states by `Iff.rfl`.
* `LoopsDoWhile.unwindFml f`: one turn, the loop left with `I && !first` (`unwound_eq`).
* `turnKept% f`: one turn, the loop left with the invariant `I` as written.

`fromHead` closes a leaf from its loop head on, the context before it dropped, and
`leafOf% leafN φ` states a leaf, so that each is a declaration with a budget of its own.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- The first iteration `unwindFml` writes out is one turn of the rule. -/
theorem unwound_eq (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    LoopsDoWhile.unwound a c body = loopTurns a c body 1 := rfl

open Lean Meta Elab Term in
/-- `turns% k f`: the formula `f` names, each `LoopAnn.inv …` in it `LoopAnn.unwind k`. -/
elab "turns% " k:num f:ident : term => do
  let e ← Symex.evaluable (Lean.mkConst (← realizeGlobalConstNoOverloadWithInfo f))
  return e.replace fun s =>
    if s.isAppOfArity ``LoopAnn.inv 6 then
      some (mkApp3 (Lean.mkConst ``LoopAnn.unwind) (s.getArg! 0) (s.getArg! 1) (mkNatLit k.getNat))
    else none

open Lean Meta Elab Term in
/-- `turnKept% f`: the formula `f` names, one turn of each outermost loop with a written
invariant written out, the loop left with that invariant. -/
elab "turnKept% " f:ident : term => do
  let e ← Symex.evaluable (Lean.mkConst (← realizeGlobalConstNoOverloadWithInfo f))
  return e.replace fun s =>
    if s.isAppOfArity ``Stmt.loop 6 && (s.getArg! 3).isAppOf ``LoopAnn.inv then
      some (mkAppN (Lean.mkConst ``loopTurns) (s.getAppArgs.push (mkNatLit 1)))
    else none

open Lean Meta Elab Term Tactic in
/-- `leafOf% leafN φ`: the sequent `sol_prove (steps := 512)` leaves of `⊢ φ` as `leafN`. -/
elab "leafOf% " n:ident φ:term : term => do
  let ty ← elabType (← `(⊢ $φ))
  synthesizeSyntheticMVarsNoPostponing
  let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ty)
  for l in ← Tactic.run g.mvarId! (evalTactic (← `(tactic| sol_prove (steps := 512)))) do
    if (← l.getTag).eraseMacroScopes == n.getId then return ← instantiateMVars (← l.getType)
  throwErrorAt n "`sol_prove` leaves no such leaf"

/-- A sequent cut at its last `{anon(xs)}`, the loop head: the entries from there on moved into
the goal. -/
def atHead : {Γ : Ctx} → Hyps C [] Γ → Fml C Γ → Option (Seq.SLeaf C)
  | _, .nil, _ => none
  | _, .pre H a, φ => atHead H (.imp a φ)
  | _, .upd H m U, φ => atHead H (.upd m U φ)
  | _, .havoc H, φ => atHead H (.havoc φ)
  | _, .all H x p, φ => atHead H (.all x p φ)
  | _, .bind H m x t, φ => atHead H (.bind m x t φ)
  | _, .anon H xs, φ => some ⟨_, H, .anon xs φ⟩
  | _, .allocAll H x A, φ => atHead H (.allocAll x A φ)
  | _, .grow H, φ => atHead H (.grow φ)

theorem wrap_atHead : {Γ : Ctx} → (H : Hyps C [] Γ) → (φ : Fml C Γ) → ∀ {l},
    atHead H φ = some l → l.2.1.wrap l.2.2 = H.wrap φ
  | _, .nil, _, _, h => nomatch h
  | _, .pre H a, φ, _, h => wrap_atHead H (.imp a φ) h
  | _, .upd H m U, φ, _, h => wrap_atHead H (.upd m U φ) h
  | _, .havoc H, φ, _, h => wrap_atHead H (.havoc φ) h
  | _, .all H x p, φ, _, h => wrap_atHead H (.all x p φ) h
  | _, .bind H m x t, φ, _, h => wrap_atHead H (.bind m x t φ) h
  | _, .anon _ _, _, _, h => by cases h; rfl
  | _, .allocAll H x A, φ, _, h => wrap_atHead H (.allocAll x A φ) h
  | _, .grow H, φ, _, h => wrap_atHead H (.grow φ) h

/-- **A leaf from its loop head on**: it is derived where what follows the head holds in every
state there. -/
theorem fromHead {Γ Δ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} {H' : Hyps C [] Δ} {ψ : Fml C Δ}
    (h : atHead H φ = some ⟨Δ, H', ψ⟩) (hv : ∀ σ : State C Δ, holds σ ψ)
    (hb : H'.boxOnly = true := by rfl) (hm : (H.wrap φ).modalFree = true := by rfl) :
    Proves C .all [] H φ :=
  .closeHolds (by rw [← wrap_atHead H φ h]; exact H'.wrap_valid hb hv) hm

end Solidity.Taclets.Remaining.LoopsUnwound
