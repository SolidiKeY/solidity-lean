import Solidity.Solkey.Taclets.Loops
import Solidity.Calculus.Sound.LoopAnnUnwind
import Solidity.Taclets.Remaining.LoopsDoWhile.FirstIteration
import Solidity.Calculus.ProvesDerive
import Solidity.Taclets.Remaining.LoopsReturn.Instance

/-!
# An obligation with its annotated loops unwound

What the rule of `Calculus/Sound/LoopAnnUnwind.lean` gives of an obligation, written so that
the rules `Proves` has now derive the rest:

* `LoopsReturn`'s `unwound% k f`: every `inv` annotation of `f` read as `unwind k`, also in a called body or a
  modifier.  At such a loop `Stmt.step` gives the rule's own premise, `unwind (k - 1)` left
  (`step_unwind_eq`).  That a derivation of `unwound% k f` becomes one of `f` with `k` uses of
  the rule is expected, not proved.
* `LoopsDoWhile.unwindFml f`: one turn, the loop left with `I && !first` (`unwound_eq`).
* `turnKept% f`: one turn, the loop left with the invariant `I` as written.

`fromHead` closes a leaf from its loop head on, the context before it dropped.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- The first iteration `unwindFml` writes out is one turn of the rule. -/
theorem unwound_eq (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    LoopsDoWhile.unwound a c body = loopTurns a c body 1 := rfl

open Lean Meta Elab Term in
/-- `turnKept% f`: the formula `f` names, one turn of each outermost loop with a written
invariant written out, the loop left with that invariant; an error where `f` has none. -/
elab "turnKept% " f:ident : term => do
  let e ← Symex.evaluable (Lean.mkConst (← realizeGlobalConstNoOverloadWithInfo f))
  let r := e.replace fun s =>
    if s.isAppOfArity ``Stmt.loop 6 && (s.getArg! 3).isAppOf ``LoopAnn.inv then
      some (mkAppN (Lean.mkConst ``loopTurns) (s.getAppArgs.push (mkNatLit 1)))
    else none
  if r == e then throwErrorAt f "no loop with a written invariant"
  return r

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

theorem wrap_atHead {H : Hyps C [] Γ} {φ : Fml C Γ} {l : Seq.SLeaf C}
    (h : atHead H φ = some l) : l.2.1.wrap l.2.2 = H.wrap φ := by
  fun_induction atHead H φ with
  | case1 => cases h
  | case7 => cases h; rfl
  | _ => rename_i ih; exact ih h

/-- **A leaf from its loop head on**: it is derived where what follows the head holds in every
state there. -/
theorem fromHead {Γ Δ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} {H' : Hyps C [] Δ} {ψ : Fml C Δ}
    (h : atHead H φ = some ⟨Δ, H', ψ⟩) (hv : ∀ σ : State C Δ, holds σ ψ)
    (hb : H'.boxOnly = true := by rfl) (hm : (H.wrap φ).modalFree = true := by rfl) :
    Proves C .all [] H φ :=
  .closeHolds (by rw [← wrap_atHead h]; exact H'.wrap_valid hb hv) hm

end Solidity.Taclets.Remaining.LoopsUnwound
