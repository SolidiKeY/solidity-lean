import Solidity.Calculus.Blocks

/-!
# Turns of a loop, written out

The program a rule that unwinds an annotated loop has for its premise; apart from the proofs,
so that `Calculus/Proves.lean` can import it.
-/

namespace Solidity

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- `n` turns of `while (c) body` written out, then the loop annotated `a'`:
`if (c) { { body } if (c) { { body } while (c) body } }` for `n = 2`. -/
def loopTurns (a' : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) : Nat → Stmt C Γ Γ
  | 0 => .loop a' c body
  | n + 1 => .ite c (.cons (.block body) (.cons (loopTurns a' c body n) .nil)) .nil

/-- One turn of a loop with any annotation: `⟨[ while (c) body ]⟩ ⇝
⟨[ if (c) { { body } while (c) body } ]⟩`, the loop left annotated `a'`. -/
def loopAnnUnwindStep (a' : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    Premise C Γ Γ :=
  .unfold (.cons (loopTurns a' c body 1) .nil) .refl

end Solidity
