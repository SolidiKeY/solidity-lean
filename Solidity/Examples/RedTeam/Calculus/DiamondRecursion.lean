import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-! # The diamond proves `false` after a function that never returns

**Claim.** `⟨ P ⟩ φ` is the total-correctness modality: `P` ends, in a state where `φ` holds
(`Solidity/Update.lean:36`, "every box formula holds of [a halt], no diamond formula does";
SolKey's diamond, which models neither gas nor a stack bound).

**Culprit.** `Solidity/Semantics/RunFrame.lean:34` (`Modality.onTHalt .diamond e := e = .exhausted`)
together with `Solidity/Syntax/Scoped.lean:525` (`Prog.recBase`, the `assume(false);` every
recursive call is unrolled onto, `recDepth = 1024` frames) and `Solidity/Calculus/Recursion.lean:22`
("No `decreases` is needed, under either modality").

**Witness.** For `function spin() { spin(); }`, written in plain Solidity with the source contract
`ensures false`, `rec_auto` proves `⟨ spin(); ⟩ false`: the diamond with an unsatisfiable
postcondition, valid in every state, though no run of `spin();` returns (`spin_never_returns`, from `diamond_false_never_returns`).
SolKey models no stack bound for the call to halt at; under solc it reverts (stack overflow), which
a diamond rejects for every other revert.  `docs/solc-alignment.md` ("Exhaustion") records that
both modalities accept model exhaustion; this is its consequence for plain source recursion: a
proof of termination, with any postcondition, for a function that never returns.

**Suggested fix** (it revisits decision 15). Keep the recursion bound out of the diamond (a halt of its own
for `Prog.recBase`, accepted by the box only), and ask the diamond's recursive contract for a
`decreases` measure, as the loop rule asks for a variant (`Calculus/LexVariant.lean`). -/

namespace Solidity.Examples.RedTeam.Calculus.DiamondRecursion

/-- `spin` calls itself forever; its source contract promises `false`. -/
def Spin : Contract := contract!{
  ensures false;
  function spin() { spin(); }
}

local instance : InContract := ⟨Spin⟩

open scoped Scoped

/-- `⟨ spin(); ⟩ false` is valid: "the call ends, and `false` holds after it". -/
theorem spinEnds : ⊨ᶠ dl!{ ⟨ spin(); ⟩ false } := by rec_auto

/-- A diamond with the postcondition `false` holds of halts only: its program never returns. -/
theorem diamond_false_never_returns {Γ Γ₁ Γ₀ : Ctx} {σ : State Spin Γ} {P : Prog Spin Γ Γ₁}
    {κ : Frames Spin Γ₁ Γ₀} (h : holds σ (.modal .diamond P κ .ff)) (o : State Spin Γ₀) :
    Prog.runFrames σ P κ ≠ .ok o := by
  intro hr
  have hv := h.1
  rw [hr] at hv
  exact hv trivial

/-- No run of `spin();` returns, from any state. -/
theorem spin_never_returns (σ o : State Spin []) :
    Prog.runFrames σ (sol{ spin(); }) .nil ≠ .ok o :=
  diamond_false_never_returns (spinEnds σ) o

end Solidity.Examples.RedTeam.Calculus.DiamondRecursion
