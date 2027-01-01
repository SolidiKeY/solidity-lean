import Solidity.Calculus.LoopFrames.Rule
import Solidity.Calculus.LoopFrames.Programs

/-!
# The loop rules over the frames of the ledgers

What a premise that holds gives for the loops of
`Calculus/LoopFrames/Programs.lean`, and how the premise compares with the one
of `whileInvariantBox` and `whileInvariantDiamond`.
-/

namespace Solidity.Examples.LoopFrames.Rules

open Solidity Solidity.LoopFrames

/-- `while (c) { bank.balances[i] = 0; i = i + 1; }` with invariant `J`, any
entry of the mapping and the written local `i` anonymised. -/
example {a : LoopAnn Ledgers ClearΓ} {J φ : Fml Ledgers ClearΓ} {c : Val Ledgers ClearΓ .bool}
    {σ : State Ledgers ClearΓ}
    (h : (boxPremise balancesF 1 J (loopBreak false c) c clearBody .nil .nil φ).holds σ) :
    holds σ (.modal .box (.cons (.loop a c clearBody) .nil) .nil φ) :=
  loopFrameBox 1 a J c (breakTest_loopBreak false c) clearBody (by decide) .nil .nil φ σ h

/-- The same loop with the variant `d` under the ordinary diamond modality,
which accepts exhaustion. -/
example {a : LoopAnn Ledgers ClearΓ} {I c : Val Ledgers ClearΓ .bool} {d : Val Ledgers ClearΓ .uint}
    {φ : Fml Ledgers ClearΓ} {σ : State Ledgers ClearΓ}
    (h : (diamondPremise balancesF 1 I c d [] clearBody .nil .nil φ).holds σ) :
    holds σ (.modal .diamond (.cons (.loop a c clearBody) .nil) .nil φ) :=
  loopFrameDiamond 1 a I c d [] clearBody (by decide) .nil .nil φ σ h

/-- **`whileInvariantBox` forgets `bank` whole** for the same loop, and then
asks for the same turn. -/
example (I c : Val Ledgers ClearΓ .bool) (φ : Fml Ledgers ClearΓ) :
    (loopStep 1 .box (.inv I none false []) c clearBody).fml .box .nil .nil φ =
      .and ((invFml I []).invHyp (loopBreak false c))
        (Fml.anonHavoc clearBody.locals (some ["bank"])
          (boxTurn 1 (invFml I []) (loopBreak false c) c clearBody .nil .nil φ)) :=
  loopStep_box 1 I c none false [] clearBody rfl .nil .nil φ

/-- So does `whileInvariantDiamond`. -/
example (I c : Val Ledgers ClearΓ .bool) (d : Val Ledgers ClearΓ .uint) (φ : Fml Ledgers ClearΓ) :
    (loopStep 1 .diamond (.inv I (some d) false []) c clearBody).fml .diamond .nil .nil φ =
      .and (invFml I []) (Fml.anonHavoc clearBody.locals (some ["bank"])
        (diamondTurn 1 I c d [] clearBody .nil .nil φ)) :=
  loopStep_diamond 1 I c d false [] clearBody rfl .nil .nil φ

end Solidity.Examples.LoopFrames.Rules
