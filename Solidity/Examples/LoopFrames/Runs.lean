import Solidity.Calculus.LoopFrames.Run
import Solidity.Calculus.LoopFrames.Programs

/-!
# A turn stays in its footprint

`Prog.run_foot` for the loop bodies of `Calculus/LoopFrames/Programs.lean`.
-/

namespace Solidity.Examples.LoopFrames.Runs

open Solidity Solidity.LoopFrames

/-- `bank.balances[i] = 0; i = i + 1;` changes one entry, that of the first `i`. -/
example {σ : State Ledgers ClearΓ} {o : Out Ledgers σ.H ClearΓ} (h : Prog.run σ clearBody = .ok o) :
    Keeps σ { store := [⟨_, .index .map (.field (.root "bank" rfl) "balances" rfl)
      (.at (.local (.there .here)))⟩] } σ o.st :=
  (Prog.run_foot clearBody rfl (Rep.start σ) (.refl σ) h).1

/-- `a.balance = 0; go = false;` changes `a.balance`, wherever `a` points. -/
example {σ : State Ledgers AliasΓ} {o : Out Ledgers σ.H AliasΓ} (h : Prog.run σ aliasBody = .ok o) :
    Keeps σ aliasF σ o.st := (Prog.run_foot aliasBody rfl (Rep.start σ) (.refl σ) h).1

end Solidity.Examples.LoopFrames.Runs
