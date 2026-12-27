import Solidity.Calculus.LoopFrames.Kept
import Solidity.Calculus.LoopFrames.Programs

/-!
# Which facts a frame keeps, on the ledgers

`Val.kept` (`Calculus/LoopFrames/Kept.lean`) on the facts and frames of
`Calculus/LoopFrames/Programs.lean`: what it takes, what it refuses, and what
that says of a turn of a loop.
-/

namespace Solidity.Examples.LoopFrames.Kept

open Solidity Solidity.LoopFrames

/-- `bank.balances[*]` keeps `bank.total == t`. -/
example : totalFact.kept balancesF clearBody.locals = true := by decide

/-- It does not keep `i < n`, as the body writes `i`. -/
example : clearCond.kept balancesF clearBody.locals = false := by decide

/-- Nor `bank.balances[0] == 0`, an entry the frame has. -/
example : (eqU (.read (.index .map (.loc (.field bankP "balances" rfl)) (num 0))) (num 0) :
    Val Ledgers ClearΓ .bool).kept balancesF clearBody.locals = false := by decide

/-- `a.balance`, `a` an alias, keeps `a.nonce` but not `accounts[1].balance`,
which `a` may be. -/
example : nonceFact.kept aliasF aliasBody.locals = true ∧
    entryFact.kept aliasF aliasBody.locals = false := by decide

/-- `xs[*]` keeps `p.balance` but not `ys[0]`, as `ys` may be `xs`. -/
example : memberFact.kept xsF memBody.locals = true ∧
    elementFact.kept xsF memBody.locals = false ∧
    memCond.kept xsF memBody.locals = false := by decide

/-- **A turn of `while (i < n) { bank.balances[i] = 0; i = i + 1; }` keeps
`bank.total == t`.** -/
example {σ : State Ledgers ClearΓ} {o : Out Ledgers σ.H ClearΓ}
    (hr : Prog.run σ clearBody = .ok o) (h : totalFact.evalT σ = .ok true) :
    holds (o.st.drop clearBody.ext) (fact totalFact) :=
  have hs := head_step (F := balancesF) (by decide) (Keeps.refl σ) (TLocAgree.refl _) hr
  keptFact (by decide) hs.1 (.of_agree hs.2) h

/-- **A turn of `while (i < n) { xs[i] = 0; i = i + 1; }` keeps
`p.balance == 1`.** -/
example {σ : State Ledgers MemΓ} {o : Out Ledgers σ.H MemΓ}
    (hr : Prog.run σ memBody = .ok o) (h : memberFact.evalT σ = .ok true) :
    holds (o.st.drop memBody.ext) (fact memberFact) :=
  have hs := head_step (F := xsF) (by decide) (Keeps.refl σ) (TLocAgree.refl _) hr
  keptFact (by decide) hs.1 (.of_agree hs.2) h

end Solidity.Examples.LoopFrames.Kept
