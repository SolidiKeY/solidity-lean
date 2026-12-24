import Solidity.Calculus.LoopFrames.Kept
import Solidity.Calculus.LoopFrames.Programs

/-!
# Which facts a frame keeps, on the ledgers

`Val.kept` (`Calculus/LoopFrames/Kept.lean`) on the facts and frames of
`Calculus/LoopFrames/Programs.lean`: what it takes, what it refuses, and what
that says of any state the frame allows.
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

/-- **A fact of `bank.total` holds past any change of `bank.balances`' entries
and of `i`.** -/
example {σ τ : State Ledgers ClearΓ} (hk : Keeps σ balancesF σ τ)
    (ho : Outside clearBody.locals σ.env τ.env) (h : totalFact.evalT σ = .ok true) :
    holds τ (fact totalFact) := keptFact (by decide) hk ho h

/-- **`p.balance == 1` holds past any change of `xs`' elements and of `i`.** -/
example {σ τ : State Ledgers MemΓ} (hk : Keeps σ xsF σ τ)
    (ho : Outside memBody.locals σ.env τ.env) (h : memberFact.evalT σ = .ok true) :
    holds τ (fact memberFact) := keptFact (by decide) hk ho h

end Solidity.Examples.LoopFrames.Kept
