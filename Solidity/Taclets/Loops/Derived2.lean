import Solidity.Solkey.Taclets.Loops
import Solidity.Calculus.Closers

/-! `taclets/Loops.sol` derived by `sol_auto_theorem`, each leaf closed with heartbeats of
its own: the proofs of the `TestSuite.sol` functions of the same name
(`Solidity/TestSuite/Derived20.lean`; `returnLeavesNestedLoops`, replayed there in
`Derived17MemoryLoop.lean`, closes here by the walk alone). -/

open Solidity
open scoped Scoped

sol_auto_theorem Solkey.Taclets.Loops.invariantForBreakSkipsUpdate.proved : ⊢ Solkey.Taclets.Loops.invariantForBreakSkipsUpdate.problem

sol_auto_theorem Solkey.Taclets.Loops.invariantQuantifiedOverPrefix.proved : ⊢ Solkey.Taclets.Loops.invariantQuantifiedOverPrefix.problem

sol_auto_theorem Solkey.Taclets.Loops.returnLeavesNestedLoops.proved : ⊢ Solkey.Taclets.Loops.returnLeavesNestedLoops.problem

