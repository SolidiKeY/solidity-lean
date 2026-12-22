import Solidity.Tools.RefuteFirst.Elab
import Solidity.Tools.RefuteFirst.SelfTest

/-!
# Planted statements over drawn syntax
-/

namespace Solidity.Tools.RefuteFirst.SelfTest

open Solidity

/-- Contracts have up to two functions. -/
def contracts : Prop := ∀ C : Contract, C.funs.length ≤ 1
/-- A drawn statement need not be a block. -/
def blocks : Prop := ∀ s : RawStmt, s.mapBlocks (fun _ => []) = s
/-- True: `lowerReturns` leaves an empty body. -/
def empty : Prop := ∀ r : List String, (lowerReturns r []).toOption.map (·.length) = some 0

/--
info: statement-false contracts
statement-false blocks
no-counterexample empty
-/
#guard_msgs in
#refute_verdicts contracts blocks empty

end Solidity.Tools.RefuteFirst.SelfTest
