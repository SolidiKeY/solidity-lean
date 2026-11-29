import Solidity.Frontend.Import
import Solidity.Calculus.Surface

/-!
# Legacy evaluates an attached call's arguments before its receiver

Claim: for `AttachedCallLegacy.sol`, with `using Pair for uint` and `t(v)`
appending the digit `v` to the state variable `s`, solc 0.8.34 without
`viaIR` runs `t(2)` before `t(1)` in `t(1).join(t(2))` and `f()` returns 21:
the legacy code generator evaluates the arguments of a library function
attached with `using … for`, then the receiver. (With `viaIR`: 12.) The import
of the legacy fixture returns 12, so the storage after `f()` differs from the
compiled contract's.

Culprit: `call`, the `functionCall` case
(Solidity/Frontend/SolcJson/Body.lean:2024): an attached call is printed as the
plain call `join(receiver, args…)`, whose operands the legacy schedule runs
first to last. Suggested fix: for a legacy fixture bind the arguments, then the
receiver, to fresh locals before the call, or refuse an attached call whose
receiver and arguments both have effects.

Executable runs of the imported model against stated solc results; no
headline or endpoint theorem is involved.
-/

solc_import "AttachedCallLegacy.ast.json" hash 0xabaaed232a38f407
  as Imported.AttachedCallLegacy

namespace Solidity.Examples.RedTeam.Frontend.AttachedCallLegacy

open Solidity.Frontend
open scoped Solidity.Scoped

#guard Imported.AttachedCallLegacy.report.all (·.status == .elaborated)

/-- The fixture is the legacy one, and the import reads it so. -/
example : Imported.AttachedCallLegacy.evalOrder.binaryLeftToRight = false := by decide

/-- The model's `f()` returns 12 (solc legacy: 21). -/
theorem model_returns_12 :
    (Prog.run (State.init Imported.AttachedCallLegacy) (sol[Imported.AttachedCallLegacy]{
      uint r = f(); assert(r == 12);
    })).isOk = true := by
  decide +kernel

/-- Control: the model does not return solc's 21. -/
theorem model_not_21 :
    (Prog.run (State.init Imported.AttachedCallLegacy) (sol[Imported.AttachedCallLegacy]{
      uint r = f(); assert(r == 21);
    })).halt? = some .panic := by
  decide +kernel

end Solidity.Examples.RedTeam.Frontend.AttachedCallLegacy
