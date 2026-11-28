import Solidity.Frontend.Import
import Solidity.Calculus.Surface

/-!
# Legacy evaluates an indexed event argument first; the import keeps source order

Claim: for `IndexedEmitLegacy.sol`, with `event E(uint a, uint indexed b)` and
`t(v)` appending the digit `v` to the state variable `s`, solc 0.8.34 without
`viaIR` runs `t(2)` before `t(1)` in `emit E(t(1), t(2))` and `f()` returns 21:
the legacy code generator evaluates the indexed arguments first (last to
first), then the others. (With `viaIR`: 12.) The import of the legacy fixture
returns 12, so the storage after `f()` differs from the compiled contract's.

Culprit: `stmt1`, the `EmitStatement` case
(Solidity/Frontend/SolcJson/Body.lean:2588): "positional operands still run in
source order in both supported pipelines" does not hold for legacy once a
parameter is indexed. `Examples/RedTeam/Source/IndexedEventOrder.lean` shows
the same order for the Source semantics; this is the import path. Suggested
fix: for a legacy fixture bind the indexed arguments (last to first) and then
the others to fresh locals before the `emit`, or refuse an `emit` of an event
with an indexed parameter whose arguments have effects.

Executable runs of the imported model against stated solc results; no
headline or endpoint theorem is involved.
-/

solc_import "IndexedEmitLegacy.ast.json" hash 0x9c3fa99d5a641c58
  as Imported.IndexedEmitLegacy

namespace Solidity.Examples.RedTeam.Frontend.IndexedEmitLegacy

open Solidity.Frontend
open scoped Solidity.Scoped

#guard Imported.IndexedEmitLegacy.report.all (·.status == .elaborated)

/-- The fixture is the legacy one, and the import reads it so. -/
example : Imported.IndexedEmitLegacy.evalOrder.binaryLeftToRight = false := by decide

/-- The model's `f()` returns 12 (solc legacy: 21). -/
theorem model_returns_12 :
    (Prog.run (State.init Imported.IndexedEmitLegacy) (sol[Imported.IndexedEmitLegacy]{
      uint r = f(); assert(r == 12);
    })).isOk = true := by
  decide +kernel

/-- Control: the model does not return solc's 21. -/
theorem model_not_21 :
    (Prog.run (State.init Imported.IndexedEmitLegacy) (sol[Imported.IndexedEmitLegacy]{
      uint r = f(); assert(r == 21);
    })).halt? = some .panic := by
  decide +kernel

end Solidity.Examples.RedTeam.Frontend.IndexedEmitLegacy
