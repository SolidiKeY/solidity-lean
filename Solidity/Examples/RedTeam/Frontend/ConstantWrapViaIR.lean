import Solidity.Frontend.Import
import Solidity.Tools.Run

/-!
# Via IR, a constant's overflow is decided once; the import decides per use

Claim: for `ConstantWrapViaIR.sol` (`uint8 constant Y = X + 100` with
`X = 200`; `a` returns `Y` inside `unchecked`, `f` outside), solc 0.8.34 with
`viaIR` answers both `a()` and `f()` with 44: the IR pipeline generates one
function per constant, in the arithmetic mode of the use it meets first, and
every use calls it. (Without `viaIR` `a()` is 44 and `f()` is `Panic(0x11)`;
with `a` removed, `f()` panics in both pipelines.) The import of the via-IR
fixture succeeds in `a` and reverts in `f`, run from the initial state: the
model's `f()` does not return where the compiled contract returns 44.

Culprit: `expr`, the `Identifier` case (Solidity/Frontend/SolcJson/Body.lean:1600,
the `return sourceCast t value` at 1610):
a constant is inlined at each use as `sourceCast t value`, so its arithmetic
runs in the mode of the use. Suggested fix: refuse a via-IR import whose
constant initializer has a checked operation that is not a literal expression
(a `Gap`), or print each such constant as one member evaluated in the mode solc
gives it.

Executable runs of the imported model against stated solc results; no
headline or endpoint theorem is involved.
-/

solc_import "ConstantWrapViaIR.ast.json" hash 0xcebc12e00b0c782e
  as Imported.ConstantWrapViaIR

namespace Solidity.Examples.RedTeam.Frontend.ConstantWrapViaIR

open Solidity.Frontend

#guard Imported.ConstantWrapViaIR.report.all (·.status == .elaborated)

/-- The model's `a()` succeeds (solc via IR: 44). -/
theorem model_a_returns :
    (Prog.run (State.init Imported.ConstantWrapViaIR) Imported.ConstantWrapViaIR.a).isOk = true := by
  decide +kernel

/-- The model's `f()` fails (solc via IR: returns 44). -/
theorem model_f_fails :
    (Prog.run (State.init Imported.ConstantWrapViaIR) Imported.ConstantWrapViaIR.f).halt? = some .revert := by
  decide +kernel

end Solidity.Examples.RedTeam.Frontend.ConstantWrapViaIR
