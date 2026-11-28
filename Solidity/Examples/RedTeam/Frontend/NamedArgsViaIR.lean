import Solidity.Frontend.Import
import Solidity.Calculus.Surface

/-!
# Via IR, named arguments are evaluated as written; the import reorders them

Claim: for `NamedArgsViaIR.sol`, where `f` runs `uint i = 1;` and returns
`three({c: i++, a: i++, b: i++})` with `three(a, b, c) = a * 100 + b * 10 + c`,
solc 0.8.34 with `viaIR` returns 231: the arguments are evaluated in the order
written (`c = 1`, `a = 2`, `b = 3`). Without `viaIR` it returns 123 (parameter
order). The import of the via-IR fixture returns 123.

Culprit: `call`, the `functionCall` case (Solidity/Frontend/SolcJson/Body.lean:2015):
named arguments are put in the callee's parameter order whatever the pipeline;
`SolcJson.lean` states that as "the order solc evaluates them in". The reader
already distinguishes the pipelines for named error operands
(`namedErrorSourceOrder`, Body.lean:2615) and refuses named event arguments
(Body.lean:2587). Suggested fix: under via IR bind the arguments to fresh
locals in source order before the call, or refuse named arguments with effects.

Executable runs of the imported model against stated solc results; no
headline or endpoint theorem is involved.
-/

solc_import "NamedArgsViaIR.ast.json" hash 0xd1abda211f33e63e
  as Imported.NamedArgsViaIR

namespace Solidity.Examples.RedTeam.Frontend.NamedArgsViaIR

open Solidity.Frontend
open scoped Solidity.Scoped

#guard Imported.NamedArgsViaIR.report.all (·.status == .elaborated)

/-- The fixture is the via-IR one, and the import reads it so. -/
example : Imported.NamedArgsViaIR.evalOrder.binaryLeftToRight = true := by decide

/-- The model's `f()` returns 123 (solc via IR: 231). -/
theorem model_returns_123 :
    (Prog.run (State.init Imported.NamedArgsViaIR) (sol[Imported.NamedArgsViaIR]{
      uint r = f(); assert(r == 123);
    })).isOk = true := by
  decide +kernel

/-- Control: the model does not return solc's 231. -/
theorem model_not_231 :
    (Prog.run (State.init Imported.NamedArgsViaIR) (sol[Imported.NamedArgsViaIR]{
      uint r = f(); assert(r == 231);
    })).halt? = some .panic := by
  decide +kernel

end Solidity.Examples.RedTeam.Frontend.NamedArgsViaIR
