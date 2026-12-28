import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Tools.Run

/-!
# `try` hunt: a failure that no clause matches loses its data

**Solidity's rule.** A `try` without a matching clause re-raises the callee's failure with its
data, and so does an external call outside a `try`.

**Claim.** `Solidity/Examples/Tactics/TryCatch.lean`: with no catch-all, "the call's failure passes
on to the caller"; `docs/semantic-gaps.md`, "Dispatch": a self-call that reverts goes to
`catch Error` when its data decodes as `Error(string)`.

**Culprit.** `expandTry` (`Solidity/Syntax/Grammar.lean`) puts `revert();` in the place of the
missing clauses, and `extCallStmt` (`Solidity/Syntax/Elab/Lower.lean`) in the place of every
clause of a call outside a `try`. `revert();` has no data. An enclosing self-call `try` then picks
its clause, and binds its `bytes`, from that empty data.

The solc importer (`Solidity/Frontend/SolcJson/Body.lean`) writes a data-keeping rethrow for a
missing catch-all under `retainUncaughtTryData`, and says "Ordinary source obligations are
unchanged"; for a call statement outside a `try` it writes `catch { revert(); }`. That is read, not
checked, here; this file uses the `sol{ … }` notation. The docs named above do not list the loss as
a deviation.

**Outside source.** The same contract compiled by solc 0.8.38 (legacy and via-IR, optimizer off),
each case an external function, run on `@ethereumjs/evm` (Osaka): `r` is 2 for `outerPanic`,
`outerError`, `outerPlain`, `outerRethrows` and `direct`, and the lengths are 100, 36 and 100.

**Witness.** `outerPanic_run`, `outerError_run` and `outerPlain_run` are the model's answer, 3.
`lengthPanic` and `lengthPlain` are derived in the calculus and say 0, and so do the runs
`lengthPanic_run`, which shows that the first is not vacuous, and `lengthError_run`. The last
calls `onlyError`; `lengthPlain` calls `plain` and has no run here. The controls
`outerRethrows_run` and `direct_run` give 2, as solc does: the data is lost only
where the front end writes `revert();`.
`Stmt.sound` is not refuted: the rule and the run agree on the program they are given, which is not
the source's.

**Limits.** The loss is seen through a `try` of the contract itself; the failure of another
contract's callee is the transaction's entry, chosen freely. `sol_prove` does not derive `r == 3`
for the clause programs: it leaves goals of the other clauses open.

**Suggested fix.** Write the missing clause as the whole-buffer rethrow of `rethrows` below.
-/

namespace Solidity.HuntTryCatch

/-- Callees that fail, and callers in which no clause matches the failure. -/
def Nest : Contract := contract!{
  uint r;
  function boom() { require(false, "boom"); }
  function fail() { assert(false); }
  function onlyPanic() { try this.boom() { } catch Panic(uint c) { } }
  function onlyError() { try this.fail() { } catch Error(string memory) { } }
  function plain() { this.boom(); }
  function rethrows() { try this.boom() { } catch Panic(uint c) { }
    catch (bytes memory d) { assembly { revert(add(d, 32), mload(d)) } } }
}

local instance : InContract := ⟨Nest⟩

/-- The contract deployed at `7`. -/
def at7 : State Nest [] := { State.init Nest with tx := { selfAddress := ⟨7, rfl⟩ } }

/-- What a run from `at7` that returns leaves in `r`. -/
def left {Γ : Ctx} (P : Prog Nest [] Γ) : Option (Option String) :=
  (Prog.run at7 P).toOption.map fun o => Tools.fmtRoot o.st.storage "r"

/-! ## The clause that runs -/

def outerPanic : Prog Nest [] [] := sol{
  try this.onlyPanic() { r = 1; } catch Error(string memory) { r = 2; } catch { r = 3; } }

def outerError : Prog Nest [] [] := sol{
  try this.onlyError() { r = 1; } catch Panic(uint c) { r = 2; } catch { r = 3; } }

def outerPlain : Prog Nest [] [] := sol{
  try this.plain() { r = 1; } catch Error(string memory) { r = 2; } catch { r = 3; } }

/-- Actual: the catch-all runs. Expected: `Error("boom")` reaches `catch Error`, `r == 2`. -/
theorem outerPanic_run : left outerPanic = some (some "3") := by decide +kernel

/-- Actual: the catch-all runs. Expected: `Panic(1)` reaches `catch Panic`, `r == 2`. -/
theorem outerError_run : left outerError = some (some "3") := by decide +kernel

/-- Actual: the catch-all runs. Expected: the failure of `this.boom();`, a call outside a `try`,
reaches `catch Error`, `r == 2`. -/
theorem outerPlain_run : left outerPlain = some (some "3") := by decide +kernel

/-! ## Controls: the data is kept where the source names it -/

def outerRethrows : Prog Nest [] [] := sol{
  try this.rethrows() { r = 1; } catch Error(string memory) { r = 2; } catch { r = 3; } }

def direct : Prog Nest [] [] := sol{
  try this.boom() { r = 1; } catch Error(string memory) { r = 2; } catch { r = 3; } }

/-- `onlyPanic` with its re-raise written out gives solc's answer. -/
theorem outerRethrows_run : left outerRethrows = some (some "2") := by decide +kernel

/-- Without the inner `try`, `catch Error` runs. -/
theorem direct_run : left direct = some (some "2") := by decide +kernel

/-! ## The calculus derives the wrong data -/

def lengthPanicP : Prog Nest [] [] := sol{
  r = 7; try this.onlyPanic() { } catch (bytes memory d) { r = d.length; } }

/-- The run ends normally, so `lengthPanic` is not vacuous. `r` starts at 7, so 0 comes from the
`catch`, here and below. -/
theorem lengthPanic_run : left lengthPanicP = some (some "0") := by decide +kernel

def lengthErrorP : Prog Nest [] [] := sol{
  r = 7; try this.onlyError() { } catch (bytes memory d) { r = d.length; } }

/-- Actual: 0. Expected: 36, the length of `Panic(1)`'s data. This is a run only: `sol_prove` does not
derive `r == 0`, it leaves open the case where the `catch` does not run. -/
theorem lengthError_run : left lengthErrorP = some (some "0") := by decide +kernel

open scoped Scoped

/-- Actual: derived. Expected: `r == 100`, the length of `Error("boom")`'s data. -/
theorem lengthPanic : ⊢ dl!{ [ r = 7;
    try this.onlyPanic() { } catch (bytes memory d) { r = d.length; }; ] r == 0 } := by sol_prove

/-- Actual: derived. Expected: `r == 100`. -/
theorem lengthPlain : ⊢ dl!{ [ r = 7;
    try this.plain() { } catch (bytes memory d) { r = d.length; }; ] r == 0 } := by sol_prove

open Lean Elab Command in
run_elab do
  for target in [``outerPanic_run, ``outerError_run, ``outerPlain_run, ``outerRethrows_run,
      ``direct_run, ``lengthPanic_run, ``lengthPanic, ``lengthError_run,
      ``lengthPlain] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntTryCatch
