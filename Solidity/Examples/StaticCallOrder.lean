import Solidity.Source.Progress.StaticDepthReachability

/-!
Regression for the static-value / call-depth guard order (H8154, audit SF1).
EVM `CALL` (cancun `vm/instructions/system.py`) raises `WriteInStaticContext` for a
nonzero value in a static context before `generic_call` checks the depth limit, so
a value call in a static frame at depth 1024 aborts that frame. Before the fix
`callAddr` tested depth first and the send returned `false`, so the frame went on.
The separating program is the reachability witness: contract `C`'s non-view
fallback `try I(address(this)).f() {} catch { payable(address(2)).send(1); }` with
`I.f` external view, which nests static self-calls down to depth 1024.
Unchanged Source evaluator; no EVM correspondence is claimed here.
-/
namespace Solidity.Examples.StaticCallOrder
open Solidity.Source Solidity.Source.EM
open Solidity.Roadmap (Pipeline)
open Solidity.Source.Progress.StaticDepthReachability

/-- `payable(address(2)).send(1)` in a static frame at depth 1024 halts the frame
(it used to return `false`); the depth-1024 fallback dispatch therefore reverts. -/
theorem separating (p : Pipeline) :
    (evalE (global probe p) (frame 1024 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.error (.revert []), (L0 environment, entry)) ∧
    (dispatch (global probe p) (frame 1024 true interfaceInput) 20 interfaceInput).run
      (L0 environment, entry) = (.error (.revert []), (L0 environment, entry)) :=
  ⟨rfl, (dispatch_descent probe p 0 1024 true interfaceInput rfl).trans
    (descent_static p 0 1024)⟩

/-- Valid controls at depth 1024: `send(1)` in a non-static frame and `send(0)` in a
static frame meet the ordinary depth failure and return `false`. -/
theorem controls (p : Pipeline) :
    (evalE (global probe p) (frame 1024 false interfaceInput) 14 probe).run (L0 environment, entry) =
      (.ok (.val (.bool false)), (L0 environment, entry)) ∧
    ((evalE (global probe p) (frame 1024 true interfaceInput) 14 freeProbe).run
      (L0 environment, entry)).1 = .ok (.val (.bool false)) := ⟨rfl, rfl⟩

/-- The whole transaction: every static level reverts, the root (non-static, depth
0) catches its child's revert, its own `send(1)` fails for want of balance, and the
transaction succeeds. -/
theorem transaction (p : Pipeline) :
    (runTx (global probe p) (6 * 1024 + 20) request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) :=
  transaction_execution p

end Solidity.Examples.StaticCallOrder
