import Solidity.Source.Progress.StaticDepthReachability

/-!
Uses of the static depth reachability theorems and the boundary control.
Model admission only: the witness is an intrinsically typed Source program;
nothing here claims a frontend, `elaborate` or EVM correspondence.
-/
namespace Solidity.Examples.Backend.StaticDepthReachability
open Solidity.Source Solidity.Source.EM
open Solidity.Roadmap (Pipeline)
open Solidity.Source.Progress.StaticDepthReachability

/-- The transaction's exact outcome and final state, for either pipeline. -/
theorem transaction_outcome (p : Pipeline) :
    (runTx (global probe p) (6 * 1024 + 20) request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) :=
  (root_to_boundary p).1

/-- The root dispatch of the send witness is its 1024-level descent. -/
theorem send_path (p : Pipeline) :
    (dispatch (global probe p) (frame 0 false) (6 * 1024 + 20) []).run (L0 environment, entry) =
      (descent probe p 1024 0 false []).run (L0 environment, entry) :=
  (root_to_boundary p).2.1 probe

/-- Level `0` of the descent is the catch expression in the given frame. -/
theorem descent_boundary (e : Probe) (p : Pipeline) :
    descent e p 0 1024 true interfaceInput = (do
      let _ ← evalE (global e p) (frame 1024 true interfaceInput) 14 e
      pure []) := rfl

/-- Control. At depth 1024 the value-1 send halts a static frame (the static-value
guard precedes the depth guard, as in EVM `CALL`) and returns `false` in a
non-static one (ordinary depth boundary). At depth 1023 the static frame halts on
it too, and does not halt on value 0. -/
theorem boundary_control (p : Pipeline) :
    (evalE (global probe p) (frame 1024 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.error (.revert []), (L0 environment, entry)) ∧
    (evalE (global probe p) (frame 1024 false interfaceInput) 14 probe).run (L0 environment, entry) =
      (.ok (.val (.bool false)), (L0 environment, entry)) ∧
    (evalE (global probe p) (frame 1023 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.error (.revert []), (L0 environment, entry)) ∧
    ((evalE (global probe p) (frame 1023 true interfaceInput) 14 freeProbe).run
      (L0 environment, entry)).1 = .ok (.val (.bool true)) :=
  ⟨(root_to_boundary p).2.2.1, rfl, (root_to_boundary p).2.2.2.1, (root_to_boundary p).2.2.2.2⟩

/-- The same control for any state, at the raw call and at the send expression. -/
theorem boundary_control_any_state (p : Pipeline) (s : St environment) :
    (callAddr (global probe p) (frame 1024 true) 1 address one [] false).run (L0 environment, s) =
      (.error (.revert []), (L0 environment, s)) ∧
    (callAddr (global probe p) (frame 1023 true) 1 address one [] false).run (L0 environment, s) =
      (.error (.revert []), (L0 environment, s)) ∧
    (evalE (global probe p) (frame 1024 true) 4 probe).run (L0 environment, s) =
      (.error (.revert []), (L0 environment, s)) ∧
    (evalE (global probe p) (frame 1023 true) 4 probe).run (L0 environment, s) =
      (.error (.revert []), (L0 environment, s)) :=
  ⟨boundary_call probe p 0 s, static_value_call probe p 0 s, boundary_send p 0 s,
    static_value_send p 0 s⟩

end Solidity.Examples.Backend.StaticDepthReachability
