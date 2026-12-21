import Solidity.Yul.World.Observations
import Solidity.Source.World

/-!
# Raw source-frame completion over the existing typed journal

Operation lists are explicit outcome assumptions, not an environment semantics
or a G42 adequacy theorem. Interaction events are distinct from committed logs:
callee revert removes its logs but retains the caller's prefix. Returndata is
caller-local and is overwritten even on failure; a fresh child starts empty.
-/
namespace Solidity.Yul.World
open Solidity.Roadmap (Address Word Bytes Outcome)
open Solidity.Source
variable {D : Layout} {L T : Address → SPath → STy}

/-- Only the effects owned by this preparation layer. No physical state copy. -/
structure Effects (D : Layout) (L T : Address → SPath → STy) where
  execution : ExecState D L T
  logs : List Log
  returndata : Bytes

/-- A fresh child has no previous call's returndata. The journal and log
prefix are shared until completion/rollback; physical memory is VY2's input. -/
def freshChild (entry : Effects D L T) : Effects D L T :=
  { entry with returndata := [] }

inductive CallKind where
  | call | staticcall | delegatecall
  deriving DecidableEq, Repr

/-- No CALLCODE constructor, and no gas/MSIZE/PC/own-code observations. -/
def childContext (s : ExecState D L T) (parent : CallFrame) (kind : CallKind)
    (callee : Address) (value : Word) (input : Bytes) : CallFrame :=
  match kind with
  | .call => s.enter callee parent.this value input parent.static
  | .staticcall => s.enter callee parent.this ⟨0, by decide⟩ input true
  | .delegatecall => s.enter parent.this parent.caller parent.value input parent.static

def complete (entry : Effects D L T) (this caller : Address) (value : Word) (input : Bytes)
    (static : Bool) (ops : List (Op D L T)) (logs : List Log) (outcome : Outcome) : Effects D L T :=
  let after := entry.execution.run ops
  match outcome with
  | .success data => ⟨after, entry.logs ++ logs, data⟩
  | .revert data => ⟨(entry.execution.enter this caller value input static).rollback after,
      entry.logs, data⟩

/-- Actual journal rollback restores the entry, while exposing failure data. -/
theorem complete_revert (entry : Effects D L T) (a c : Address) (v : Word) (i : Bytes)
    (st : Bool) (ops : List (Op D L T)) (logs : List Log) (data : Bytes) :
    complete entry a c v i st ops logs (.revert data) =
      ⟨entry.execution, entry.logs, data⟩ := by
  simp only [complete, rollback_run]

theorem complete_data (entry : Effects D L T) (a c : Address) (v : Word) (i : Bytes)
    (st : Bool) (ops : List (Op D L T)) (logs : List Log) (outcome : Outcome) :
    (complete entry a c v i st ops logs outcome).returndata = returnData outcome := by
  cases outcome <;> rfl

end Solidity.Yul.World
