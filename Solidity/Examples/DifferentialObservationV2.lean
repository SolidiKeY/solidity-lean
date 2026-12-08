import Solidity.Tools.DifferentialObservationV2

/-! Kernel controls over actual fuelled execution. These are intrinsic controls,
not bilateral compiler agreement or JSON codec roundtrip theorems. -/
namespace Solidity.Examples.DifferentialObservationV2
open Solidity.Tools.DifferentialObservationV2

private def C : Contract :=
  { vars := [("ticks", .prim .uint), ("scratch", .prim .uint)],
    transientRoots := ["scratch"] }

private def ticks : Loc C [] (.prim .uint) := .root "ticks" (by rfl)
private def scratch : Loc C [] (.prim .uint) := .root "scratch" (by rfl)
private def one : Val C [] .uint := .simple (.lit 1 (by decide))
private def bump : Prog C [] [] :=
  .cons (.assign ticks (.val (.binop .add (by rfl) (by rfl) (.read ticks) one))) .nil

private def initial : State C [] :=
  { storage := .cons (.prim ⟨0, by decide⟩) (.cons (.prim ⟨9, by decide⟩) .nil),
    H := [], heap := Heap.empty, env := (),
    net := [(⟨7, by decide⟩, 11)], selfBalance := ⟨13, by decide⟩,
    tx := { msgSender := ⟨7, by decide⟩, selfAddress := ⟨19, by decide⟩, msgValue := ⟨3, by decide⟩, timestamp := ⟨23, by decide⟩ } }

private def readWord (s : State C []) (l : Loc C [] (.prim .uint)) : TRes Int :=
  (Val.evalT s (.read l)).map (fun n => n.1)

private def first := captureRun initial "bump" bump
private def second : Option (StepCapture C) :=
  first.committed.map (fun s => captureRun s "bump" bump)

example : first.committed.map (fun s => readWord s ticks) = some (.ok 1) := rfl
example : (second.bind (·.committed)).map (fun s => readWord s ticks) = some (.ok 2) := rfl

-- The stored raw success is an actual Out, not an expected return-byte row.
example : first.actual.isOk = true := by decide
example : first.actual = Prog.runF 1000 bump initial.transactionEntry :=
  captureRun_actual _ _ _
private def expectedSuccess : State C [] :=
  { initial.transactionEntry with
    storage := .cons (.prim ⟨1, by decide⟩) (.cons (.prim ⟨0, by decide⟩) .nil) }
example : first.committed = some expectedSuccess.glob :=
  nextState_ok initial.transactionEntry (⟨expectedSuccess, List.prefix_refl _⟩ : Out C [] [])
example : first.RegularCallCoherent := captureRun_coherent _ _ _

-- Transaction entry clears a genuine nonzero transient cell; rollback is to
-- this entered state, never a fabricated failed intermediate state or before.
example : readWord initial scratch = .ok 9 := rfl
example : readWord first.entered scratch = .ok 0 := rfl

private def writeRevert : Prog C [] [] :=
  .cons (.assign ticks (.val (.simple (.lit 99 (by decide))))) (.cons .revert .nil)
private def reverted := captureRun initial "write-revert" writeRevert

example : reverted.actual = .error .revert := rfl
example : reverted.committed = some initial.transactionEntry :=
  StepCapture.rollback reverted (captureRun_coherent _ _ _) (.inl rfl)
example : reverted.committed.map (fun s => readWord s ticks) = some (.ok 0) := rfl
example : reverted.committed.map (·.net) = some initial.net := rfl
example : reverted.committed.map (·.tx) = some initial.tx := rfl
example : reverted.committed.map (·.selfBalance) = some initial.selfBalance := rfl

-- A later failure cannot erase an earlier transaction's successful update.
private def afterFailure : Option (State C []) :=
  first.committed.bind (fun s => (captureRun s "write-revert" writeRevert).committed)
example : afterFailure = first.committed :=
  nextState_revert (H := []) (Γ := []) (first.committed.getD initial)
example : afterFailure.map (fun s => readWord s ticks) = some (.ok 1) := rfl
example : first.committed.map (·.net) = some initial.net := rfl
example : first.committed.map (·.tx) = some initial.tx := rfl

private def payload : Prog C [] [] :=
  .cons (.revertData [.bytes [0, 1, 255, 0]]) .nil
example : (captureRun initial "payload" payload).actual =
    .error (.revertWith [0, 1, 255, 0]) := rfl
example : (captureRun initial "payload" payload).committed =
    some initial.transactionEntry :=
  nextState_revertWith (H := []) (Γ := []) initial.transactionEntry [0, 1, 255, 0]

private def exhausted : Prog C [] [] := .cons .assumeFalse .nil
example : (captureRun initial "exhausted" exhausted).actual = .error .exhausted := rfl
example : (captureRun initial "exhausted" exhausted).committed = none :=
  (nextState_incomplete (H := []) (Γ := []) initial.transactionEntry).2.2

-- This fuelled loop's raw divergence tag is not an exhaustion tag. A zero-fuel
-- control avoids changing the producer's fixed 1000 fuel or any proof budget.
private def loopForever : Prog C [] [] :=
  .cons (.loop .auto (.simple (.bool true)) .nil) .nil
example : Prog.runF 0 loopForever initial.transactionEntry = .error .diverge := rfl
example : nextState initial.transactionEntry
    (Prog.runF 0 loopForever initial.transactionEntry) = none := rfl

end Solidity.Examples.DifferentialObservationV2
