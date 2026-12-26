import Solidity.Yul.Views.RecursiveDynamicControls

namespace Solidity.Yul.Views.Controls

def rcSignedRaw := saveSlot rcGrowRaw 3 11
theorem rcSigned_ready : (rcGrow.following? rfl 3 11).isSome :=
  rcGrow.ready_at rfl rc_grow_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def rcSigned := (rcGrow.following? rfl 3 11).get rcSigned_ready
theorem rcSigned_next : rcSigned.nextRaw = rcSignedRaw := rcGrow.following_raw_at rfl rc_grow_next rcSigned
theorem rcSigned_map : finiteEncode rcSigned.next (rcSigned.step.1.2.2.ex.world.accounts account).storage
    (fun q => rcSigned.step.2.cells (complementKey false account q)) = some rcSignedRaw := rcSigned.reencode_at rfl rcSigned_next

def rcBoolRaw := saveSlot rcSignedRaw 5 3
theorem rcBoolStep_ready : (rcSigned.following? rfl 5 3).isSome :=
  rcSigned.ready_at rfl rcSigned_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def rcBool := (rcSigned.following? rfl 5 3).get rcBoolStep_ready
theorem rcBool_next : rcBool.nextRaw = rcBoolRaw := rcSigned.following_raw_at rfl rcSigned_next rcBool
theorem rcBool_map : finiteEncode rcBool.next (rcBool.step.1.2.2.ex.world.accounts account).storage
    (fun q => rcBool.step.2.cells (complementKey false account q)) = some rcBoolRaw := rcBool.reencode_at rfl rcBool_next

def rcZeroXRaw := saveSlot rcBoolRaw 2 0
theorem rcZeroX_ready : (rcBool.following? rfl 2 0).isSome :=
  rcBool.ready_at rfl rcBool_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def rcZeroX := (rcBool.following? rfl 2 0).get rcZeroX_ready
theorem rcZeroX_next : rcZeroX.nextRaw = rcZeroXRaw := rcBool.following_raw_at rfl rcBool_next rcZeroX
theorem rcZeroX_map : finiteEncode rcZeroX.next (rcZeroX.step.1.2.2.ex.world.accounts account).storage
    (fun q => rcZeroX.step.2.cells (complementKey false account q)) = some rcZeroXRaw := rcZeroX.reencode_at rfl rcZeroX_next

def rcZeroYRaw := saveSlot rcZeroXRaw 3 0
theorem rcZeroY_ready : (rcZeroX.following? rfl 3 0).isSome :=
  rcZeroX.ready_at rfl rcZeroX_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def rcZeroY := (rcZeroX.following? rfl 3 0).get rcZeroY_ready
theorem rcZeroY_next : rcZeroY.nextRaw = rcZeroYRaw := rcZeroX.following_raw_at rfl rcZeroX_next rcZeroY
theorem rcZeroY_map : finiteEncode rcZeroY.next (rcZeroY.step.1.2.2.ex.world.accounts account).storage
    (fun q => rcZeroY.step.2.cells (complementKey false account q)) = some rcZeroYRaw := rcZeroY.reencode_at rfl rcZeroY_next

def rcRegrowXRaw := saveSlot rcZeroYRaw 2 18
theorem rcRegrowX_ready : (rcZeroY.following? rfl 2 18).isSome :=
  rcZeroY.ready_at rfl rcZeroY_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def rcRegrowX := (rcZeroY.following? rfl 2 18).get rcRegrowX_ready
theorem rcRegrowX_next : rcRegrowX.nextRaw = rcRegrowXRaw := rcZeroY.following_raw_at rfl rcZeroY_next rcRegrowX
theorem rcRegrowX_map : finiteEncode rcRegrowX.next (rcRegrowX.step.1.2.2.ex.world.accounts account).storage
    (fun q => rcRegrowX.step.2.cells (complementKey false account q)) = some rcRegrowXRaw := rcRegrowX.reencode_at rfl rcRegrowX_next

def rcRegrowYRaw := saveSlot rcRegrowXRaw 3 12
theorem rcRegrowY_ready : (rcRegrowX.following? rfl 3 12).isSome :=
  rcRegrowX.ready_at rfl rcRegrowX_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def rcRegrowY := (rcRegrowX.following? rfl 3 12).get rcRegrowY_ready
theorem rcRegrowY_next : rcRegrowY.nextRaw = rcRegrowYRaw := rcRegrowX.following_raw_at rfl rcRegrowX_next rcRegrowY
theorem rcRegrowY_map : finiteEncode rcRegrowY.next (rcRegrowY.step.1.2.2.ex.world.accounts account).storage
    (fun q => rcRegrowY.step.2.cells (complementKey false account q)) = some rcRegrowYRaw := rcRegrowY.reencode_at rfl rcRegrowY_next

theorem rc_every_H (H : Source.HeapTy) (ok : Source.MemOK rcEnv H rcState) :
    Source.MemOK rcEnv H rcRegrowY.step.1.2 :=
  rcRegrowY.MemOK H (rcRegrowX.MemOK H (rcZeroY.MemOK H (rcZeroX.MemOK H (rcBool.MemOK H (rcSigned.MemOK H (rcGrow.MemOK H ok))))))
theorem rc_written_MemOK : Source.MemOK rcEnv rcState.2.heap.ty rcRegrowY.step.1.2 := rc_every_H _ rc_initial_MemOK

theorem rc_tail_recovered : (rcRegrowYRaw 1001).val % 65536 = 77 ∧
    (rcRegrowYRaw 1001).val / 65536 % 65536 = 32768 ∧
    (rcRegrowYRaw 2001).val % (2^24) = 77 := by decide

theorem rc_caller_prefix_child_rollback :
    companionRollback (companionEnter rcZeroX.after account account 0 [] false) rcZeroY.after = rcZeroX.after :=
  rcZeroY.rollback rfl account 0 []

theorem rc_child_success_outer_rollback :
    companionRollback (companionEnter rcZeroX.before account account 0 [] false)
      (companionCommit (companionEnter rcZeroX.after account account 0 [] false) rcZeroY.after) = rcZeroX.before :=
  rcZeroX.committed_child_outer_rollback rcZeroY.toCheckedWrite rfl

theorem rc_static_prefix : (rcRegrowY.withStatic true).step = ((.error (.revert []),rcRegrowX.step.1.2),rcRegrowX.step.2) :=
  rcRegrowY.static_preserves_both

theorem rc_persistent_endTx : finiteEncode rcRegrowY.next
    ((companionEndTx rcRegrowY.after).source.world.accounts account).storage
    (fun q => (companionEndTx rcRegrowY.after).residual.cells (complementKey false account q)) = some rcRegrowYRaw :=
  (rcRegrowY.endTx_reencode rfl).trans (congrArg some rcRegrowY_next)

end Solidity.Yul.Views.Controls
