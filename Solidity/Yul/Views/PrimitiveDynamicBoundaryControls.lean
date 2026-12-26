import Solidity.Yul.Views.PrimitiveDynamicFinalControls

namespace Solidity.Yul.Views.Controls

theorem pc_signed_residual_byte : lowByte (pcSignedWrite.step.2.cells (complementKey false account 1001)) ⟨4,by decide⟩ = 204 :=
  (pcSignedWrite.residual_at rfl pcsignedwrite_next 1001 ⟨4,by decide⟩ (by decide +kernel)).trans (by decide +kernel)

theorem pc_unsigned_residual_byte : lowByte (pcSignedWrite.step.2.cells (complementKey false account 2000)) ⟨30,by decide⟩ = 205 :=
  (pcSignedWrite.residual_at rfl pcsignedwrite_next 2000 ⟨30,by decide⟩ (by decide +kernel)).trans (by decide +kernel)

theorem pc_bool_dirty_residual_byte : lowByte (pcSignedWrite.step.2.cells (complementKey false account 4000)) ⟨3,by decide⟩ = 2 :=
  (pcSignedWrite.residual_at rfl pcsignedwrite_next 4000 ⟨3,by decide⟩ (by decide +kernel)).trans (by decide +kernel)

theorem pc_bytes_residual_byte : lowByte (pcSignedWrite.step.2.cells (complementKey false account 5000)) ⟨9,by decide⟩ = 244 :=
  (pcSignedWrite.residual_at rfl pcsignedwrite_next 5000 ⟨9,by decide⟩ (by decide +kernel)).trans (by decide +kernel)

theorem pc_address_residual_byte : lowByte (pcSignedWrite.step.2.cells (complementKey false account 6000)) ⟨20,by decide⟩ = 170 :=
  (pcSignedWrite.residual_at rfl pcsignedwrite_next 6000 ⟨20,by decide⟩ (by decide +kernel)).trans (by decide +kernel)

theorem pc_other_account_whole : pcSignedWrite.after.source.world.accounts (⟨2,by decide⟩) = pcState.2.ex.world.accounts (⟨2,by decide⟩) :=
  (pcSignedWrite.account_other (⟨2,by decide⟩) (by decide)).trans ((pcBoolWrite.account_other (⟨2,by decide⟩) (by decide)).trans ((pcBoolRegrow.account_other (⟨2,by decide⟩) (by decide)).trans ((pcBoolZero.account_other (⟨2,by decide⟩) (by decide)).trans ((pcRegrow.account_other (⟨2,by decide⟩) (by decide)).trans ((pcZero.account_other (⟨2,by decide⟩) (by decide)).trans ((pcShrink.account_other (⟨2,by decide⟩) (by decide)).trans ((pcAddressPlan.account_other (⟨2,by decide⟩) (by decide)).trans ((pcBytesPlan.account_other (⟨2,by decide⟩) (by decide)).trans ((pcBool.account_other (⟨2,by decide⟩) (by decide)).trans ((pcWord.account_other (⟨2,by decide⟩) (by decide)).trans ((pcUnsigned.account_other (⟨2,by decide⟩) (by decide)).trans ((pcSigned.account_other (⟨2,by decide⟩) (by decide))))))))))))))

theorem pc_other_bank (q : Roadmap.Word) : pcSignedWrite.step.2.cells (complementKey true account q) = pcResidual.cells (complementKey true account q) :=
  (pcSignedWrite.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcBoolWrite.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcBoolRegrow.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcBoolZero.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcRegrow.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcZero.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcShrink.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcAddressPlan.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcBytesPlan.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcBool.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcWord.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcUnsigned.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide))).trans ((pcSigned.other_key (complementKey true account q) (Or.inl (by change true ≠ false; decide)))))))))))))))

theorem pc_endTx_residual_transient (a : Roadmap.Address) (q : Roadmap.Word) :
    (companionEndTx pcSignedWrite.after).residual.cells (complementKey true a q) = 0 := rfl

theorem pc_noop_original_none : (pcNoop.after.source.world.accounts account).storage.cell (pcPath "marker") = none := by
  rw [pc_noop_whole_store]
  rfl

/-- Separate component checks can BOTH pass while the actual union overlaps.
This synthetic Fixed is deliberately NOT the real Keccak fixture. -/
def pcCollisionFixed : Roadmap.Evm.Fixed where
  keccak _ := 1000
  keccak_lt _ := by decide
  precompile _ _ := none
  precompileGas _ _ := 0

def pcCollisionRaw := saveSlot (saveSlot pcRaw 0 1) 3 1

theorem pc_collision_integer_component_passes : packedSeparationCheck (pcLayout.registrations ++ pcS.elements pcCollisionFixed account (pcCollisionRaw 0)) = true := by decide +kernel

theorem pc_collision_scalar_component_passes : packedSeparationCheck (pcLayout.registrations ++ pcB.elements pcCollisionFixed account (pcCollisionRaw 3)) = true := by decide +kernel

theorem pc_collision_union_rejects : packedSeparationCheck (pcLayout.inventory.snapshot pcCollisionFixed pcCollisionRaw) = false := by decide +kernel

end Solidity.Yul.Views.Controls
