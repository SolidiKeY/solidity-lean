import Solidity.Yul.Views.PrimitiveDynamicWriteControls

namespace Solidity.Yul.Views.Controls

def pcBoolArray : Source.STy := .array .storage .bool none
def pcAliases : Source.EMState pcEnv [pcBoolArray,pcBoolArray] :=
  ⟨.cons pcB.reference (.cons pcB.reference .nil),pcSignedWrite.step.1.2.2⟩

theorem pc_alias_length : (Source.readLen (E := pcEnv) packedStepFrame (pcPath "bs")).run pcAliases = (.ok 3,pcAliases) := by
  have view := pcSignedWrite.view_at rfl pcsignedwrite_next (pcB.registration account)
    (pcLayout.inventory.root_member pcFixed _ _ (pcLayout.header_member pcBEntry))
  exact pcB.readLen packedStepFrame pcAliases (pcSignedWriteRaw 3) rfl (pcB.view_length_cell account _ pcSignedWriteRaw view)

theorem pc_alias_value :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .bool) ⟨pcName "bs",[.index 0]⟩)).run pcAliases = (.ok (.bool true),pcAliases) :=
  pcB.read_owned pcSignedWrite rfl pcsignedwrite_next pcAliases rfl 0 (pc_scalar_member pcBEntry pcB rfl _ 0 (by decide)) (.bool true) rfl

theorem pc_two_real_aliases :
    (do let loc ← Source.indexLoc (E := pcEnv) packedStepFrame (pcAliases.1.get .here) 0
        Source.readLoc packedStepFrame loc).run pcAliases = (.ok (.bool true),pcAliases) ∧
    (do let loc ← Source.indexLoc (E := pcEnv) packedStepFrame (pcAliases.1.get (.there .here)) 0
        Source.readLoc packedStepFrame loc).run pcAliases = (.ok (.bool true),pcAliases) := by
  have first : (Source.indexLoc (E := pcEnv) packedStepFrame (pcAliases.1.get .here) 0).run pcAliases =
      (.ok (.stor ⟨pcName "bs",[.index 0]⟩),pcAliases) := pcB.indexLoc packedStepFrame pcAliases 3 pc_alias_length 0
  have second : (Source.indexLoc (E := pcEnv) packedStepFrame (pcAliases.1.get (.there .here)) 0).run pcAliases =
      (.ok (.stor ⟨pcName "bs",[.index 0]⟩),pcAliases) := pcB.indexLoc packedStepFrame pcAliases 3 pc_alias_length 0
  constructor
  · rw [Source.Hoare.run_bind,first]; exact pc_alias_value
  · rw [Source.Hoare.run_bind,second]; exact pc_alias_value

theorem pc_alias_bounds_error : (Source.indexLoc (E := pcEnv) packedStepFrame (pcAliases.1.get .here) 3).run pcAliases =
    (.error (.revert (Source.panicData .index)),pcAliases) := pcB.indexLoc packedStepFrame pcAliases 3 pc_alias_length 3

theorem pc_alias_MemOK : Source.MemOK pcEnv pcState.2.heap.ty pcAliases := by
  have h := pc_written_MemOK
  exact ⟨⟨h.1.1,⟨rfl,rfl,trivial⟩⟩,h.2⟩

/-- Failed canonical preparation retains the successful combined prefix.
The external dirtyGrow succeeds; None is NOT execution/refusal/no-op. -/
theorem pc_dirty_decode_false : (finiteAccountWrite? (T := pcEnv.lay) account
    (pcLayout.inventory.snapshot pcFixed (saveSlot pcSignedWriteRaw 3 4)) (saveSlot pcSignedWriteRaw 3 4)).isSome = false := by decide

theorem pc_dirty_decode_none : finiteAccountWrite? (T := pcEnv.lay) account
    (pcLayout.inventory.snapshot pcFixed (saveSlot pcSignedWriteRaw 3 4)) (saveSlot pcSignedWriteRaw 3 4) = none := by
  cases found : finiteAccountWrite? (T := pcEnv.lay) account (pcLayout.inventory.snapshot pcFixed (saveSlot pcSignedWriteRaw 3 4)) (saveSlot pcSignedWriteRaw 3 4) with
  | none => rfl
  | some op => have bad := pc_dirty_decode_false; rw [found] at bad; cases bad

theorem pc_dirty_following_none : pcSignedWrite.following? rfl 3 4 = none :=
  pcSignedWrite.following_none_at rfl pcsignedwrite_next rfl pc_dirty_decode_none

theorem pc_dirty_fresh_none : Generic.prepareOwnership? packedStepFrame (pcLayout.inventory.traversal pcFixed) 3 4 pcSignedWrite.step.1.2 pcSignedWrite.step.2 = none :=
  (pcSignedWrite.following_fresh rfl 3 4).symm.trans pc_dirty_following_none

theorem pc_unsupported_exact_prefix : Generic.runOwnership? packedStepFrame (pcLayout.inventory.traversal pcFixed) [(3,4)] pcSignedWrite.step.1.2 pcSignedWrite.step.2 =
    (none,pcSignedWrite.step.1.2,pcSignedWrite.step.2) := Generic.runOwnership?_unsupported _ _ _ _ _ _ _ pc_dirty_fresh_none

theorem pc_duplicate_inventory : packedSeparationCheck (pcLayout.registrations ++ pcLayout.registrations) = false := by decide

def pcMissing : RecursiveRootDeclarations pcEnv [(pcName "ss",.array .storage (.int pcI16) none)] := .cons (.leaf (.signedArray pcI16 rfl)) .nil

theorem pc_missing_metadata : (prepareRecursiveComputedStorage pcMissing "PC" account).toOption.isSome = false := by decide

def pcWrong : RecursiveRootDeclarations pcEnv [(pcName "ss",.array .storage (.int pcI16) none),(pcName "us",.array .storage (.int .u256) none),
    (pcName "ws",.array .storage (.int .u256) none),(pcName "bs",.array .storage .bool none),(pcName "ys",.array .storage pcBytes.ty none),
    (pcName "zs",.array .storage pcAddress.ty none),(pcName "marker",.int .u256)] :=
  .cons (.leaf (.signedArray pcI16 rfl)) (.cons (.leaf .uintArray) (.cons (.leaf .uintArray) (.cons (.leaf (.scalarArray .bool))
    (.cons (.leaf (.scalarArray pcBytes)) (.cons (.leaf (.scalarArray pcAddress)) (.cons (.leaf (.fixed (.scalar (.int .u256) rfl))) .nil))))))

theorem pc_wrong_metadata : (prepareRecursiveComputedStorage pcWrong "PC" account).toOption.isSome = false := by decide

theorem pcNoopReady : (Generic.prepareOwnership? packedStepFrame (pcLayout.inventory.traversal pcFixed) 6 0 pcState pcResidual).isSome := by decide
@[irreducible]
def pcNoop : Generic.OwnershipPlan packedStepFrame (pcLayout.inventory.traversal pcFixed) 6 0 pcState pcResidual :=
  (Generic.prepareOwnership? packedStepFrame (pcLayout.inventory.traversal pcFixed) 6 0 pcState pcResidual).get pcNoopReady

theorem pc_noop_raw : pcNoop.raw = pcRaw := pcNoop.raw_from_encoding pcRaw _ rfl
  (pc_empty_inventory ▸ pc_initial_view) pc_initial_encoding

theorem pc_noop_whole_store : (pcNoop.after.source.world.accounts account).storage = (pcState.2.ex.world.accounts account).storage := by
  apply pcNoop.same_word_store rfl
  exact (congrFun pc_noop_raw 6).trans (show pcRaw 6 = 0 from rfl)

def pcExplicitStorage : Source.Storage pcEnv.layout (pcEnv.lay account) :=
  (pcState.2.ex.world.accounts account).storage.write (pcPath "marker") (uintValueOfWord pcEnv.layout 0)

theorem pc_explicit_view : finiteView pcLayout.registrations pcExplicitStorage pcRaw := by
  iterate 7 refine List.forall_mem_cons.2 ⟨rfl,?_⟩
  exact fun _ impossible => nomatch impossible

theorem pc_explicit_whole_identity : pcLayout.inventory.writeback pcFixed pcRaw pcExplicitStorage =
    some (pcExplicitStorage,packedMask (pcLayout.inventory.snapshot pcFixed pcRaw) pcRaw) :=
  pcLayout.inventory.writeback_unchanged pcFixed pcRaw pcExplicitStorage (by decide) pc_explicit_view

theorem pc_admin_distinction : (pcState.2.ex.world.accounts account).storage.cell (pcPath "marker") = none ∧
    pcExplicitStorage.cell (pcPath "marker") = some (uintValueOfWord pcEnv.layout 0) := ⟨rfl,rfl⟩

end Solidity.Yul.Views.Controls
