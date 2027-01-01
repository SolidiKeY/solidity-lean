import Solidity.Yul.Views.OwnershipTransport

/-!
# One checked storage write

`CheckedWrite` holds what every checked raw storage write shares: the decoded old
inventory, the raw map it encodes, the next inventory and the journaled source
operation. Families extend it with the equations that compute their inventories,
so the frame, read, rollback and transaction-end laws below are stated only here.
-/
namespace Solidity.Yul.Views.Generic

/-- State-indexed checked preparation, not another source state. All fields
are actual computation/input equations. No final view/inverse/frame law fields. -/
structure CheckedWrite {E Γ} (F : Source.Fr) (written value : Roadmap.Word)
    (s : Source.EMState E Γ) (r : ResidualJournal complementCarrierOwnership) where
  old : List (ScalarPath E.layout (E.lay F.this))
  raw : SlotView
  encoded : finiteEncode old (s.2.ex.world.accounts F.this).storage (fun q => r.cells (complementKey false F.this q)) = some raw
  oldChecked : packedSeparationCheck old = true
  next : List (ScalarPath E.layout (E.lay F.this))
  nextChecked : packedSeparationCheck next = true
  sourceOp : Source.Op E.layout E.lay E.lay
  prepared : finiteAccountWrite? F.this next (saveSlot raw written value) = some sourceOp

namespace CheckedWrite
variable {E : Source.Env} {Γ : Source.RCtx} {F : Source.Fr} {written value : Roadmap.Word}
  {s : Source.EMState E Γ} {r : ResidualJournal complementCarrierOwnership}
  (p : CheckedWrite F written value s r)

abbrev nextRaw := saveSlot p.raw written value
abbrev updates :=
  ownershipUpdates false F.this (ownershipSupport p.old p.next written) (packedMask p.next p.nextRaw)

def step :=
  let source := (Source.applyOp F p.sourceOp).run s
  (source,match source.1 with | .error _ => r | .ok _ => residualRun r p.updates)

def before (_ : CheckedWrite F written value s r) :
    ResidualCompanion E.layout E.lay E.lay complementCarrierOwnership := ⟨s.2.ex,r⟩

def after : ResidualCompanion E.layout E.lay E.lay complementCarrierOwnership :=
  ⟨p.step.1.2.2.ex,p.step.2⟩

include p in
theorem old_view : finiteView p.old (s.2.ex.world.accounts F.this).storage p.raw :=
  finiteEncode_view p.old _ _ p.raw ((packedSeparationCheck_iff _).mp p.oldChecked) p.encoded

theorem static (static : F.static = true) : p.step = ((.error (.revert []),s),r) := by
  unfold step
  rw [actualApplyOp_run,static]
  rfl

theorem nonstatic (static : F.static = false) :
    p.step = ((.ok (),(s.1,{s.2 with ex := s.2.ex.apply p.sourceOp})),residualRun r p.updates) := by
  unfold step
  rw [actualApplyOp_run,static]
  rfl

theorem MemOK (H : Source.HeapTy) (ok : Source.MemOK E H s) : Source.MemOK E H p.step.1.2 := by
  cases static : F.static
  · rw [p.nonstatic static]
    exact ⟨⟨⟨ok.1.1.heap,ok.1.1.le⟩,ok.1.2⟩,ok.2.1,ok.2.2⟩
  · rw [p.static static]
    exact ok

theorem complement (static : F.static = false) :
    (fun q => p.step.2.cells (complementKey false F.this q)) = packedMask p.next p.nextRaw := by
  rw [p.nonstatic static]
  exact ownership_transport_slice p.old p.next _ r false F.this p.raw p.encoded written value

theorem view (static : F.static = false) :
    finiteView p.next (p.step.1.2.2.ex.world.accounts F.this).storage p.nextRaw := by
  rw [p.nonstatic static]
  exact finiteAccountWrite_view F.this p.next p.nextRaw s.2.ex p.sourceOp ((packedSeparationCheck_iff _).mp p.nextChecked) p.prepared

theorem reencode (static : F.static = false) :
    finiteEncode p.next (p.step.1.2.2.ex.world.accounts F.this).storage
      (fun q => p.step.2.cells (complementKey false F.this q)) = some p.nextRaw := by
  rw [p.complement static]
  exact finiteEncode_fromComplement _ _ _ ((packedSeparationCheck_iff _).mp p.nextChecked) (p.view static)

theorem account_other (b : Roadmap.Address) (different : b ≠ F.this) :
    p.after.source.world.accounts b = s.2.ex.world.accounts b := by
  unfold after
  cases static : F.static
  · obtain ⟨update,_,same⟩ := Option.map_eq_some_iff.mp p.prepared
    rw [p.nonstatic static]
    change ((s.2.ex.apply p.sourceOp).world.accounts b) = _
    rw [← same]
    exact Source.World.set_other _ different _
  · rw [p.static static]

theorem unselected (q : Source.SPath) (outside : ∀ c ∈ p.next, q ≠ c.path) :
    (p.after.source.world.accounts F.this).storage.cell q = (s.2.ex.world.accounts F.this).storage.cell q := by
  unfold after
  cases static : F.static
  · rw [p.nonstatic static]
    exact finiteAccountWrite_other F.this p.next p.nextRaw s.2.ex p.sourceOp p.prepared q outside
  · rw [p.static static]

/-- Actual typed reads are preserved when the physical slot is not written. Canonical
encode injectivity derives the value; no readback assumption is an input. -/
theorem other_slot_read (static : F.static = false) (c : ScalarPath E.layout (E.lay F.this))
    (old : c ∈ p.old) (next : c ∈ p.next) (different : c.slot ≠ written) :
    (p.step.1.2.2.ex.world.accounts F.this).storage.read c.path = (s.2.ex.world.accounts F.this).storage.read c.path := by
  obtain ⟨v,read,encoded⟩ := Option.map_eq_some_iff.mp (p.old_view c old)
  obtain ⟨w,after,encodedAfter⟩ := Option.map_eq_some_iff.mp (p.view static c next)
  have word : p.nextRaw c.slot = p.raw c.slot := find_saveSlot_other p.raw written c.slot value different
  have same : w = v := c.codec.encode_injective (encodedAfter.trans ((congrArg c.field.findWord word).trans encoded.symm))
  rw [same] at after
  exact after.trans read.symm

/-- Every actually unowned byte survives the single combined complementary
write, including partial-slot padding and newly dead element bytes. -/
theorem residual_byte (static : F.static = false) (q : Roadmap.Word) (i : Fin 32)
    (unowned : packedOwnsByte p.next q i = false) :
    lowByte (p.step.2.cells (complementKey false F.this q)) i = lowByte (p.nextRaw q) i := by
  rw [congrFun (p.complement static) q]
  exact packedMask_residual p.next p.nextRaw q i unowned

theorem dead_word (static : F.static = false) (q : Roadmap.Word) (outside : ∀ c ∈ p.next, c.slot ≠ q) :
    p.step.2.cells (complementKey false F.this q) = p.nextRaw q :=
  (congrFun (p.complement static) q).trans (packedMask_unowned_slot p.next p.nextRaw q outside)

theorem locals : p.step.1.2.1 = s.1 := by
  cases static : F.static
  · rw [p.nonstatic static]
  · rw [p.static static]

/-! ## Frames, rollback and transaction end -/

theorem companion (static : F.static = false) :
    p.after = companionRunResidual (companionRunSource p.before [p.sourceOp]) p.updates := by
  unfold after
  rw [p.nonstatic static]
  rfl

/-- Pure changing-inventory writeback and actual journaled source execution
produce the SAME whole store and SAME complementary map. -/
theorem pure_connection (static : F.static = false) :
    packedStoreWriteback p.next p.nextRaw (s.2.ex.world.accounts F.this).storage =
      some ((p.step.1.2.2.ex.world.accounts F.this).storage,fun q => p.step.2.cells (complementKey false F.this q)) := by
  obtain ⟨out,decoded,actual,_,_⟩ := finiteAccountWrite_actual F.this p.next p.nextRaw s.2.ex p.sourceOp p.prepared
  rw [p.complement static,p.nonstatic static]
  change packedStoreWriteback p.next p.nextRaw _ = some (((s.2.ex.apply p.sourceOp).world.accounts F.this).storage,_)
  rw [actual]
  unfold packedStoreWriteback
  rw [decoded,Option.map_some]

theorem rollback (static : F.static = false)
    (caller : Roadmap.Address) (amount : Roadmap.Word) (input : Roadmap.Bytes) :
    companionRollback (companionEnter p.before F.this caller amount input false) p.after = p.before := by
  rw [p.companion static]
  exact companionRollback_run _ _ _ _ _ _ _ _

theorem committed_child_outer_rollback {qslot qvalue}
    (child : CheckedWrite F qslot qvalue p.step.1.2 p.step.2) (static : F.static = false) :
    companionRollback (companionEnter p.before F.this F.this 0 [] false)
      (companionCommit (companionEnter p.after F.this F.this 0 [] false) child.after) = p.before := by
  rw [child.companion static]
  change companionRollback (companionEnter p.before F.this F.this 0 [] false)
    (companionCommit (companionEnter p.after F.this F.this 0 [] false)
      (companionRunResidual (companionRunSource p.after [child.sourceOp]) child.updates)) = p.before
  rw [p.companion static]
  exact companionRollback_outer_commit p.before [p.sourceOp] [child.sourceOp] p.updates child.updates F.this F.this 0 [] false

theorem other_key (k : ResidualKey complementCarrierOwnership) (other : k.transient ≠ false ∨ k.address ≠ F.this) :
    p.step.2.cells k = r.cells k := by
  cases static : F.static
  · rw [p.nonstatic static]
    apply residualRun_other
    intro w member same
    obtain ⟨slot,_,equal⟩ := List.mem_map.mp member
    subst w
    rcases other with bank | account
    · exact bank (congrArg ResidualKey.transient same)
    · exact account (congrArg ResidualKey.address same)
  · rw [p.static static]

theorem endTx (q : Roadmap.Word) :
    (companionEndTx p.after).source.world = p.after.source.world ∧
    (companionEndTx p.after).residual.cells (complementKey false F.this q) = p.after.residual.cells (complementKey false F.this q) ∧
    (companionEndTx p.after).source.transient = Source.Transient.empty ∧
    (companionEndTx p.after).residual.cells (complementKey true F.this q) = 0 ∧
    (companionEndTx p.after).source.journal = [] ∧ (companionEndTx p.after).residual.journal = [] :=
  ⟨rfl,residualEndTx_persistent _ _ rfl,rfl,residualEndTx_transient _ _ rfl,rfl,rfl⟩

/-- The represented persistent map survives the ACTUAL transaction finalization. -/
theorem endTx_reencode (static : F.static = false) :
    finiteEncode p.next ((companionEndTx p.after).source.world.accounts F.this).storage
      (fun q => (companionEndTx p.after).residual.cells (complementKey false F.this q)) = some p.nextRaw := by
  simpa only [companionEndTx,residualEndTx] using p.reencode static

theorem transient_unchanged : p.after.source.transient = s.2.ex.transient := by
  unfold after
  cases static : F.static
  · obtain ⟨update,_,same⟩ := Option.map_eq_some_iff.mp p.prepared
    rw [p.nonstatic static,← same]
    rfl
  · rw [p.static static]

/-- Unchanged physical input over an unchanged inventory preserves the WHOLE
administrative store, including None versus explicit-default cells. Ordinary
Source.applyOp still journals the operation; this is not whole EMState identity. -/
theorem same_word_store (static : F.static = false) (sameWord : p.raw written = value) (sameNext : p.next = p.old) :
    (p.after.source.world.accounts F.this).storage = (s.2.ex.world.accounts F.this).storage := by
  have sameRaw : p.nextRaw = p.raw :=
    (congrArg (saveSlot p.raw written) sameWord.symm).trans (saveSlot_unchanged p.raw written)
  unfold after
  rw [p.nonstatic static]
  refine finiteAccountWrite_unchanged F.this p.next p.nextRaw s.2.ex p.sourceOp p.prepared ?_
  rw [sameNext,sameRaw]
  exact p.old_view

/-- The same prepared write in a frame with another static flag. -/
def withStatic (static : Bool) : CheckedWrite (F := {F with static := static}) written value s r :=
  ⟨p.old,p.raw,p.encoded,p.oldChecked,p.next,p.nextChecked,p.sourceOp,p.prepared⟩

end CheckedWrite
end Solidity.Yul.Views.Generic
