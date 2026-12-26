import Solidity.Yul.Views.RetainedArrayImage
import Solidity.Yul.Views.Generic.Traversal

namespace Solidity.Yul.Views

theorem retainedChildrenSource_view {E τ b child active Γ} {F : Source.Fr}
    {r : @RetainedArrayLayout E τ b child active F.this} (fixed) (s : Source.EMState E Γ) (m : SlotView)
    (elements : List (RetainedElementPack r fixed))
    (view : finiteView (elements.flatMap (fun e => e.2.registrations)) (s.2.ex.world.accounts F.this).storage m) :
    retainedChildrenSource? fixed s elements = some (elements.flatMap (fun e => e.2.snapshot fixed m)) := by
  induction elements with
  | nil => rfl
  | cons element rest ih =>
    have bank : E.transientRoot (r.path.go (.index element.1))=false := r.bank
    have here : finiteView element.2.registrations (s.2.ex.world.accounts F.this).storage m :=
      fun c member => view c (List.mem_append_left _ member)
    have tail : finiteView (rest.flatMap (fun e => e.2.registrations)) (s.2.ex.world.accounts F.this).storage m :=
      fun c member => view c (List.mem_append_right _ member)
    rw [retainedChildrenSource?,element.2.source_view fixed F s rfl m bank here,ih tail]
    rfl

theorem RetainedArrayImage.source_view {E τ b child active Γ} {F : Source.Fr} {r fixed visits length}
    (image : @RetainedArrayImage E τ b child active F.this r fixed visits length) (s : Source.EMState E Γ) (m : SlotView)
    (view : finiteView image.registrations (s.2.ex.world.accounts F.this).storage m) :
    image.sourceInventory? s=some (image.snapshot m) := by
  unfold sourceInventory?
  rw [retainedChildrenSource_view fixed s m image.elements (fun c member => view c (List.mem_cons_of_mem _ member))]
  rfl

/-- Complete actual source traversal: outer readLen chooses the length, and the
indices visited at it add dormant children BEFORE the common typed traversal. -/
def RetainedArrayLayout.sourceInventory? {E τ b child active Γ} {F : Source.Fr}
    (r : @RetainedArrayLayout E τ b child active F.this) (fixed : Roadmap.Evm.Fixed)
    (visits : Nat → List Nat) (s : Source.EMState E Γ) := do
  let n ← aggregateSourceLengths F s r.header
  let image ← prepareRetainedArrayImage? r fixed visits n
  image.sourceInventory? s

def RetainedArrayLayout.snapshot? {E τ b child active a} (r : @RetainedArrayLayout E τ b child active a)
    (fixed : Roadmap.Evm.Fixed) (visits : Nat → List Nat) (m : SlotView) := do
  let image ← prepareRetainedArrayImage? r fixed visits (m r.header.slot)
  pure (image.snapshot m)

theorem RetainedArrayLayout.snapshot_image {E τ b child active a} (r : @RetainedArrayLayout E τ b child active a)
    (fixed visits) (m : SlotView) (image : RetainedArrayImage r fixed visits (m r.header.slot)) :
    r.snapshot? fixed visits m = some (image.snapshot m) := by
  unfold snapshot?
  rw [image.prepared]
  rfl

/-- Traversal agreement covers EVERY encountered descendant header, including dormant
paths: the length read selects the image, and the viewed image selects the paths. -/
def RetainedArrayLayout.traversal {E τ b child active a} (r : @RetainedArrayLayout E τ b child active a)
    (fixed : Roadmap.Evm.Fixed) (visits : Nat → List Nat) : Generic.Traversal E a where
  source? := fun F s => if here : F.this = a then by subst here; exact r.sourceInventory? fixed visits s else none
  snapshot? := r.snapshot? fixed visits
  source_of_snapshot := by
    intro Γ F s m cs here computed view
    subst here
    rw [dif_pos rfl]
    obtain ⟨image,prepared,same⟩ := Option.bind_eq_some_iff.mp computed
    cases same
    change r.sourceInventory? fixed visits s = _
    unfold sourceInventory?
    rw [r.sourceLength_view s m (view _ List.mem_cons_self)]
    dsimp only [Bind.bind,Option.bind]
    rw [prepared]
    exact image.source_view s m (fun c member => view c (image.snapshot_roots m c member))
  snapshot_of_source := by
    intro Γ F s m cs here ready view
    subst here
    rw [dif_pos rfl] at ready
    change r.sourceInventory? fixed visits s = _ at ready
    obtain ⟨n,length,rest⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨image,prepared,computed⟩ := Option.bind_eq_some_iff.mp rest
    have roots : finiteView image.registrations (s.2.ex.world.accounts F.this).storage m :=
      fun c member => view c (image.source_roots s cs computed c member)
    have same : n = m r.header.slot :=
      Option.some.inj (length.symm.trans (r.sourceLength_view s m (roots _ List.mem_cons_self)))
    subst same
    exact (r.snapshot_image fixed visits m image).trans ((image.source_view s m roots).symm.trans computed)

/-- Checked writeback over a supplied image; `RetainedArrayLayout.snapshot_image` says that
preparing the inventory yields the snapshot of that image. -/
def retainedSnapshotWriteback {E τ b child active a} {r fixed visits length}
    (image : @RetainedArrayImage E τ b child active a r fixed visits length)
    (m : SlotView) (store : Source.Storage E.layout (E.lay a)) :=
  if packedSeparationCheck (image.snapshot m) then packedStoreWriteback (image.snapshot m) m store else none

theorem retainedSnapshot_reencode {E τ b child active a} {r fixed visits length}
    (image : @RetainedArrayImage E τ b child active a r fixed visits length)
    (m : SlotView) (store out : Source.Storage E.layout (E.lay a)) (residual : SlotView)
    (step : retainedSnapshotWriteback image m store = some (out,residual)) :
    finiteEncode (image.snapshot m) out residual = some m := by
  unfold retainedSnapshotWriteback at step
  split at step
  · exact packedStoreWriteback_reencode _ _ _ _ _ ((packedSeparationCheck_iff _).mp (by assumption)) step
  · cases step

theorem retainedSnapshot_unchanged {E τ b child active a} {r fixed visits length}
    (image : @RetainedArrayImage E τ b child active a r fixed visits length)
    (m : SlotView) (store : Source.Storage E.layout (E.lay a))
    (checked : packedSeparationCheck (image.snapshot m) = true) (view : finiteView (image.snapshot m) store m) :
    retainedSnapshotWriteback image m store = some (store,packedMask (image.snapshot m) m) := by
  unfold retainedSnapshotWriteback
  rw [checked]
  exact packedStoreWriteback_unchanged _ _ _ _ view rfl

end Solidity.Yul.Views
