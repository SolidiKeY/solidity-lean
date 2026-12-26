import Solidity.Yul.Views.Generic.Interface
import Solidity.Yul.Views.GenericFlow.Following

/-!
# A checked write over a live inventory

The preparation, following and batch laws are stated once over `Traversal`; the reads of
declared headers, once over `OwnershipInterface`. Frame laws come from `CheckedWrite`.
-/
namespace Solidity.Yul.Views.Generic

/-- A checked write whose inventories are the traversal's, at the actual source state
before and at the saved raw map after. -/
structure OwnershipPlan {E Γ} (F : Source.Fr) (T : Traversal E F.this) (written value : Roadmap.Word)
    (s : Source.EMState E Γ) (r : ResidualJournal complementCarrierOwnership)
    extends CheckedWrite F written value s r where
  oldComputed : T.source? F s = some old
  nextComputed : T.snapshot? (saveSlot raw written value) = some next

/-- The preparation computations in the shape shared with checked following. -/
abbrev planShape {E Γ} (F : Source.Fr) (T : Traversal E F.this) (written value : Roadmap.Word)
    (state : Unit → Source.EMState E Γ) (journal : Unit → ResidualJournal complementCarrierOwnership) :
    GenericFlow.PreparationShape (List (ScalarPath E.layout (E.lay F.this))) SlotView
      (Source.Op E.layout E.lay E.lay) (OwnershipPlan F T written value (state ()) (journal ())) where
  inventory? := fun _ => T.source? F (state ())
  encode? := fun old => finiteEncode old ((state ()).2.ex.world.accounts F.this).storage
    (fun slot => (journal ()).cells (complementKey false F.this slot))
  checkOld := packedSeparationCheck
  next? := fun raw => T.snapshot? (saveSlot raw written value)
  checkNext := packedSeparationCheck
  write? := fun raw next => finiteAccountWrite? F.this next (saveSlot raw written value)
  build := fun old computed raw encoded checked next nextComputed nextChecked op prepared =>
    ⟨⟨old,raw,encoded,checked,next,nextChecked,op,prepared⟩,computed,nextComputed⟩

abbrev prepareOwnership? {E Γ} (F : Source.Fr) (T : Traversal E F.this) (written value : Roadmap.Word)
    (s : Source.EMState E Γ) (r : ResidualJournal complementCarrierOwnership) :
    Option (OwnershipPlan F T written value s r) :=
  (planShape F T written value (fun _ => s) (fun _ => r)).prepare?

namespace OwnershipPlan
variable {E : Source.Env} {Γ : Source.RCtx} {F : Source.Fr} {T : Traversal E F.this}
  {written value : Roadmap.Word}
  {s : Source.EMState E Γ} {r : ResidualJournal complementCarrierOwnership}
  (p : OwnershipPlan F T written value s r)

theorem old_agrees : T.snapshot? p.raw = some p.old :=
  T.snapshot_of_source F s p.raw p.old rfl p.oldComputed p.old_view

/-- The written state's own traversal finds exactly the checked next inventory. -/
theorem refreshed (static : F.static = false) : T.source? F p.step.1.2 = some p.next :=
  T.source_of_snapshot F p.step.1.2 p.nextRaw p.next rfl p.nextComputed (p.view static)

/-- An unchanged word recomputes the same inventory and keeps the whole store. -/
theorem same_word_store (static : F.static = false) (sameWord : p.raw written = value) :
    (p.after.source.world.accounts F.this).storage = (s.2.ex.world.accounts F.this).storage := by
  refine p.toCheckedWrite.same_word_store static sameWord ?_
  have sameRaw : saveSlot p.raw written value = p.raw :=
    (congrArg (saveSlot p.raw written) sameWord.symm).trans (saveSlot_unchanged p.raw written)
  have next := p.nextComputed
  rw [sameRaw,p.old_agrees] at next
  exact (Option.some.inj next).symm

/-- Neither the static flag nor the locals change what a prepared write computed. -/
def relocalize {Δ : Source.RCtx} (callee : Source.Locals E.layout Δ) : OwnershipPlan F T written value (callee,s.2) r :=
  ⟨⟨p.old,p.raw,p.encoded,p.oldChecked,p.next,p.nextChecked,p.sourceOp,p.prepared⟩,
    T.source_of_snapshot F (callee,s.2) p.raw p.old rfl p.old_agrees p.old_view,p.nextComputed⟩

def withStatic (static : Bool) : OwnershipPlan (F := {F with static := static}) T written value s r :=
  ⟨p.toCheckedWrite.withStatic static,
    T.source_of_snapshot {F with static := static} s p.raw p.old rfl p.old_agrees p.old_view,p.nextComputed⟩

theorem static_preserves_both : (p.withStatic true).step = ((.error (.revert []),s),r) :=
  (p.withStatic true).toCheckedWrite.static rfl

/-! ## Following writes -/

include p in
theorem raw_from_encoding (m : SlotView) (cs) (computed : T.snapshot? m = some cs)
    (view : finiteView cs (s.2.ex.world.accounts F.this).storage m)
    (encoded : finiteEncode cs (s.2.ex.world.accounts F.this).storage
      (fun q => r.cells (complementKey false F.this q)) = some m) : p.raw = m := by
  have actual := p.encoded
  rw [Option.some.inj (p.oldComputed.symm.trans (T.source_of_snapshot F s m cs rfl computed view))] at actual
  exact Option.some.inj (actual.symm.trans encoded)

/-- Recomputed ownership after an actual successful step gives the SAME raw map for
the next step. This is derived, not a desired trace-consistency input. -/
theorem following_raw {qslot qvalue} (child : OwnershipPlan F T qslot qvalue p.step.1.2 p.step.2)
    (static : F.static = false) : child.raw = p.nextRaw :=
  child.raw_from_encoding p.nextRaw p.next p.nextComputed (p.view static) (p.reencode static)

abbrev flowInput (static : F.static = false) (q v : Roadmap.Word) :
    GenericFlow.Following (planShape F T q v (fun _ => p.step.1.2) (fun _ => p.step.2)) :=
  ⟨fun _ => p.next,p.refreshed static,p.nextRaw,p.reencode static,p.nextChecked⟩

abbrev following? (static : F.static = false) (q v : Roadmap.Word) :
    Option (OwnershipPlan F T q v p.step.1.2 p.step.2) := (p.flowInput static q v).run?

theorem following_fresh (static : F.static = false) (q v : Roadmap.Word) :
    p.following? static q v = prepareOwnership? F T q v p.step.1.2 p.step.2 := (p.flowInput static q v).fresh

theorem following_ready (static : F.static = false) (q v : Roadmap.Word) (next)
    (computed : T.snapshot? (saveSlot p.nextRaw q v) = some next) (checked : packedSeparationCheck next = true)
    (decoded : (finiteAccountWrite? (T := E.lay) F.this next (saveSlot p.nextRaw q v)).isSome) :
    (p.following? static q v).isSome := (p.flowInput static q v).ready next computed checked decoded

/-! The same laws at an equal, closed description `m` of the written map. -/

theorem reencode_at (static : F.static = false) {m : SlotView} (same : p.nextRaw = m) :
    finiteEncode p.next (p.step.1.2.2.ex.world.accounts F.this).storage
      (fun q => p.step.2.cells (complementKey false F.this q)) = some m :=
  (p.reencode static).trans (congrArg some same)

theorem following_raw_at (static : F.static = false) {m : SlotView} (same : p.nextRaw = m) {q v : Roadmap.Word}
    (child : OwnershipPlan F T q v p.step.1.2 p.step.2) : child.nextRaw = saveSlot m q v :=
  congrArg (saveSlot · q v) ((p.following_raw child static).trans same)

theorem following_none_at (static : F.static = false) {m : SlotView} (same : p.nextRaw = m) {q v : Roadmap.Word} {next}
    (computed : T.snapshot? (saveSlot m q v) = some next)
    (missing : finiteAccountWrite? (T := E.lay) F.this next (saveSlot m q v) = none) : p.following? static q v = none := by
  subst same
  exact (p.flowInput static q v).none_of_write_none next computed missing

theorem prepare_eq : prepareOwnership? F T written value s r = some p :=
  ((planShape F T written value (fun _ => s) (fun _ => r)).prepare_finish
    p.old p.oldComputed p.raw p.encoded p.oldChecked).trans
    ((planShape F T written value (fun _ => s) (fun _ => r)).finish_eq _ _ _ _ _
      p.next p.nextComputed p.nextChecked p.sourceOp p.prepared)

/-! ## Reads of a declared inventory -/

variable {I : OwnershipInterface E F.this} {fixed : Roadmap.Evm.Fixed}
  (d : OwnershipPlan F (I.traversal fixed) written value s r)

theorem next_snapshot : d.next = I.snapshot fixed d.nextRaw := (Option.some.inj d.nextComputed).symm

/-- The live view at any equal description of the written map. -/
theorem view_at (static : F.static = false) {m : SlotView} (same : d.nextRaw = m) :
    finiteView (I.snapshot fixed m) (d.step.1.2.2.ex.world.accounts F.this).storage m := by
  subst same
  exact d.next_snapshot ▸ d.view static

theorem ready_at (static : F.static = false) {m : SlotView} (same : d.nextRaw = m) {q v : Roadmap.Word}
    (checked : packedSeparationCheck (I.snapshot fixed (saveSlot m q v)) = true)
    (decoded : (finiteAccountWrite? (T := E.lay) F.this (I.snapshot fixed (saveSlot m q v)) (saveSlot m q v)).isSome) :
    (d.following? static q v).isSome := by
  subst same
  exact d.following_ready static q v _ rfl checked decoded

/-- A byte outside the written inventory reads back from the residual journal. -/
theorem residual_at (static : F.static = false) {m : SlotView} (same : d.nextRaw = m) (q : Roadmap.Word) (i : Fin 32)
    (unowned : packedOwnsByte (I.snapshot fixed m) q i = false) :
    lowByte (d.step.2.cells (complementKey false F.this q)) i = lowByte (m q) i := by
  subst same
  exact d.residual_byte static q i (d.next_snapshot ▸ unowned)

theorem next_roots (static : F.static = false) :
    finiteView I.roots (d.step.1.2.2.ex.world.accounts F.this).storage d.nextRaw :=
  fun c member => d.view_at static rfl c (I.root_member fixed d.nextRaw c member)

theorem readLen (static : F.static = false) (e : I.Entry) :
    (Source.readLen F (I.path e)).run d.step.1.2 = (.ok (d.nextRaw (I.header e).slot).val,d.step.1.2) :=
  I.readLen F _ _ e rfl (d.next_roots static _ (I.header_root e))

/-- A read of the saved header slot returns the actual written word. -/
theorem header_readLen (static : F.static = false) (e : I.Entry) (target : (I.header e).slot = written) :
    (Source.readLen F (I.path e)).run d.step.1.2 = (.ok value.val,d.step.1.2) := by
  have read := d.readLen static e
  rw [target,show d.nextRaw written = value from find_saveSlot _ _ _] at read
  exact read

theorem registered_other_read (static : F.static = false) (c : ScalarPath E.layout (E.lay F.this))
    (member : c ∈ I.roots) (other : c.slot ≠ written) :
    (d.step.1.2.2.ex.world.accounts F.this).storage.read c.path = (s.2.ex.world.accounts F.this).storage.read c.path :=
  d.other_slot_read static c (I.sourceInventory_roots fixed F s d.old d.oldComputed c member)
    (d.next_snapshot ▸ I.root_member fixed d.nextRaw c member) other

end OwnershipPlan

/-- Canonical PREPARATION runner, not Yul execution/admission. None retains the
actual successful prefix's whole source/residual state. A source error stops
with its exact result and state. Finite request length is the recursion index;
there is no extra root/length/domain/fuel cap. -/
def runOwnership? {E Γ} (F : Source.Fr) (T : Traversal E F.this) :
    List (Roadmap.Word × Roadmap.Word) → Source.EMState E Γ → ResidualJournal complementCarrierOwnership →
      (Option (Except Source.Halt Unit) × Source.EMState E Γ × ResidualJournal complementCarrierOwnership)
  | [],s,r => (some (.ok ()),s,r)
  | (q,v)::rest,s,r => match prepareOwnership? F T q v s r with
    | none => (none,s,r)
    | some p => match p.step.1.1 with
      | .error e => (some (.error e),p.step.1.2,p.step.2)
      | .ok () => runOwnership? F T rest p.step.1.2 p.step.2

variable {E : Source.Env} {Γ : Source.RCtx}

theorem runOwnership?_unsupported (F : Source.Fr) (T : Traversal E F.this)
    (q v) (rest) (s : Source.EMState E Γ) (r) (missing : prepareOwnership? F T q v s r = none) :
    runOwnership? F T ((q,v)::rest) s r = (none,s,r) := by
  rw [runOwnership?,missing]

theorem runOwnership?_MemOK (F : Source.Fr) (T : Traversal E F.this)
    (requests) (s : Source.EMState E Γ) (r) (H : Source.HeapTy) (ok : Source.MemOK E H s) :
    Source.MemOK E H (runOwnership? F T requests s r).2.1 := by
  induction requests generalizing s r with
  | nil => exact ok
  | cons request rest ih =>
    obtain ⟨q,v⟩ := request
    unfold runOwnership?
    split
    next absent => exact ok
    next p prepared =>
      split
      next error failed => exact p.MemOK H ok
      next success => exact ih p.step.1.2 p.step.2 (p.MemOK H ok)

namespace OwnershipPlan
variable {F : Source.Fr} {T : Traversal E F.this} {written value : Roadmap.Word}
  {s : Source.EMState E Γ} {r : ResidualJournal complementCarrierOwnership}
  (p : OwnershipPlan F T written value s r)

theorem batch_nonstatic (rest) (static : F.static = false) :
    runOwnership? F T ((written,value)::rest) s r = runOwnership? F T rest p.step.1.2 p.step.2 := by
  rw [runOwnership?,p.prepare_eq]
  have success : p.step.1.1 = .ok () := congrArg (fun z => z.1.1) (p.nonstatic static)
  dsimp only
  rw [success]

include p in
theorem batch_static (rest) (static : F.static = true) :
    runOwnership? F T ((written,value)::rest) s r = (some (.error (.revert [])),s,r) := by
  rw [runOwnership?,p.prepare_eq]
  dsimp only
  rw [p.static static]

theorem batch_late_unsupported (q v) (rest) (static : F.static = false)
    (missing : prepareOwnership? F T q v p.step.1.2 p.step.2 = none) :
    runOwnership? F T ((written,value)::(q,v)::rest) s r = (none,p.step.1.2,p.step.2) :=
  (p.batch_nonstatic ((q,v)::rest) static).trans (runOwnership?_unsupported F T q v rest _ _ missing)

end OwnershipPlan
end Solidity.Yul.Views.Generic
