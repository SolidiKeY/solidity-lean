import Solidity.Yul.Views.OwnedBoolFrame
import Solidity.Yul.Views.Generic.Plan

/-!
# Checked writes with owned true bytes

A live inventory whose bool fields may hold any nonzero byte: the chosen byte of each
field is journaled beside the residual complement. Everything about the write itself is
inherited from `Generic.CheckedWrite`; only the representation journal is stated here.
-/
namespace Solidity.Yul.Views

theorem representedPath_nonbool {D L} (c : ScalarPath D L) (code : BoolTrueByte)
    (notBool : L c.path≠.bool) : representedPath c code=c := by
  unfold representedPath
  rw [dif_neg notBool]

/-- Length headers are real uint256 cells, so the bool representation extension
cannot change their source reads or physical encodings. -/
theorem represented_view_nonbool {D L} (cs : List (ScalarPath D L)) (bank) (a) (encoding)
    (s : Source.Storage D L) (m : SlotView) (view : finiteView (representedRegistry cs bank a encoding) s m)
    (c : ScalarPath D L) (member : c ∈ cs) (notBool : L c.path≠.bool) :
    scalarPathView c.path c.codec c.slot s m := by
  have here := view (representedPath c (encoding.cells (ownedByteKey bank a c))) (List.mem_map.mpr ⟨c,member,rfl⟩)
  rw [representedPath_nonbool c _ notBool] at here
  exact here

/-- The declared inventory; every new true byte comes from the SAME complete raw
snapshot. Dropped keys retain their history until reused. -/
def encodingNext {E a} (I : Generic.OwnershipInterface E a)
    (fixed : Roadmap.Evm.Fixed) (raw : SlotView) (encoding : BoolEncodingJournal) :=
  boolEncodingRun encoding (encodingWrites (I.snapshot fixed raw) false a raw encoding)

/-- Length headers are never bool, so a represented view still computes the source
traversal of the unrepresented inventory. -/
theorem sourceInventory_represented {E Γ} (F : Source.Fr) {a} (I : Generic.OwnershipInterface E a) (fixed : Roadmap.Evm.Fixed)
    (s : Source.EMState E Γ) (cs : List (ScalarPath E.layout (E.lay a))) (encoding) (m : SlotView)
    (roots : ∀ c ∈ I.roots, c ∈ cs)
    (view : finiteView (representedRegistry cs false a encoding) (s.2.ex.world.accounts a).storage m)
    (here : F.this = a := by rfl) : I.sourceInventory? fixed F s = some (I.snapshot fixed m) :=
  I.sourceInventory_headers fixed F s m here fun e =>
    represented_view_nonbool cs false a encoding _ m view _ (roots _ (I.header_root e))
      (fun bool => by cases (I.header_word e).symm.trans bool)

/-- Actual computation equations only. Before-source, complement and owned-byte
journal are indices; no final view, inverse or safety law is assumed. -/
structure RepresentedOwnershipPlan {E Γ} (F : Source.Fr) (I : Generic.OwnershipInterface E F.this)
    (fixed : Roadmap.Evm.Fixed) (written value : Roadmap.Word) (s : Source.EMState E Γ)
    (r : ResidualJournal complementCarrierOwnership) (encoding : BoolEncodingJournal)
    extends Generic.CheckedWrite F written value s r where
  base : List (ScalarPath E.layout (E.lay F.this))
  baseComputed : I.sourceInventory? fixed F s = some base
  baseChecked : packedSeparationCheck base = true
  oldShape : old = representedRegistry base false F.this encoding
  liveChecked : packedSeparationCheck (I.snapshot fixed (saveSlot raw written value)) = true
  nextShape : next = representedRegistry (I.snapshot fixed (saveSlot raw written value)) false F.this
    (encodingNext I fixed (saveSlot raw written value) encoding)

theorem representedRegistry_checked {D L} {cs : List (ScalarPath D L)} (bank a encoding)
    (checked : packedSeparationCheck cs = true) : packedSeparationCheck (representedRegistry cs bank a encoding) = true :=
  (packedSeparationCheck_iff _).mpr (representedRegistry_separated _ _ _ _ ((packedSeparationCheck_iff _).mp checked))

abbrev representedShape {E Γ} (F : Source.Fr) (I : Generic.OwnershipInterface E F.this) (fixed : Roadmap.Evm.Fixed)
    (written value : Roadmap.Word) (s : Source.EMState E Γ)
    (r : ResidualJournal complementCarrierOwnership) (encoding : BoolEncodingJournal) :
    GenericFlow.PreparationShape (List (ScalarPath E.layout (E.lay F.this))) SlotView
      (Source.Op E.layout E.lay E.lay) (RepresentedOwnershipPlan F I fixed written value s r encoding) where
  inventory? := fun _ => I.sourceInventory? fixed F s
  encode? := fun base => finiteEncode (representedRegistry base false F.this encoding)
    (s.2.ex.world.accounts F.this).storage (fun q => r.cells (complementKey false F.this q))
  checkOld := packedSeparationCheck
  next? := fun raw => some (I.snapshot fixed (saveSlot raw written value))
  checkNext := packedSeparationCheck
  write? := fun raw next => finiteAccountWrite? F.this (representedRegistry next false F.this
    (encodingNext I fixed (saveSlot raw written value) encoding)) (saveSlot raw written value)
  build := fun base computed raw encoded checked _ live liveChecked op prepared =>
    ⟨⟨_,raw,encoded,representedRegistry_checked _ _ _ checked,_,representedRegistry_checked _ _ _ liveChecked,op,prepared⟩,
      base,computed,checked,rfl,(congrArg packedSeparationCheck (Option.some.inj live)).trans liveChecked,
      congrArg (representedRegistry · false F.this _) (Option.some.inj live).symm⟩

def prepareRepresentedOwnership? {E Γ} (F : Source.Fr) (I : Generic.OwnershipInterface E F.this)
    (fixed : Roadmap.Evm.Fixed) (written value : Roadmap.Word) (s : Source.EMState E Γ)
    (r : ResidualJournal complementCarrierOwnership) (encoding : BoolEncodingJournal) :
    Option (RepresentedOwnershipPlan F I fixed written value s r encoding) :=
  (representedShape F I fixed written value s r encoding).prepare?

namespace RepresentedOwnershipPlan
variable {E : Source.Env} {Γ : Source.RCtx} {F : Source.Fr} {I : Generic.OwnershipInterface E F.this}
  {fixed : Roadmap.Evm.Fixed} {written value : Roadmap.Word} {s : Source.EMState E Γ}
  {r : ResidualJournal complementCarrierOwnership} {encoding : BoolEncodingJournal}
  (p : RepresentedOwnershipPlan F I fixed written value s r encoding)

def nextEncoding := encodingNext I fixed p.nextRaw encoding

/-- The inherited source/residual step, with the byte journal it commits. -/
def step := (p.toCheckedWrite.step,
  match p.toCheckedWrite.step.1.1 with | .error _ => encoding | .ok _ => p.nextEncoding)

theorem base_agrees : p.base = I.snapshot fixed p.raw :=
  Option.some.inj (p.baseComputed.symm.trans (sourceInventory_represented F I fixed s p.base encoding p.raw
    (I.sourceInventory_roots fixed F s p.base p.baseComputed) (p.oldShape ▸ p.old_view)))

theorem static (static : F.static = true) : p.step = (((.error (.revert []),s),r),encoding) := by
  unfold step
  rw [p.toCheckedWrite.static static]

theorem nonstatic (static : F.static = false) :
    p.step = (((.ok (),(s.1,{s.2 with ex := s.2.ex.apply p.sourceOp})),residualRun r p.updates),p.nextEncoding) := by
  unfold step
  rw [p.toCheckedWrite.nonstatic static]

theorem step_encoding (static : F.static = false) : p.step.2 = p.nextEncoding :=
  congrArg Prod.snd (p.nonstatic static)

theorem refreshed (static : F.static = false) :
    I.sourceInventory? fixed F p.step.1.1.2 = some (I.snapshot fixed p.nextRaw) :=
  sourceInventory_represented F I fixed p.step.1.1.2 _ p.nextEncoding p.nextRaw
    (I.root_member fixed p.nextRaw) (p.nextShape ▸ p.view static)

theorem reencode_current (static : F.static = false) :
    finiteEncode (representedRegistry (I.snapshot fixed p.nextRaw) false F.this p.step.2)
      (p.step.1.1.2.2.ex.world.accounts F.this).storage
      (fun q => p.step.1.2.cells (complementKey false F.this q)) = some p.nextRaw := by
  rw [p.step_encoding static]
  exact p.nextShape ▸ p.reencode static

/-- Exact owned-byte choices for each live field derive from the next raw map;
old keys dropped on shrink remain latent and outside the live view. -/
theorem owned_codes (static : F.static = false) (c) (member : c ∈ I.snapshot fixed p.nextRaw) :
    p.step.2.cells (ownedByteKey false F.this c) =
      chosenPathCode c (encoding.cells (ownedByteKey false F.this c)) p.nextRaw := by
  rw [p.step_encoding static]
  exact encodingWrites_result _ _ _ _ _ ((packedSeparationCheck_iff _).mp p.liveChecked) c member

theorem owned_other (static : F.static = false) (key)
    (outside : ∀ c ∈ I.snapshot fixed p.nextRaw, key ≠ ownedByteKey false F.this c) :
    p.step.2.cells key = encoding.cells key := by
  rw [p.step_encoding static]
  exact encodingWrites_other _ _ _ _ _ _ key outside

theorem encoding_rollback (static : F.static = false) :
    boolEncodingRollback encoding.journal.length p.step.2 = encoding := by
  rw [p.step_encoding static]
  exact boolEncodingRollback_run encoding _

theorem child_encoding_rollback {q v} (child : RepresentedOwnershipPlan F I fixed q v p.step.1.1.2 p.step.1.2 p.step.2)
    (static : F.static = false) : boolEncodingRollback encoding.journal.length child.step.2 = encoding := by
  have restore := boolEncodingRollback_run encoding
    (encodingWrites (I.snapshot fixed p.nextRaw) false F.this p.nextRaw encoding ++
      encodingWrites (I.snapshot fixed child.nextRaw) false F.this child.nextRaw p.step.2)
  rw [boolEncodingRun_append] at restore
  have joined := congrArg (boolEncodingRun · (encodingWrites (I.snapshot fixed child.nextRaw) false F.this child.nextRaw p.step.2))
    (p.step_encoding static)
  exact (congrArg (boolEncodingRollback encoding.journal.length)
    ((child.step_encoding static).trans joined)).trans restore

theorem unchanged_encoding (sameWord : p.raw written = value) : p.nextEncoding = encoding := by
  have sameRaw : p.nextRaw = p.raw :=
    (congrArg (saveSlot p.raw written) sameWord.symm).trans (saveSlot_unchanged p.raw written)
  unfold nextEncoding encodingNext
  rw [sameRaw,← p.base_agrees,encodingWrites_unchanged _ _ _ _ _ _ (p.oldShape ▸ p.old_view)]
  rfl

theorem same_word_store (static : F.static = false) (sameWord : p.raw written = value) :
    (p.after.source.world.accounts F.this).storage = (s.2.ex.world.accounts F.this).storage := by
  have sameRaw : p.nextRaw = p.raw :=
    (congrArg (saveSlot p.raw written) sameWord.symm).trans (saveSlot_unchanged p.raw written)
  have live : I.snapshot fixed p.nextRaw = p.base := (congrArg _ sameRaw).trans p.base_agrees.symm
  exact p.toCheckedWrite.same_word_store static sameWord
    ((p.nextShape.trans (congr (congrArg (representedRegistry · false F.this) live) (p.unchanged_encoding sameWord))).trans
      p.oldShape.symm)

def asStatic : RepresentedOwnershipPlan (F := {F with static := true}) I fixed written value s r encoding :=
  ⟨p.withStatic true,p.base,(sourceInventory_represented {F with static := true} I fixed s p.base encoding p.raw
      (I.sourceInventory_roots fixed F s p.base p.baseComputed) (p.oldShape ▸ p.old_view)).trans
      (congrArg some p.base_agrees.symm),p.baseChecked,p.oldShape,p.liveChecked,p.nextShape⟩

theorem static_preserves_three : p.asStatic.step = (((.error (.revert []),s),r),encoding) := p.asStatic.static rfl

theorem endTx_reencode (static : F.static = false) :
    finiteEncode (representedRegistry (I.snapshot fixed p.nextRaw) false F.this (boolEncodingEndTx p.step.2))
      ((companionEndTx p.after).source.world.accounts F.this).storage
      (fun q => (companionEndTx p.after).residual.cells (complementKey false F.this q)) = some p.nextRaw := by
  have persistent : ∀ cs : List (ScalarPath E.layout (E.lay F.this)),
      representedRegistry cs false F.this (boolEncodingEndTx p.step.2) = representedRegistry cs false F.this p.step.2 := by
    intro cs
    apply List.map_congr_left
    intro c _
    rw [boolEncodingEndTx_persistent p.step.2 (ownedByteKey false F.this c) rfl]
  rw [persistent]
  exact p.reencode_current static

/-- Efficient reuse of actual successful provenance, equal to fresh preparation. -/
def following? (static : F.static = false) (q v : Roadmap.Word) :
    Option (RepresentedOwnershipPlan F I fixed q v p.step.1.1.2 p.step.1.2 p.step.2) :=
  GenericFlow.Following.run? (shape := representedShape F I fixed q v _ _ _)
    ⟨fun _ => _,p.refreshed static,p.nextRaw,p.reencode_current static,p.liveChecked⟩

theorem following_fresh (static : F.static = false) (q v : Roadmap.Word) :
    p.following? static q v = prepareRepresentedOwnership? F I fixed q v p.step.1.1.2 p.step.1.2 p.step.2 :=
  GenericFlow.Following.fresh (shape := representedShape F I fixed q v _ _ _) _

theorem prepare_eq : prepareRepresentedOwnership? F I fixed written value s r encoding = some p := by
  obtain ⟨⟨old,raw,encoded,oldChecked,next,nextChecked,op,prepared⟩,base,computed,checked,oldShape,live,nextShape⟩ := p
  change old = _ at oldShape
  change next = representedRegistry (I.snapshot fixed (saveSlot raw written value)) false F.this
    (encodingNext I fixed (saveSlot raw written value) encoding) at nextShape
  subst oldShape
  subst nextShape
  exact ((representedShape F I fixed written value s r encoding).prepare_finish base computed raw encoded checked).trans
    ((representedShape F I fixed written value s r encoding).finish_eq base computed raw encoded checked _ rfl live op prepared)

end RepresentedOwnershipPlan

/-- Finite PREPARATION sequence, not Yul execution. Unsupported preparation
retains the exact successful prefix, including the owned representation journal.
The request list itself is the recursion index; no extra domain/fuel cap. -/
def runRepresentedOwnership? {E Γ} (F : Source.Fr)
    (I : Generic.OwnershipInterface E F.this) (fixed : Roadmap.Evm.Fixed) :
    List (Roadmap.Word × Roadmap.Word) → Source.EMState E Γ → ResidualJournal complementCarrierOwnership → BoolEncodingJournal →
      (Option (Except Source.Halt Unit) × Source.EMState E Γ × ResidualJournal complementCarrierOwnership × BoolEncodingJournal)
  | [],s,r,encoding => (some (.ok ()),s,r,encoding)
  | (q,v)::rest,s,r,encoding => match prepareRepresentedOwnership? F I fixed q v s r encoding with
    | none => (none,s,r,encoding)
    | some p => match p.step.1.1.1 with
      | .error error => (some (.error error),p.step.1.1.2,p.step.1.2,p.step.2)
      | .ok () => runRepresentedOwnership? F I fixed rest p.step.1.1.2 p.step.1.2 p.step.2

theorem runRepresentedOwnership?_unsupported {E Γ} (F : Source.Fr)
    (I : Generic.OwnershipInterface E F.this) (fixed : Roadmap.Evm.Fixed)
    (q v rest) (s : Source.EMState E Γ) (r encoding)
    (missing : prepareRepresentedOwnership? F I fixed q v s r encoding=none) :
    runRepresentedOwnership? F I fixed ((q,v)::rest) s r encoding=(none,s,r,encoding) := by
  rw [runRepresentedOwnership?,missing]

theorem RepresentedOwnershipPlan.batch_nonstatic {E Γ F I fixed written value s r encoding}
    (p : @RepresentedOwnershipPlan E Γ F I fixed written value s r encoding)
    (rest) (static : F.static=false) :
    runRepresentedOwnership? F I fixed ((written,value)::rest) s r encoding=
      runRepresentedOwnership? F I fixed rest p.step.1.1.2 p.step.1.2 p.step.2 := by
  rw [runRepresentedOwnership?,p.prepare_eq]
  have success : p.step.1.1.1=.ok () := congrArg (fun result => result.1.1.1) (p.nonstatic static)
  dsimp only
  rw [success]

theorem RepresentedOwnershipPlan.batch_static {E Γ F I fixed written value s r encoding}
    (p : @RepresentedOwnershipPlan E Γ F I fixed written value s r encoding)
    (rest) (static : F.static=true) :
    runRepresentedOwnership? F I fixed ((written,value)::rest) s r encoding=
      (some (.error (.revert [])),s,r,encoding) := by
  rw [runRepresentedOwnership?,p.prepare_eq]
  dsimp only
  rw [p.static static]

theorem runRepresentedOwnership?_MemOK {E Γ} (F : Source.Fr)
    (I : Generic.OwnershipInterface E F.this) (fixed : Roadmap.Evm.Fixed)
    (requests) (s : Source.EMState E Γ) (r encoding) (H : Source.HeapTy) (ok : Source.MemOK E H s) :
    Source.MemOK E H (runRepresentedOwnership? F I fixed requests s r encoding).2.1 := by
  induction requests generalizing s r encoding with
  | nil => exact ok
  | cons request rest ih =>
    obtain ⟨q,v⟩ := request
    unfold runRepresentedOwnership?
    split
    next absent => exact ok
    next p prepared =>
      split
      next error failed => exact p.MemOK H ok
      next success => exact ih p.step.1.1.2 p.step.1.2 p.step.2 (p.MemOK H ok)

theorem RepresentedOwnershipPlan.batch_late_unsupported {E Γ F I fixed written value s r encoding}
    (p : @RepresentedOwnershipPlan E Γ F I fixed written value s r encoding)
    (q v rest) (static : F.static=false)
    (missing : prepareRepresentedOwnership? F I fixed q v p.step.1.1.2 p.step.1.2 p.step.2=none) :
    runRepresentedOwnership? F I fixed ((written,value)::(q,v)::rest) s r encoding=
      (none,p.step.1.1.2,p.step.1.2,p.step.2) := by
  rw [p.batch_nonstatic _ static]
  exact runRepresentedOwnership?_unsupported F I fixed q v rest p.step.1.1.2 p.step.1.2 p.step.2 missing

end Solidity.Yul.Views
