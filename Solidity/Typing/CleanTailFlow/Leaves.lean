import Solidity.Typing.CleanTailFlow.Steps

/-!
# The leaves of the flow-sensitive clean-tail check

A statement without a body keeps `FInv` along its flow (`FlowOK`), by the
storage lemmas of `Typing/CleanTailRun.lean`.
-/

namespace Solidity

variable {C : Contract}

section Leaves

variable {Γ : Ctx} {D : List Bool}

/-! ### Releases -/

theorem flow_assign {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) :
    FlowOK D (TRun.assign l r) (.release (l.stale D) T.isPrimitive Γ D) := by
  refine .release fun hb σ o hσ h => ?_
  obtain ⟨sv, hsv, h⟩ := tbind_ok_inv h
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  have hs := Storage.write_ct hσ.1 (Src.valueT_ct hσ.1 r hsv)
    (Loc.resolveT_liveBut hσ.2 l hb href) (TRes.ofOpt_ok hst)
  refine ⟨hs, fun hT => hσ.grow hs ?_⟩
  cases T with
  | prim => exact Storage.write_prim_grows (TRes.ofOpt_ok hst)
  | ref => exact nomatch hT

theorem flow_delete {T : Ty} (l : Loc C Γ T) :
    FlowOK D (TRun.delete l) (.release (l.stale D) T.isPrimitive Γ D) := by
  refine .release fun hb σ o hσ h => ?_
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  have hs := Storage.delete_ct hσ.1 (Loc.resolveT_liveBut hσ.2 l hb href) (TRes.ofOpt_ok hst)
  refine ⟨hs, fun hT => hσ.grow hs ?_⟩
  cases T with
  | prim => exact Storage.delete_prim_grows (TRes.ofOpt_ok hst)
  | ref => exact nomatch hT

theorem flow_pop {E : Ty} (b : SPath C Γ (.array E)) :
    FlowOK D (TRun.pop b) (.release (b.stale D) E.isPrimitive Γ D) := by
  refine .release fun hb σ o hσ h => ?_
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  have hs := Storage.pop_ct hσ.1 (SPath.resolveT_liveBut hσ.2 b hb href) id (TRes.ofOpt_ok hst)
  refine ⟨hs, fun hE => hσ.grow hs ?_⟩
  cases E with
  | prim => exact Storage.pop_words_grows (TRes.ofOpt_ok hst)
  | ref => exact nomatch hE

theorem flow_assignFromMem {R : RefTy} (l : Loc C Γ (.ref R)) (p : MPath C Γ (.ref R)) :
    FlowOK D (TRun.assignFromMem l p) (.release (l.stale D) false Γ D) := by
  refine .release fun hb σ o hσ h => ⟨?_, nofun⟩
  obtain ⟨m, _, h⟩ := tbind_ok_inv h
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  exact Storage.write_ct hσ.1 (SVal.plain_ct (MVal.copyMToSt_plain σ.heap m))
    (Loc.resolveT_liveBut hσ.2 l hb href) (TRes.ofOpt_ok hst)

theorem flow_assignNew_store {R : RefTy} (l : Loc C Γ (.ref R)) (n : Simple C Γ .uint)
    (hn : R.newArrOk = true) :
    FlowOK D (TRun.assignNew (.store l) n hn) (.release (l.stale D) false Γ D) := by
  refine .release fun hb σ o hσ h => ⟨?_, nofun⟩
  have hg : FInv D
      (σ.copyStToMG (newArrT R (n.evalT σ) hn) (RefTy.mapFree_of_newArrOk hn)).st := hσ.adopt _
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  exact Storage.write_ct hg.1 (SVal.plain_ct (MVal.copyMToSt_plain _ _))
    (Loc.resolveT_liveBut hg.2 l hb href) (TRes.ofOpt_ok hst)

/-! ### Writes that release nothing -/

theorem opStoreT_flow {σ : State C Γ} (hσ : FInv D σ) (op : BinOp) {p : PrimTy}
    {r : SRef C (.prim p)} (hl : σ.storage.LiveAll r) (v : p.Denote) {o : Out C σ.H Γ}
    (h : opStoreT σ op r v = .ok o) :
    FInv D o.st ∧ σ.storage.Grows o.st.storage := by
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  exact hσ.save hl hst

theorem bumpStoreT_flow {σ : State C Γ} (hσ : FInv D σ) (op : IncDec) {p : PrimTy}
    {r : SRef C (.prim p)} (hl : σ.storage.LiveAll r) {o : Out C σ.H Γ} {w : p.Denote}
    (h : bumpStoreT σ op r = .ok (o, w)) :
    FInv D o.st ∧ σ.storage.Grows o.st.storage := by
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hst, h⟩ := tbind_ok_inv h
  cases h
  exact hσ.save hl hst

theorem OpLoc.storeT_flow {σ : State C Γ} (hσ : FInv D σ) (op : BinOp) {p : PrimTy}
    (l : OpLoc C Γ p) (hb : l.stale D = false) (v : p.Denote) {o : Out C σ.H Γ}
    (h : l.storeT σ op v = .ok o) : FInv D o.st ∧ σ.storage.Grows o.st.storage := by
  cases l with
  | «local» i =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ.setLocal i trivial, Storage.Grows.refl _⟩
  | root r hr => exact opStoreT_flow hσ op (r := SRef.ofRoot r hr) (SVal.liveAll_nil _) v h
  | field b f hf =>
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    exact opStoreT_flow hσ op (Loc.resolveT_liveBut hσ.2 (.field b f hf) hb href) v h
  | index it b i =>
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    exact opStoreT_flow hσ op (Loc.resolveT_liveBut hσ.2 (.index it b (.simple i)) hb href) v h
  | mfield | mindex =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ, Storage.Grows.refl _⟩

theorem OpLoc.bumpT_flow {σ : State C Γ} (hσ : FInv D σ) (op : IncDec) {p : PrimTy}
    (l : OpLoc C Γ p) (hb : l.stale D = false) {o : Out C σ.H Γ} {w : p.Denote}
    (h : l.bumpT σ op = .ok (o, w)) : FInv D o.st ∧ σ.storage.Grows o.st.storage := by
  cases l with
  | «local» i =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ.setLocal i trivial, Storage.Grows.refl _⟩
  | root r hr => exact bumpStoreT_flow hσ op (r := SRef.ofRoot r hr) (SVal.liveAll_nil _) h
  | field b f hf =>
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    exact bumpStoreT_flow hσ op (Loc.resolveT_liveBut hσ.2 (.field b f hf) hb href) h
  | index it b i =>
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    exact bumpStoreT_flow hσ op (Loc.resolveT_liveBut hσ.2 (.index it b (.simple i)) hb href) h
  | mfield | mindex =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ, Storage.Grows.refl _⟩

theorem flow_opAssign {p : PrimTy} (op : BinOp) (l : OpLoc C Γ p) (r : Val C Γ p) :
    FlowOK D (TRun.opAssign op l r) (.write (l.stale D) D) := .write fun hb σ o hσ h => by
  obtain ⟨v, _, h⟩ := tbind_ok_inv h
  have := l.storeT_flow hσ op hb v h
  exact ⟨this.1, fun _ => this.2⟩

theorem flow_incDec {p : PrimTy} (op : IncDec) (l : OpLoc C Γ p) :
    FlowOK D (TRun.incDec op l) (.write (l.stale D) D) := .write fun hb σ o hσ h => by
  obtain ⟨⟨o', w⟩, hw, h⟩ := tbind_ok_inv h
  cases h
  have := l.bumpT_flow hσ op hb hw
  exact ⟨this.1, fun _ => this.2⟩

theorem flow_assignIncDec {p : PrimTy} (i : Idx Γ (.val p)) (op : IncDec) (l : OpLoc C Γ p) :
    FlowOK D (TRun.assignIncDec i op l) (.write (l.stale D) D) := .write fun hb σ o hσ h => by
  obtain ⟨⟨o', w⟩, hw, h⟩ := tbind_ok_inv h
  cases h
  have := l.bumpT_flow hσ op hb hw
  exact ⟨this.1.setLocal i trivial, fun _ => this.2⟩

theorem goes_push {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E))
    (hb : b.stale D = false) : Goes D (false, D) (TRun.push b v) := by
  intro σ o hσ h
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  obtain ⟨x, hx, h⟩ : ∃ x : Option (SVal E), (∀ x0, x = some x0 → x0.All cleanTailH) ∧
      (if σ.storage.full ref then Except.error THalt.exhausted else do
        let st ← TRes.ofOpt (σ.storage.push ref fun slot => some (x.getD slot))
        pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ)) = .ok o := by
    cases v with
    | none => exact ⟨none, nofun, h⟩
    | some r =>
      obtain ⟨sv, hsv, h⟩ := tbind_ok_inv h
      exact ⟨some sv.strip, fun x0 e => by
        cases e; exact SVal.strip_all cleanTailH_stripOK (Src.valueT_ct hσ.1 r hsv), h⟩
  split at h
  · exact nomatch h
  · obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    have hst := TRes.ofOpt_ok hst
    have := hσ.grow (Storage.push_ct hσ.1 (SPath.resolveT_liveBut hσ.2 b hb href)
      (fun s y hs hy => by
        cases hy
        cases x with
        | none => exact hs
        | some x0 => exact hx x0 rfl) hst) (Storage.push_grows hst)
    exact ⟨this.1, fun _ => this.2⟩

theorem flow_assignLocalPush {p : PrimTy} (i : Idx Γ (.val p)) (b : SPath C Γ (.array (.prim p))) :
    FlowOK D (TRun.assignLocalPush i b) (.write (b.stale D) D) := .write fun hb σ o hσ h => by
  obtain ⟨o', ho', h⟩ := tbind_ok_inv h
  cases h
  have := goes_push b none hb σ o' hσ ho'
  exact ⟨this.1.setLocal i trivial, this.2⟩

/-- The slot `b.push()` appends is live, in a storage that has only grown. -/
theorem FInv.pushPlace {σ : State C Γ} (hσ : FInv D σ) {E : Ty} {b : SPath C Γ (.array E)}
    (hb : b.stale D = false) {ref : SRef C (.array E)} (href : b.resolveT σ = .ok ref)
    {st : Storage C} {k : PrimTy.uint.Denote} (hs : σ.storage.pushPlace ref = some (st, k)) :
    FInv D (σ.withStorage st) ∧ σ.storage.Grows st ∧ st.LiveAll (ref.index (.arr .dyn) k) :=
  have hl := SPath.resolveT_liveBut hσ.2 b hb href
  have h := hσ.grow (Storage.pushPlace_ct hσ.1 hl hs) (Storage.pushPlace_grows hs)
  ⟨h.1, h.2, Storage.pushPlace_liveAll hl hs⟩

theorem flow_pushOpAssign {p : PrimTy} (op : BinOp) (b : SPath C Γ (.array (.prim p)))
    (r : Val C Γ p) : FlowOK D (TRun.pushOpAssign op b r) (.write (b.stale D) D) :=
  .write fun hb σ o hσ h => by
    obtain ⟨v, _, h⟩ := tbind_ok_inv h
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    split at h
    · cases h
    · obtain ⟨⟨st, k⟩, hs, h⟩ := tbind_ok_inv h
      obtain ⟨h1, hg, hl⟩ := hσ.pushPlace hb href (TRes.ofOpt_ok hs)
      have := opStoreT_flow h1 op hl v h
      exact ⟨this.1, fun _ => Storage.Grows.trans hg this.2⟩

theorem flow_pushIncDec {p : PrimTy} (op : IncDec) (b : SPath C Γ (.array (.prim p))) :
    FlowOK D (TRun.pushIncDec op b) (.write (b.stale D) D) := .write fun hb σ o hσ h => by
  obtain ⟨ref, href, h⟩ := tbind_ok_inv h
  split at h
  · cases h
  · obtain ⟨⟨st, k⟩, hs, h⟩ := tbind_ok_inv h
    obtain ⟨⟨o', w⟩, hw, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨h1, hg, hl⟩ := hσ.pushPlace hb href (TRes.ofOpt_ok hs)
    have := bumpStoreT_flow h1 op hl hw
    exact ⟨this.1, fun _ => Storage.Grows.trans hg this.2⟩

/-! ### Binding an alias -/

theorem FlowOK.bind {Γ' : Ctx} {R : RefTy} {k : Bool → List Bool} {t : TStep C Γ Γ'}
    (r : ARhs C Γ R)
    (h : ∀ (b : Bool) (σ : State C Γ) (o : Out C σ.H Γ') (st : Storage C) (ref : SRef C (.ref R)),
      FInv D (σ.withStorage st) → r.evalT σ = .ok (st, ref) → (b = false → st.LiveAll ref) →
      t σ = .ok o → FInv (k b) o.st ∧ o.st.storage = st)
    (ht : ∀ (σ : State C Γ) (o : Out C σ.H Γ'), t σ = .ok o → ∃ q, r.evalT σ = .ok q) :
    FlowOK D t (.bind D k r) := by
  cases r with
  | path p =>
    refine .keep fun σ o hσ ho => ?_
    obtain ⟨⟨st, ref⟩, he⟩ := ht σ o ho
    have he' := he
    obtain ⟨r0, h0, he'⟩ := tbind_ok_inv he'
    cases he'
    have := h (p.stale D) σ o _ _ hσ he (fun hp => SPath.resolveT_liveBut hσ.2 p hp h0) ho
    exact ⟨this.1, fun _ => this.2 ▸ Storage.Grows.refl _⟩
  | push b hd =>
    refine .write fun hb σ o hσ ho => ?_
    obtain ⟨⟨st, ref⟩, he⟩ := ht σ o ho
    have he' := he
    obtain ⟨r0, h0, he'⟩ := tbind_ok_inv he'
    split at he'
    · exact nomatch he'
    · obtain ⟨⟨st', k'⟩, hst, he'⟩ := tbind_ok_inv he'
      cases he'
      obtain ⟨h1, hg, hl⟩ := hσ.pushPlace hb h0 (TRes.ofOpt_ok hst)
      have := h false σ o _ _ h1 he (fun _ => hl) ho
      exact ⟨this.1, fun _ => this.2 ▸ hg⟩

theorem flow_rebind {R : RefTy} (i : Idx Γ (.alias R)) (r : ARhs C Γ R) :
    FlowOK D (TRun.rebind i r) (.bind D (Stale.set · i D) r) := by
  refine .bind r (fun b σ o st ref h1 he hl h => ?_) fun σ o h =>
    let ⟨q, hq, _⟩ := tbind_ok_inv h; ⟨q, hq⟩
  unfold TRun.rebind at h
  rw [he] at h
  cases h
  exact ⟨⟨h1.1, h1.2.set i fun hb r' hr' => by cases hr'; exact hl hb⟩, rfl⟩

theorem flow_declStorage {R : RefTy} (r : ARhs C Γ R) :
    FlowOK D (TRun.declStorage R (some r)) (.bind D (· :: D) r) := by
  refine .bind r (fun b σ o st ref h1 he hl h => ?_) fun σ o h =>
    let ⟨q, hq, _⟩ := tbind_ok_inv h; ⟨q, hq⟩
  unfold TRun.declStorage at h
  dsimp only at h
  rw [he] at h
  cases h
  exact ⟨⟨h1.1, fun hb r' hr' => by cases hr'; exact hl hb, h1.2⟩, rfl⟩

/-! ### Locals and memory: storage and aliases as they were -/

theorem goes_assignLocal {p : PrimTy} (i : Idx Γ (.val p)) (r : Val C Γ p) :
    Goes D (false, D) (TRun.assignLocal i r) := fun σ o hσ h => by
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨hσ.setLocal i trivial, fun _ => Storage.Grows.refl _⟩

theorem goes_declLocal (p : PrimTy) (init : Option (Val C Γ p)) :
    Goes D (false, false :: D) (TRun.declLocal p init) := fun σ o hσ h => by
  cases init with
  | none => cases h; exact ⟨hσ.push trivial, fun _ => Storage.Grows.refl _⟩
  | some =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ.push trivial, fun _ => Storage.Grows.refl _⟩

theorem goes_transfer (r a : Val C Γ .uint) : Goes D (false, D) (TRun.transfer r a) :=
  fun σ o hσ h => by
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨hσ, fun _ => Storage.Grows.refl _⟩
    · cases h

theorem goes_send (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) :
    Goes D (false, D) (TRun.send pv r a) := fun σ o hσ h => by
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨hσ.setLocal pv trivial, fun _ => Storage.Grows.refl _⟩

theorem MRhs.evalT_flow {σ : State C Γ} (hσ : FInv D σ) {R : RefTy} (r : MRhs C Γ R)
    {g : Grew C Γ σ.H (HRef · R)} (h : r.evalT σ = .ok g) :
    FInv D g.st ∧ g.st.storage = σ.storage := by
  cases r with
  | alias =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ, rfl⟩
  | copy =>
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ.adopt _, rfl⟩
  | newArr => cases h; exact ⟨hσ.adopt _, rfl⟩

theorem goes_declMem (R : RefTy) (init : Option (MRhs C Γ R)) (hm : (Ty.ref R).mapFree = true) :
    Goes D (false, false :: D) (TRun.declMem R init hm) := fun σ o hσ h => by
  cases init with
  | none => cases h; exact ⟨(hσ.adopt _).push trivial, fun _ => Storage.Grows.refl _⟩
  | some r =>
    obtain ⟨g, hg, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨h1, h2⟩ := MRhs.evalT_flow hσ r hg
    exact ⟨h1.push trivial, fun _ => (h2 ▸ Storage.Grows.refl _ : σ.storage.Grows g.st.storage)⟩

theorem goes_rebindMem {R : RefTy} (i : Idx Γ (.mem R)) (r : MRhs C Γ R) :
    Goes D (false, D) (TRun.rebindMem i r) := fun σ o hσ h => by
  obtain ⟨g, hg, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨h1, h2⟩ := MRhs.evalT_flow hσ r hg
  exact ⟨h1.setLocal i trivial, fun _ => (h2 ▸ Storage.Grows.refl _ : σ.storage.Grows g.st.storage)⟩

theorem goes_assignMem {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) :
    Goes D (false, D) (TRun.assignMem l r) := fun σ o hσ h => by
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨hσ, fun _ => Storage.Grows.refl _⟩

theorem goes_deleteMem {T : Ty} (p : MPath C Γ T) : Goes D (false, D) (TRun.deleteMem p) :=
  fun σ o hσ h => by
    cases p with
    | var i _ => cases h; exact ⟨(hσ.adopt _).setLocal i trivial, fun _ => Storage.Grows.refl _⟩
    | loc l =>
      obtain ⟨a, _, h⟩ := tbind_ok_inv h
      revert h
      generalize l.mapFree = hm
      intro h
      cases T with
      | prim =>
        obtain ⟨_, _, h⟩ := tbind_ok_inv h
        cases h
        exact ⟨hσ, fun _ => Storage.Grows.refl _⟩
      | ref R =>
        simp only [TRun.clearT] at h
        split at h
        · cases h; exact ⟨hσ.adopt _, fun _ => Storage.Grows.refl _⟩
        · exact nomatch h

theorem goes_assignNew_mem {R : RefTy} (l : MLoc C Γ (.ref R)) (n : Simple C Γ .uint)
    (hn : R.newArrOk = true) : Goes D (false, D) (TRun.assignNew (.mem l) n hn) :=
  fun σ o hσ h => by
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨hσ.adopt _, fun _ => Storage.Grows.refl _⟩

theorem goes_check {c : Val C Γ .bool} {e : THalt} {t : TStep C Γ Γ}
    (ht : ∀ σ, t σ = (do
      if (show Bool from ← c.evalT σ) then pure ⟨σ, List.prefix_refl _⟩ else .error e)) :
    Goes D (false, D) t := .same fun σ o h => by
  rw [ht] at h
  obtain ⟨v, _, h⟩ := tbind_ok_inv h
  split at h
  · cases h; rfl
  · cases h

end Leaves

end Solidity
