import Solidity.Typing.CleanTailFlow

/-!
# What `exposesNone` accepts, `exposesNoneFlow` accepts

Where `ctSafe` accepts, no alias is ever stale.
-/

namespace Solidity

variable {C : Contract}

namespace Stale

theorem some?_false {D : List Bool} : some? D = false ↔ ∀ b ∈ D, b = false := by
  simp only [some?, List.any_eq_false, id, Bool.not_eq_true]

theorem some?_cons {a : Bool} {D : List Bool} (ha : a = false) (h : some? D = false) :
    some? (a :: D) = false := by rw [ha]; exact h

theorem headD_clean : {D : List Bool} → some? D = false → D.headD false = false
  | [], _ => rfl
  | _ :: _, h => some?_false.mp h _ List.mem_cons_self

theorem tail_clean {D : List Bool} (h : some? D = false) : some? D.tail = false :=
  some?_false.mpr fun b hb => some?_false.mp h b (List.mem_of_mem_tail hb)

theorem drop_clean {D : List Bool} (n : Nat) (h : some? D = false) : some? (D.drop n) = false :=
  some?_false.mpr fun b hb => some?_false.mp h b (List.mem_of_mem_drop hb)

theorem append_clean {D E : List Bool} (h : some? D = false) (h' : some? E = false) :
    some? (D ++ E) = false :=
  some?_false.mpr fun b hb =>
    (List.mem_append.mp hb).elim (some?_false.mp h b) (some?_false.mp h' b)

theorem take_clean : (n : Nat) → {D : List Bool} → some? D = false → some? (take n D) = false
  | 0, _, _ => rfl
  | n + 1, _, h => some?_cons (headD_clean h) (take_clean n (tail_clean h))

theorem replicate_clean (n : Nat) : some? (List.replicate n false) = false :=
  some?_false.mpr fun _ hb => List.eq_of_mem_replicate hb

theorem join_clean : {D E : List Bool} → some? D = false → some? E = false →
    some? (join D E) = false
  | [], _, _, h' => by simpa only [join] using h'
  | _ :: _, [], h, _ => h
  | _ :: _, _ :: _, h, h' => some?_cons
      (Bool.or_eq_false_iff.mpr ⟨headD_clean h, headD_clean h'⟩)
      (join_clean (tail_clean h) (tail_clean h'))

theorem le_clean : {D : List Bool} → some? D = false → (E : List Bool) → le D E = true
  | [], _, _ => rfl
  | a :: _, h, _ => by
    rw [le, show a = false from headD_clean h]
    exact le_clean (tail_clean h) _

theorem at_clean : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {D : List Bool} → some? D = false →
    at_ i D = false
  | _, _, .here, _, h => headD_clean h
  | _, _, .there i, _, h => at_clean i (tail_clean h)

theorem set_clean : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {D : List Bool} → some? D = false →
    some? (set false i D) = false
  | _, _, .here, _, h => some?_cons rfl (tail_clean h)
  | _, _, .there i, _, h => some?_cons (headD_clean h) (set_clean i (tail_clean h))

theorem all_clean : {Γ : Ctx} → Γ.hasAlias = false → some? (all Γ) = false
  | [], _ => rfl
  | .alias _ :: _, h => nomatch h
  | .val _ :: Γ, h | .mem _ :: Γ, h | .old :: Γ, h | .oldNet :: Γ, h | .kint :: Γ, h =>
    all_clean (Γ := Γ) h

end Stale

mutual

theorem SPath.stale_clean {Γ : Ctx} {D : List Bool} (h : Stale.some? D = false) :
    {T : Ty} → (b : SPath C Γ T) → b.stale D = false
  | _, .alias i => Stale.at_clean i h
  | _, .loc l => l.stale_clean h

theorem Loc.stale_clean {Γ : Ctx} {D : List Bool} (h : Stale.some? D = false) :
    {T : Ty} → (l : Loc C Γ T) → l.stale D = false
  | _, .root _ _ => rfl
  | _, .field b _ _ | _, .index _ b _ => b.stale_clean h

end

theorem OpLoc.stale_clean {Γ : Ctx} {D : List Bool} (h : Stale.some? D = false) {p : PrimTy}
    (l : OpLoc C Γ p) : l.stale D = false := by
  cases l <;> first | rfl | exact SPath.stale_clean h _

theorem Args.stale_clean {Γ : Ctx} {D : List Bool} (h : Stale.some? D = false) :
    {ps : Ctx} → (as : Args C Γ ps) → Stale.some? (as.stale D) = false
  | _, .nil => rfl
  | _, .snocStorage as _ _ e => Stale.some?_cons (e.stale_clean h) (as.stale_clean h)
  | _, .snoc as _ _ _ | _, .snocMemory as _ _ _ => Stale.some?_cons rfl (as.stale_clean h)

theorem CallRet.stale_clean {Γ rs Γ' : Ctx} {D R : List Bool} (h : Stale.some? D = false)
    (hR : Stale.some? R = false) (ret : CallRet Γ rs Γ') : Stale.some? (ret.stale D R) = false := by
  cases ret with
  | none | val => exact h
  | rets => exact Stale.append_clean (Stale.take_clean _ hR) h
  | mem => exact Stale.some?_cons rfl h
  | storage => exact Stale.some?_cons (Stale.headD_clean hR) h

namespace Flow

/-- Accepted with no alias stale after it, and nothing released where `g`. -/
def Fine (g : Bool) (r : Flow) : Prop :=
  ∃ q, r = some q ∧ Stale.some? q.2 = false ∧ (g = true → q.1 = false)

theorem Fine.keep {g : Bool} {D : List Bool} (h : Stale.some? D = false) :
    Fine g (some (false, D)) := ⟨_, rfl, h, fun _ => rfl⟩

theorem Fine.write {g b : Bool} {D : List Bool} (hb : b = false) (h : Stale.some? D = false) :
    Fine g (Flow.write b D) := by subst hb; exact .keep h

theorem Fine.release {o b word : Bool} {Γ : Ctx} {D : List Bool} (hb : b = false)
    (h : Stale.some? D = false) (hw : (word || !(o || Γ.hasAlias)) = true) :
    Fine (o || Γ.hasAlias) (Flow.release b word Γ D) := by
  subst hb
  cases word with
  | true => exact .keep h
  | false =>
    have hg : (o || Γ.hasAlias) = false := by simpa only [Bool.false_or, Bool.not_eq_true'] using hw
    exact ⟨_, rfl, Stale.all_clean (Bool.or_eq_false_iff.mp hg).2, fun h' =>
      nomatch hg.symm.trans h'⟩

theorem Fine.bind {g : Bool} {Γ : Ctx} {R : RefTy} {D : List Bool} {k : Bool → List Bool}
    (h : Stale.some? D = false) (hk : Stale.some? (k false) = false) (r : ARhs C Γ R) :
    Fine g (Flow.bind D k r) := by
  cases r with
  | path p => exact .keep (by rw [p.stale_clean h]; exact hk)
  | push b => exact .write (b.stale_clean h) hk

theorem Fine.whole {o : Bool} {Γ : Ctx} {D : List Bool} {safe : Bool → Bool}
    (h : Stale.some? D = false) (hs : safe o = true) :
    Fine (o || Γ.hasAlias) (Flow.whole Γ D safe) := by
  unfold Flow.whole
  rw [h]
  cases ht : safe true with
  | true => exact .keep rfl
  | false =>
    cases o with
    | true => exact nomatch ht.symm.trans hs
    | false => rw [hs]; exact ⟨_, rfl, rfl, fun h => by
      rw [show Γ.hasAlias = true from h]; rfl⟩

end Flow

open Flow in
mutual

theorem Stmt.flow_of_ctSafe : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → (outer : Bool) →
    {D : List Bool} → s.ctSafe outer = true → Stale.some? D = false →
    Fine (outer || Γ.hasAlias) (s.flow D)
  | _, _, .assign l _, _, _, h, hD | _, _, .delete l, _, _, h, hD
  | _, _, .assignFromMem l _, _, _, h, hD | _, _, .assignNew (.store l) _ _, _, _, h, hD =>
    .release (l.stale_clean hD) hD h
  | _, _, .pop b, _, _, h, hD => .release (b.stale_clean hD) hD h
  | _, _, .rebind i r, _, _, _, hD =>
    .bind (k := (Stale.set · i _)) hD (Stale.set_clean i hD) r
  | _, _, .declStorage _ _ (some r), _, _, _, hD =>
    .bind (k := (· :: _)) hD (Stale.some?_cons rfl hD) r
  | _, _, .declStorage _ _ none, _, _, _, hD => .keep (Stale.some?_cons rfl hD)
  | _, _, .declLocal .., _, _, _, hD | _, _, .declMem .., _, _, _, hD =>
    .keep (Stale.some?_cons rfl hD)
  | _, _, .opAssign _ _ _ l _, _, _, _, hD | _, _, .incDec _ _ l, _, _, _, hD
  | _, _, .assignIncDec _ _ _ l _, _, _, _, hD => .write (l.stale_clean hD) hD
  | _, _, .assignLocalPush _ b, _, _, _, hD | _, _, .pushOpAssign _ _ _ b _, _, _, _, hD
  | _, _, .pushIncDec _ _ b, _, _, _, hD | _, _, .push b _ _, _, _, _, hD =>
    .write (b.stale_clean hD) hD
  | _, _, .assignLocal .., _, _, _, hD | _, _, .transfer .., _, _, _, hD
  | _, _, .send .., _, _, _, hD | _, _, .rebindMem .., _, _, _, hD
  | _, _, .assignMem .., _, _, _, hD | _, _, .deleteMem .., _, _, _, hD
  | _, _, .assignNew (.mem _) _ _, _, _, _, hD | _, _, .require _, _, _, _, hD
  | _, _, .assert _, _, _, _, hD | _, _, .revert, _, _, _, hD
  | _, _, .assumeFalse, _, _, _, hD | _, _, .revertData _, _, _, _, hD => .keep hD
  | _, _, .callReceiver .., _, _, h, hD | _, _, .callReceiverPush .., _, _, h, hD
  | _, _, .tryCall .., _, _, h, hD | _, _, .catchData .., _, _, h, hD => .whole hD h
  | _, _, .callRec .., _, _, h, _ => nomatch h
  | _, _, .ite _ thn els, o, D, h, hD => by
    have h' : (thn.ctSafe o && els.ctSafe o) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨⟨r, D₁⟩, e₁, c₁, g₁⟩ := thn.flow_of_ctSafe o h'.1 hD
    obtain ⟨⟨r', D₂⟩, e₂, c₂, g₂⟩ := els.flow_of_ctSafe o h'.2 hD
    refine ⟨(r || r', _), ?_, Stale.join_clean (Stale.drop_clean thn.ext.depth c₁)
      (Stale.drop_clean els.ext.depth c₂), fun hg => Bool.or_eq_false_iff.mpr ⟨g₁ hg, g₂ hg⟩⟩
    show Flow.either _ _ (thn.flow D) (els.flow D) = _
    rw [e₁, e₂]; rfl
  | Γ, _, .call _ args ret body, o, D, h, hD => by
    obtain ⟨⟨r, D'⟩, e, c, g⟩ := body.flow_of_ctSafe (o || Γ.hasAlias)
      (D := List.replicate _ false ++ args.stale D) h
      (Stale.append_clean (Stale.replicate_clean _) (args.stale_clean hD))
    refine ⟨(r, ret.stale (if r then Stale.all Γ else D) (D'.drop body.ext.depth)), ?_,
      ret.stale_clean ?_ (Stale.drop_clean _ c), fun hg => g (by rw [hg]; rfl)⟩
    · show Flow.call D ret _ (body.flow _) = _
      rw [e]; rfl
    · cases r with
      | false => exact hD
      | true =>
        cases ha : Γ.hasAlias with
        | false => exact Stale.all_clean ha
        | true => exact nomatch g (by rw [ha, Bool.or_true]; rfl)
  | Γ, _, .loop _ _ body, o, D, h, hD => by
    obtain ⟨⟨r, D'⟩, e, c, g⟩ := body.flow_of_ctSafe o h hD
    refine ⟨(r, D), ?_, hD, g⟩
    show Flow.loop _ body.flow (Γ.length + 1) D = _
    unfold Flow.loop
    rw [e]
    simp only [Stale.le_clean (Stale.drop_clean _ c), if_true]
  | _, _, .block body, o, D, h, hD => by
    obtain ⟨⟨r, D'⟩, e, c, g⟩ := body.flow_of_ctSafe o h hD
    refine ⟨(r, D'.drop body.ext.depth), ?_, Stale.drop_clean _ c, g⟩
    show Flow.drop _ (body.flow D) = _
    rw [e]; rfl

theorem Prog.flow_of_ctSafe : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → (outer : Bool) →
    {D : List Bool} → P.ctSafe outer = true → Stale.some? D = false →
    Fine (outer || Γ.hasAlias) (P.flow D)
  | _, _, .nil, _, _, _, hD => .keep hD
  | _, _, .cons s P, o, D, h, hD => by
    have h' : (s.ctSafe o && P.ctSafe o) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨⟨r, D₁⟩, e₁, c₁, g₁⟩ := s.flow_of_ctSafe o h'.1 hD
    obtain ⟨⟨r', D₂⟩, e₂, c₂, g₂⟩ := P.flow_of_ctSafe o h'.2 c₁
    refine ⟨(r || r', D₂), ?_, c₂, fun hg => ?_⟩
    · show Flow.seq (s.flow D) P.flow = _
      rw [e₁]; simp only [Flow.seq, e₂]
    · rw [show r = false from g₁ hg, Bool.false_or]
      exact g₂ ((Bool.or_eq_true_iff.mp hg).elim (fun h => by rw [h]; rfl)
        fun h => by rw [Ext.hasAlias s.ext h, Bool.or_true])

end

/-- What the flow-insensitive check accepts, this one does. -/
theorem Prog.exposesNoneFlow_of_exposesNone {Γ Γ' : Ctx} (P : Prog C Γ Γ')
    (h : P.exposesNone = true) : P.exposesNoneFlow = true :=
  let ⟨_, e, _⟩ := P.flow_of_ctSafe false (D := []) h rfl
  Option.isSome_iff_exists.mpr ⟨_, e⟩

end Solidity
