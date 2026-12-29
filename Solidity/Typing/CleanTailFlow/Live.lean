import Solidity.Typing.CleanTailFlow.Accepts

/-!
# The invariant of the flow-sensitive clean-tail check

`CTInv` (`Typing/CleanTailRun.lean`) asks every alias to be live.  `FInv` asks
it of the aliases outside the stale set (`LiveBut`).
-/

namespace Solidity

variable {C : Contract}

/-! ## Aliases live but for a stale set -/

def LiveBut (st : Storage C) {H : HTy} : {Γ : Ctx} → List Bool → TEnv C H Γ → Prop
  | [], _, _ => True
  | t :: _, D, e => (D.headD false = false → aliasLive st t e.1) ∧ LiveBut st D.tail e.2

namespace LiveBut

variable {st : Storage C} {H : HTy}

theorem of_all : {Γ : Ctx} → {e : TEnv C H Γ} → (D : List Bool) → TEnv.All (aliasLive st) e →
    LiveBut st D e
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨fun _ => h.1, of_all _ h.2⟩

theorem all : {Γ : Ctx} → {e : TEnv C H Γ} → {D : List Bool} → Stale.some? D = false →
    LiveBut st D e → TEnv.All (aliasLive st) e
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, hD, h => ⟨h.1 (Stale.headD_clean hD), all (Stale.tail_clean hD) h.2⟩

/-- Nothing is asked of an environment whose aliases are all stale. -/
theorem stale_all : {Γ : Ctx} → (e : TEnv C H Γ) → LiveBut st (Stale.all Γ) e
  | [], _ => trivial
  | .alias _ :: _, e => ⟨nofun, stale_all e.2⟩
  | .val _ :: _, e | .mem _ :: _, e | .old :: _, e | .oldNet :: _, e | .kint :: _, e =>
    ⟨fun _ => trivial, stale_all e.2⟩

theorem grows {st' : Storage C} (hg : st.Grows st') : {Γ : Ctx} → {e : TEnv C H Γ} →
    {D : List Bool} → LiveBut st D e → LiveBut st' D e
  | [], _, _, _ => trivial
  | t :: _, _, _, h => ⟨fun hd => aliasLive_grows hg t _ (h.1 hd), grows hg h.2⟩

theorem wk {H' : HTy} (x : H <+: H') : {Γ : Ctx} → {e : TEnv C H Γ} → {D : List Bool} →
    LiveBut st D e → LiveBut st D (TEnv.wk x Γ e)
  | [], _, _, _ => trivial
  | t :: _, _, _, h => ⟨fun hd => aliasLive_wk x t _ (h.1 hd), wk x h.2⟩

theorem le : {Γ : Ctx} → {e : TEnv C H Γ} → {D E : List Bool} → Stale.le D E = true →
    LiveBut st D e → LiveBut st E e
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, [], _, _, h => ⟨fun _ => h.1 rfl, le (D := []) rfl h.2⟩
  | _ :: _, _, a :: D, E, hl, h => by
    rw [Stale.le, Bool.and_eq_true] at hl
    refine ⟨fun hE => h.1 ?_, le hl.2 h.2⟩
    have := hl.1
    rw [hE, Bool.or_false, Bool.not_eq_true'] at this
    exact this

theorem join_left : {Γ : Ctx} → {e : TEnv C H Γ} → {D : List Bool} → (E : List Bool) →
    LiveBut st D e → LiveBut st (Stale.join D E) e
  | [], _, _, _, _ => trivial
  | _ :: _, _, [], _, h => le (D := []) rfl h
  | _ :: _, _, _ :: _, [], h => h
  | _ :: _, _, _ :: _, _ :: _, h =>
    ⟨fun hd => h.1 (Bool.or_eq_false_iff.mp hd).1, join_left _ h.2⟩

theorem join_right : {Γ : Ctx} → {e : TEnv C H Γ} → (D : List Bool) → {E : List Bool} →
    LiveBut st E e → LiveBut st (Stale.join D E) e
  | [], _, _, _, _ => trivial
  | _ :: _, _, [], _, h => by rw [Stale.join]; exact h
  | _ :: _, _, _ :: _, [], h => le (D := []) rfl h
  | _ :: _, _, _ :: _, _ :: _, h =>
    ⟨fun hd => h.1 (Bool.or_eq_false_iff.mp hd).2, join_right _ h.2⟩

theorem get : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {e : TEnv C H Γ} → {D : List Bool} →
    LiveBut st D e → Stale.at_ i D = false → aliasLive st t (TEnv.get i e)
  | _, _, .here, _, _, h, hi => h.1 hi
  | _, _, .there i, _, _, h, hi => get i h.2 hi

theorem set {b : Bool} : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {e : TEnv C H Γ} →
    {D : List Bool} → {v : t.TDenote C H} → LiveBut st D e → (b = false → aliasLive st t v) →
    LiveBut st (Stale.set b i D) (TEnv.set i v e)
  | _, _, .here, _, _, _, h, hv => ⟨hv, h.2⟩
  | _, _, .there i, _, _, _, h, hv => ⟨h.1, set i h.2 hv⟩

theorem put : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {e : TEnv C H Γ} → {D : List Bool} →
    {v : t.TDenote C H} → LiveBut st D e → aliasLive st t v → LiveBut st D (TEnv.set i v e)
  | _, _, .here, _, _, _, h, hv => ⟨fun _ => hv, h.2⟩
  | _, _, .there i, _, _, _, h, hv => ⟨h.1, put i h.2 hv⟩

theorem drop {Γ : Ctx} : {Δ : Ctx} → (x : Ext Γ Δ) → {e : TEnv C H Δ} → {D : List Bool} →
    LiveBut st D e → LiveBut st (D.drop x.depth) (TEnv.drop x e)
  | _, .refl, _, _, h => h
  | _, .push x, _, D, h => by
    have := drop x h.2
    rw [List.drop_tail] at this
    exact this

theorem append {Γ : Ctx} : (ρ : Ctx) → {r : TEnv C H ρ} → {e : TEnv C H Γ} → {R D : List Bool} →
    LiveBut st R r → LiveBut st D e →
    LiveBut st (Stale.take ρ.length R ++ D) (TEnv.append ρ r e)
  | [], _, _, _, _, _, he => he
  | _ :: ρ, _, _, _, _, hr, he => ⟨hr.1, append ρ hr.2 he⟩

theorem take {Γ : Ctx} : (ρ : Ctx) → {e : TEnv C H (ρ ++ Γ)} → {D : List Bool} →
    LiveBut st D e → LiveBut st D (TEnv.take ρ e)
  | [], _, _, _ => trivial
  | _ :: ρ, _, _, h => ⟨h.1, take ρ h.2⟩

theorem leave {Γ rs Γ' : Ctx} (ret : CallRet Γ rs Γ') {e : TEnv C H Γ} {r : TEnv C H rs}
    {D R : List Bool} (he : LiveBut st D e) (hr : LiveBut st R r) :
    LiveBut st (ret.stale D R) (ret.leaveT e r) := by
  cases ret with
  | none => exact he
  | val _ _ res =>
    cases res with
    | none => exact he
    | some i => exact he.put i trivial
  | rets => exact append _ hr he
  | mem => exact ⟨fun _ => trivial, he⟩
  | storage => exact ⟨hr.1, he⟩

theorem enterRets {ps : Ctx} {D : List Bool} : {ρ : Ctx} → (bs : RetBinders ρ) →
    (τ : State C ps) → LiveBut st D τ.env →
    LiveBut st (List.replicate ρ.length false ++ D) (bs.enterT τ).st.env
  | _, .nil, _, h => h
  | _, .snoc bs _ _, τ, h => ⟨fun _ => trivial, enterRets bs τ h⟩
  | _, .snocMem bs _ _ _ _, τ, h => ⟨fun _ => trivial, (enterRets bs τ h).wk _⟩

theorem enter {Γ rs Γ' ps : Ctx} {D : List Bool} (ret : CallRet Γ rs Γ') (τ : State C ps)
    (h : LiveBut st D τ.env) :
    LiveBut st (List.replicate rs.length false ++ D) (ret.enterT τ).st.env := by
  cases ret with
  | none => exact h
  | val => exact ⟨fun _ => trivial, h⟩
  | rets bs => exact enterRets bs τ h
  | mem => exact ⟨fun _ => trivial, h.wk _⟩
  | storage => exact ⟨fun _ _ h => (nomatch h), h⟩

end LiveBut

/-! ## Paths whose base is not stale -/

section Resolve

variable {Γ : Ctx} {σ : State C Γ} {D : List Bool}

mutual

/-- `Loc.resolveT_liveAll`, asking only the path's own base to be live. -/
theorem Loc.resolveT_liveBut (he : LiveBut σ.storage D σ.env) : {T : Ty} → (l : Loc C Γ T) →
    l.stale D = false →
    ∀ {r : SRef C T}, l.resolveT σ = .ok r → σ.storage.LiveAll r
  | _, .root _ _, _, r, h => by cases h; exact SVal.liveAll_nil _
  | _, .field b f hf, hb, r, h => by
    obtain ⟨r0, h0, h⟩ := tbind_ok_inv h
    cases h
    refine SVal.liveAll_append _ _ (.field hf .nil) (SPath.resolveT_liveBut he b hb h0)
      fun y _ => ?_
    cases y with
    | struct fs => simp only [SVal.LiveAll]
  | _, .index it b i, hb, r, h => by
    obtain ⟨r0, h0, h⟩ := tbind_ok_inv h
    obtain ⟨k, _, h⟩ := tbind_ok_inv h
    obtain ⟨u, hck, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨y0, hy0, hin⟩ := Storage.checkIndex_some (TRes.ofOpt_ok hck)
    refine SVal.liveAll_append _ _ (Path.index it k) (SPath.resolveT_liveBut he b hb h0)
      fun y hy => ?_
    rw [← SVal.find_eq_findM] at hy
    cases Option.some.inj (hy.symm.trans hy0)
    cases it with
    | map =>
      rw [Path.index_map]
      cases y0 with
      | map m d => simp only [SVal.LiveAll]; split <;> trivial
    | arr a =>
      cases a with
      | dyn =>
        rw [Path.index_dyn]
        cases y0 with
        | array e sh hn =>
          change (if (k : PrimTy.uint.Denote).1.toNat < _ then some () else none) = _ at hin
          split at hin
          · rename_i hb
            simp only [SVal.LiveAll]
            exact ⟨hb, fun _ _ => trivial⟩
          · exact nomatch hin
      | fixed =>
        rw [Path.index_fixed]
        cases y0 with
        | fixed e => simp only [SVal.LiveAll]; exact fun _ _ => trivial

theorem SPath.resolveT_liveBut (he : LiveBut σ.storage D σ.env) : {T : Ty} → (b : SPath C Γ T) →
    b.stale D = false →
    ∀ {r : SRef C T}, b.resolveT σ = .ok r → σ.storage.LiveAll r
  | _, .alias i, hb, r, h => by
    simp only [SPath.resolveT] at h
    split at h
    · rename_i r' hr'
      cases h
      exact he.get i hb _ hr'
    · exact nomatch h
  | _, .loc l, hl, _, h => Loc.resolveT_liveBut he l hl h

end

theorem Args.evalT_liveBut (he : LiveBut σ.storage D σ.env) : {ps : Ctx} →
    (as : Args C Γ ps) → {a : TEnv C σ.H ps} →
    as.evalT σ = .ok a → LiveBut σ.storage (as.stale D) a
  | _, .nil, _, _ => trivial
  | _, .snoc as _ _ _, a, h | _, .snocMemory as _ _ _, a, h => by
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨fun _ => trivial, Args.evalT_liveBut he as hr⟩
  | _, .snocStorage as _ _ e, a, h => by
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    obtain ⟨v, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨fun hb r' hr' => by cases hr'; exact SPath.resolveT_liveBut he e hb hv,
      Args.evalT_liveBut he as hr⟩

end Resolve

/-! ## The invariant -/

/-- Clean storage, and every alias outside `D` live in it. -/
def FInv {Γ : Ctx} (D : List Bool) (σ : State C Γ) : Prop :=
  σ.storage.All cleanTailH ∧ LiveBut σ.storage D σ.env

/-- What an accepted flow `q` says of a step from `D`. -/
def Goes {Γ Γ' : Ctx} (D : List Bool) (q : Bool × List Bool) (t : TStep C Γ Γ') : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Γ'), FInv D σ → t σ = .ok o →
    FInv q.2 o.st ∧ (q.1 = false → σ.storage.Grows o.st.storage)

namespace FInv

variable {Γ : Ctx} {D : List Bool}

theorem grow {σ : State C Γ} (h : FInv D σ) {st : Storage C} (hs : st.All cleanTailH)
    (hg : σ.storage.Grows st) :
    FInv D (σ.withStorage st) ∧ σ.storage.Grows (σ.withStorage st).storage :=
  ⟨⟨hs, h.2.grows hg⟩, hg⟩

theorem setLocal {σ : State C Γ} (h : FInv D σ) {t : LTy} (i : Idx Γ t) {v : t.TDenote C σ.H}
    (hv : aliasLive σ.storage t v) : FInv D (σ.setLocal i v) := ⟨h.1, h.2.put i hv⟩

theorem adopt {σ : State C Γ} {α : HTy → Type} (h : FInv D σ) (g : Grown σ.H α) :
    FInv D (σ.adopt g).1 := ⟨h.1, h.2.wk g.ext⟩

theorem push {σ : State C Γ} (h : FInv D σ) {t : LTy} {v : t.TDenote C σ.H}
    (hv : aliasLive σ.storage t v) : FInv (false :: D) (σ.push v) := ⟨h.1, fun _ => hv, h.2⟩

theorem save {σ : State C Γ} (h : FInv D σ) {p : PrimTy} {r : SRef C (.prim p)}
    {v : p.Denote} {st : Storage C} (hl : σ.storage.LiveAll r)
    (hst : TRes.ofOpt (σ.storage.save r (.prim v)) = .ok st) :
    FInv D (σ.withStorage st) ∧ σ.storage.Grows (σ.withStorage st).storage :=
  h.grow (Storage.save_ct h.1 (by simp only [SVal.All]) hl (TRes.ofOpt_ok hst))
    (Storage.save_prim_grows (TRes.ofOpt_ok hst))

end FInv

end Solidity
