import Solidity.Typing.CleanTailFlow.Live

/-!
# Steps of the flow-sensitive clean-tail check

`Goes D q t`: from the invariant at `D`, a successful step `t` ends in the
invariant at `q.2`, and without `q.1` releases nothing.
-/

namespace Solidity

variable {C : Contract}

namespace Goes

variable {Γ : Ctx} {D : List Bool}

theorem drop {Δ Δ' : Ctx} {r : Bool} {D' : List Bool} {t : TStep C Γ Δ} (h : Goes D (r, D') t)
    (x : Ext Δ' Δ) :
    Goes D (r, D'.drop x.depth) (fun σ => (t σ).map fun o => ⟨o.st.drop x, o.ext⟩) := by
  intro σ o hσ ho
  obtain ⟨o₁, hr, rfl⟩ := tmap_ok_inv ho
  have h1 := h σ o₁ hσ hr
  exact ⟨⟨h1.1.1, h1.1.2.drop x⟩, h1.2⟩

theorem seq {Γ₁ Γ₂ : Ctx} {r r' : Bool} {D₁ D₂ : List Bool} {s : TStep C Γ Γ₁}
    {P : TStep C Γ₁ Γ₂} (hs : Goes D (r, D₁) s) (hP : Goes D₁ (r', D₂) P) :
    Goes D (r || r', D₂) (TRun.seq s P) := by
  intro σ o hσ h
  unfold TRun.seq at h
  split at h
  · rename_i o₁ ho₁
    obtain ⟨o₂, hp, rfl⟩ := tmap_ok_inv h
    have h1 := hs σ o₁ hσ ho₁
    have h2 := hP o₁.st o₂ h1.1 hp
    exact ⟨h2.1, fun hg => Storage.Grows.trans (h1.2 (Bool.or_eq_false_iff.mp hg).1)
      (h2.2 (Bool.or_eq_false_iff.mp hg).2)⟩
  · cases h

theorem ite {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) {thn : TStep C Γ Γ₁}
    (h₂ : Ext Γ Γ₂) {els : TStep C Γ Γ₂} {r r' : Bool} {D₁ D₂ : List Bool}
    (hthn : Goes D (r, D₁) thn) (hels : Goes D (r', D₂) els) :
    Goes D (r || r', Stale.join (D₁.drop h₁.depth) (D₂.drop h₂.depth))
      (TRun.ite c h₁ thn h₂ els) := by
  intro σ o hσ h
  unfold TRun.ite at h
  obtain ⟨v, _, h⟩ := tbind_ok_inv h
  split at h
  · have := hthn.drop h₁ σ o hσ h
    exact ⟨⟨this.1.1, this.1.2.join_left _⟩, fun hg => this.2 (Bool.or_eq_false_iff.mp hg).1⟩
  · have := hels.drop h₂ σ o hσ h
    exact ⟨⟨this.1.1, this.1.2.join_right _⟩, fun hg => this.2 (Bool.or_eq_false_iff.mp hg).2⟩

/-- A loop whose body leaves what it was entered with. -/
theorem loop {Γ₁ : Ctx} (c : Val C Γ .bool) (x : Ext Γ Γ₁) {body : TStep C Γ Γ₁} {r : Bool}
    {D' : List Bool} (hb : Goes D (r, D') body)
    (hk : ∀ {H : HTy} {st : Storage C} {e : TEnv C H Γ},
      LiveBut st (D'.drop x.depth) e → LiveBut st D e) :
    Goes D (r, D) (TRun.loop c x body) := by
  intro σ o hσ h
  unfold TRun.loop at h
  refine TLoop.run_induct
    (P := fun o : Out C σ.H Γ => FInv D o.st ∧ (r = false → σ.storage.Grows o.st.storage))
    (Q := fun q => ∀ o, q = .ok o → FInv D o.st ∧ (r = false → σ.storage.Grows o.st.storage))
    ⟨hσ, fun _ => Storage.Grows.refl _⟩ (fun τ h₁ => ?_) (fun _ h => nomatch h) _ h
  simp only [TLoop.step]
  rcases c.evalT τ.st with _ | b
  · exact fun _ h => nomatch h
  · cases b
    · exact fun _ h => by cases h; exact h₁
    · dsimp only
      cases hr : body τ.st with
      | error => exact fun _ h => nomatch h
      | ok τ' =>
        have h2 := hb τ.st τ' h₁.1 hr
        exact ⟨⟨h2.1.1, hk (h2.1.2.drop x)⟩, fun hg => Storage.Grows.trans (h₁.2 hg) (h2.2 hg)⟩

theorem call {Γ' ps rs Γf : Ctx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (x : Ext (rs ++ ps) Γf) {body : TStep C (rs ++ ps) Γf} {r : Bool} {D' : List Bool}
    (hb : Goes (List.replicate rs.length false ++ args.stale D) (r, D') body) :
    Goes D (r, ret.stale (if r then Stale.all Γ else D) (D'.drop x.depth))
      (TRun.call args ret x body) := by
  intro σ o hσ h
  unfold TRun.call at h
  obtain ⟨a, ha, h⟩ := tbind_ok_inv h
  dsimp only at h
  obtain ⟨o₂, hr, h⟩ := tbind_ok_inv h
  cases h
  have hst : (ret.enterT (σ.withEnv a)).st.storage = σ.storage := by
    rw [CallRet.enterT_storage]; rfl
  have h₂ := hb _ o₂ ⟨by rw [hst]; exact hσ.1, by
    rw [hst]; exact LiveBut.enter ret (σ.withEnv a) (Args.evalT_liveBut hσ.2 args ha)⟩ hr
  rw [hst] at h₂
  refine ⟨⟨h₂.1.1, LiveBut.leave ret (LiveBut.wk _ ?_) ((h₂.1.2.drop x).take rs)⟩, h₂.2⟩
  cases r with
  | true => exact LiveBut.stale_all _
  | false => exact hσ.2.grows (h₂.2 rfl)

/-- The fixpoint `Flow.loop` finds is an invariant that `D` implies. -/
theorem loop_flow {Γ₁ : Ctx} (c : Val C Γ .bool) (x : Ext Γ Γ₁) {body : TStep C Γ Γ₁}
    {f : List Bool → Flow} (hb : ∀ D q, f D = some q → Goes D q body) :
    (k : Nat) → {D : List Bool} → {q : Bool × List Bool} → Flow.loop x.depth f k D = some q →
      Goes D q (TRun.loop c x body)
  | 0, _, _, e => nomatch e
  | k + 1, D, q, e => by
    unfold Flow.loop at e
    split at e
    · cases e
    rename_i hf
    split at e
    · rename_i hl
      cases e
      exact .loop c x (hb _ _ hf) (.le hl)
    · exact fun σ o hσ => loop_flow c x hb k e σ o ⟨hσ.1, hσ.2.join_left _⟩

/-- With no stale alias in scope, what `ctSafe`'s soundness gives. -/
theorem of_ckeeps {g : Bool} {Γ' : Ctx} {t : TStep C Γ Γ'} (hD : Stale.some? D = false)
    (h : CKeeps g t) : Goes D (!g, []) t := fun σ o hσ ho =>
  have h1 := h σ o ⟨hσ.1, hσ.2.all hD⟩ ho
  ⟨⟨h1.1.1, .of_all _ h1.1.2⟩, fun hg => h1.2 (by simpa only [Bool.not_eq_false'] using hg)⟩

theorem same {t : TStep C Γ Γ} (ht : ∀ σ o, t σ = .ok o → o.st = σ) : Goes D (false, D) t := by
  intro σ o hσ h
  rw [ht σ o h]
  exact ⟨hσ, fun _ => Storage.Grows.refl _⟩

end Goes

/-- An accepted flow says so of the step. -/
def FlowOK {Γ Γ' : Ctx} (D : List Bool) (t : TStep C Γ Γ') (r : Flow) : Prop :=
  ∀ q, r = some q → Goes D q t

namespace FlowOK

variable {Γ : Ctx} {D : List Bool}

theorem keep {Γ' : Ctx} {t : TStep C Γ Γ'} {q : Bool × List Bool} (h : Goes D q t) :
    FlowOK D t (some q) := fun _ e => by cases e; exact h

theorem write {Γ' : Ctx} {t : TStep C Γ Γ'} {b : Bool} {D' : List Bool}
    (h : b = false → Goes D (false, D') t) : FlowOK D t (.write b D') := by
  cases b with
  | true => exact nofun
  | false => exact keep (h rfl)

/-- After a release every alias is stale, so only the storage is to be clean. -/
theorem release {t : TStep C Γ Γ} {b word : Bool}
    (h : b = false → ∀ (σ : State C Γ) (o : Out C σ.H Γ), FInv D σ → t σ = .ok o →
      o.st.storage.All cleanTailH ∧
        (word = true → FInv D o.st ∧ σ.storage.Grows o.st.storage)) :
    FlowOK D t (.release b word Γ D) := by
  cases b with
  | true => exact nofun
  | false =>
    cases word with
    | true => exact keep fun σ o hσ ho =>
        have h1 := (h rfl σ o hσ ho).2 rfl
        ⟨h1.1, fun _ => h1.2⟩
    | false => exact keep fun σ o hσ ho => ⟨⟨(h rfl σ o hσ ho).1, .stale_all _⟩, nofun⟩

theorem whole {o : Bool} {Γ' : Ctx} {t : TStep C Γ Γ'} {safe : Bool → Bool}
    (h : safe o = true → CKeeps (o || Γ.hasAlias) t) : FlowOK D t (.whole o Γ D safe) := by
  intro q e
  unfold Flow.whole at e
  split at e
  · rename_i hs
    cases e
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact .of_ckeeps hs.1 (h hs.2)
  · cases e

end FlowOK

end Solidity
