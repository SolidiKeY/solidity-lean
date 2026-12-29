import Solidity.Automation.Certificate.Tracked
import Solidity.Automation.Certificate.Sound

/-!
# An accepted segment is a derivation

`Follows H ρ` says what the tracked state is worth: whatever holds at every
state `ρ` stands for may replace the goal behind `H`.  It is kept by every
entry the walk adds (`Follows.pre`, `.upd`, `.all`, `.bind`), each from the
entry alone, and it is all a local leaf needs: a condition closed at `ρ`
refutes the branch, or proves the check, of a sequent whose other goal is
derived (`Follows.closeHolds`).  The derived sibling carries what the context
still owes, a diamond's updates landing, as in `Hyps.rigid_lift`.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Seq

variable {C : Contract} {R : RuleSet}

/-- The state `ρ` follows the context `H`. -/
structure Follows {Γ : Ctx} (H : Hyps C [] Γ) (ρ : SymS C Γ) : Prop where
  free : ∀ φ : Fml C Γ, φ.modalFree = true → (H.wrap φ).modalFree = true
  lift : ∀ (σ : State C []) (φ ψ : Fml C Γ),
    (∀ (τ : State C Γ) (ν : AEnv), Agrees σ ν ρ τ → ρ.Fresh → holds τ φ → holds τ ψ) →
      holds σ (H.wrap φ) → holds σ (H.wrap ψ)

/-- Behind the context `H`, what holds at every state `ρ` stands for holds:
every diamond update of `H` lands. -/
def Lands {Γ : Ctx} (H : Hyps C [] Γ) (ρ : SymS C Γ) : Prop :=
  ∀ (σ : State C []) (φ : Fml C Γ),
    (∀ (τ : State C Γ) (ν : AEnv), Agrees σ ν ρ τ → ρ.Fresh → holds τ φ) → holds σ (H.wrap φ)

/-- What a walk's carried data says of its context. -/
structure Tracks {Γ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) (k : Nat) : Prop where
  idx : k = H.maxIdxH
  state : ∀ ρ', ρ = some ρ' → Follows H ρ'.sym
  land : ∀ ρ', ρ = some ρ' → ρ'.lands = true → Lands H ρ'.sym

namespace Follows

variable {Γ : Ctx} {H : Hyps C [] Γ} {ρ : SymS C Γ}

theorem nil : Follows (.nil : Hyps C [] []) SymS.init :=
  ⟨fun _ h => h, fun σ _ _ h => h σ AEnv.dflt (Agrees.init σ _) SymS.Fresh.init⟩

theorem pre (h : Follows H ρ) {a : Fml C Γ} (ha : a.modalFree = true) : Follows (H.pre a) ρ :=
  ⟨fun φ hφ => h.free (.imp a φ) (Bool.and_eq_true_iff.2 ⟨ha, hφ⟩),
    fun σ φ ψ hi => h.lift σ (.imp a φ) (.imp a ψ) fun τ ν hA hF hp hτ => hi τ ν hA hF (hp hτ)⟩

theorem upd (h : Follows H ρ) {Δ : Ctx} {m : Modality} {U : Upd C Γ Δ} {ρ' : SymS C Δ}
    {g : LTm C (.val .bool)} (hU : U.toLS ρ = some (ρ', g)) : Follows (H.upd m U) ρ' := by
  refine ⟨fun φ hφ => h.free (.upd m U φ) hφ, fun σ φ ψ hi =>
    h.lift σ (.upd m U φ) (.upd m U ψ) fun τ ν hA hF hp => ?_⟩
  obtain ⟨-, hag, hF', -⟩ := Upd.toLS_sound hA hF U hU
  have hp' := (Upd.afterT_applyV m τ U (holds · φ)).1 hp
  refine (Upd.afterT_applyV m τ U (holds · ψ)).2 ?_
  cases hq : U.applyV τ with
  | none => rw [hq] at hp'; exact hp'
  | some q =>
    rw [hq] at hp'
    intro σ' hσ hl
    have hA' : Agrees σ ν ρ' σ' := by
      have hl' : σ'.locV = q.2 := funext fun _ => funext fun i => hl i
      show AgreesV σ ν ρ' σ'.glob σ'.locV
      rw [hσ, hl']
      exact hag q hq
    exact hi σ' ν hA' hF' (hp' σ' hσ hl)

/-- A state as good as one that follows the context follows it. -/
theorem weaken (h : Follows H ρ) {ρ' : SymS C Γ}
    (hi : ∀ (σ : State C []) (ν : AEnv) (τ : State C Γ), Agrees σ ν ρ τ → ρ.Fresh →
      Agrees σ ν ρ' τ ∧ ρ'.Fresh) : Follows H ρ' :=
  ⟨h.free, fun σ φ ψ hp => h.lift σ φ ψ fun τ ν hA hF =>
    hp τ ν (hi σ ν τ hA hF).1 (hi σ ν τ hA hF).2⟩

theorem all (h : Follows H ρ) (x : Var) (p : PrimTy) : Follows (H.all x p) (ρ.pushQ p) :=
  ⟨fun φ hφ => h.free (.all x p φ) hφ, fun σ φ ψ hi =>
    h.lift σ (.all x p φ) (.all x p ψ) fun _ _ hA hF hp v =>
      hi _ _ (hA.pushQ hF p v) (hF.pushQ p) (hp v)⟩

theorem bind (h : Follows H ρ) (m : Modality) (x : Var) (t : LTy) :
    Follows (H.bind m x t) (ρ.pushB t) := by
  refine ⟨fun φ hφ => h.free (.bind m x t φ) hφ, fun σ φ ψ hi =>
    h.lift σ (.bind m x t φ) (.bind m x t ψ) fun τ ν hA hF hp v => ?_⟩
  cases t with
  | val p => exact hi _ _ (hA.pushQ hF p v) (hF.pushQ p) (hp v)
  | _ => exact hi _ _ (hA.push v) (hF.push _) (hp v)

end Follows

namespace Lands

variable {Γ : Ctx} {H : Hyps C [] Γ} {ρ : SymS C Γ}

theorem nil : Lands (.nil : Hyps C [] []) SymS.init :=
  fun σ _ h => h σ AEnv.dflt (Agrees.init σ _) SymS.Fresh.init

theorem pre (h : Lands H ρ) (a : Fml C Γ) : Lands (H.pre a) ρ :=
  fun σ φ hi => h σ (.imp a φ) fun τ ν hA hF _ => hi τ ν hA hF

theorem weaken (h : Lands H ρ) {ρ' : SymS C Γ}
    (hi : ∀ (σ : State C []) (ν : AEnv) (τ : State C Γ), Agrees σ ν ρ τ → ρ.Fresh →
      Agrees σ ν ρ' τ ∧ ρ'.Fresh) : Lands H ρ' :=
  fun σ φ hp => h σ φ fun τ ν hA hF => hp τ ν (hi σ ν τ hA hF).1 (hi σ ν τ hA hF).2

theorem upd (h : Lands H ρ) {Δ : Ctx} {m : Modality} {U : Upd C Γ Δ}
    (hm : Track.updOk ρ m U = true) {ρ' : SymS C Δ}
    {g : LTm C (.val .bool)} (hU : U.toLS ρ = some (ρ', g)) : Lands (H.upd m U) ρ' := by
  refine fun σ φ hi => h σ (.upd m U φ) fun τ ν hA hF => ?_
  obtain ⟨-, hag, hF', -⟩ := Upd.toLS_sound hA hF U hU
  refine (Upd.afterT_applyV m τ U (holds · φ)).2 ?_
  cases hq : U.applyV τ with
  | none =>
    cases m with
    | box => exact .inl trivial
    | diamond =>
      have := updLands_sound hA hF hm hU
      rw [hq] at this; cases this
  | some q =>
    intro σ' hσ hl
    have hA' : Agrees σ ν ρ' σ' := by
      have hl' : σ'.locV = q.2 := funext fun _ => funext fun i => hl i
      show AgreesV σ ν ρ' σ'.glob σ'.locV
      rw [hσ, hl']
      exact hag q hq
    exact hi σ' ν hA' hF'

theorem all (h : Lands H ρ) (x : Var) (p : PrimTy) : Lands (H.all x p) (ρ.pushQ p) :=
  fun σ φ hi => h σ (.all x p φ) fun _ _ hA hF v => hi _ _ (hA.pushQ hF p v) (hF.pushQ p)

theorem bind (h : Lands H ρ) (m : Modality) (x : Var) (t : LTy) :
    Lands (H.bind m x t) (ρ.pushB t) := by
  refine fun σ φ hi => h σ (.bind m x t φ) fun τ ν hA hF v => ?_
  cases t with
  | val p => exact hi _ _ (hA.pushQ hF p v) (hF.pushQ p)
  | _ => exact hi _ _ (hA.push v) (hF.push _)

end Lands

namespace Tracks

variable {Γ : Ctx} {H : Hyps C [] Γ} {ρ : Track C Γ} {k : Nat}

theorem nil : Tracks (.nil : Hyps C [] []) Track.init 0 :=
  ⟨rfl, fun _ h => by cases h; exact .nil, fun _ h _ => by cases h; exact .nil⟩

theorem pre (h : Tracks H ρ k) (a : Fml C Γ) : Tracks (H.pre a) (ρ.pre a) (max k a.maxIdx) := by
  have key : ∀ ρ', ρ.pre a = some ρ' → a.modalFree = true ∧ ρ = some ρ' := by
    intro ρ' hρ
    unfold Track.pre at hρ
    cases ha : a.modalFree <;> rw [ha] at hρ
    · cases hρ
    · exact ⟨rfl, hρ⟩
  refine ⟨by rw [h.idx]; rfl, fun ρ' hρ => ?_, fun ρ' hρ hl => ?_⟩
  · exact (h.state _ (key _ hρ).2).pre (key _ hρ).1
  · exact (h.land _ (key _ hρ).2 hl).pre a

theorem upd (h : Tracks H ρ k) {Δ : Ctx} (m : Modality) (U : Upd C Γ Δ) :
    Tracks (H.upd m U) (ρ.upd m U) (max k U.maxIdx) := by
  have key : ∀ ρ', ρ.upd m U = some ρ' → ∃ ρ₀ l ρ₁ g, ρ = some ⟨ρ₀, l⟩ ∧
      U.toLS ρ₀ = some (ρ₁, g) ∧ (∀ (g : State C []) (ν : AEnv) (τ : State C Δ),
        Agrees g ν ρ₁ τ → ρ₁.Fresh → Agrees g ν ρ'.sym τ ∧ ρ'.sym.Fresh) ∧
      (ρ'.lands = true → l = true ∧ Track.updOk ρ₀ m U = true) := by
    intro ρ' hρ
    unfold Track.upd at hρ
    split at hρ
    · rename_i ρ₀ l
      split at hρ
      · rename_i ρ₂ hs
        have hρ' : ρ'.sym = ρ₂ ∧ (ρ'.lands = true → l = true ∧ Track.updOk ρ₀ m U = true) := by
          cases hc : l && Track.updOk ρ₀ m U <;> rw [hc] at hρ <;> cases hρ
          · exact ⟨rfl, fun h => nomatch h⟩
          · exact ⟨rfl, fun _ => Bool.and_eq_true_iff.1 hc⟩
        rw [hρ'.1]
        unfold Track.sym at hs
        split at hs
        · rename_i hr
          cases hs
          obtain ⟨ρ₁, g, hU, hi⟩ := readUpd_sound hr
          exact ⟨ρ₀, l, ρ₁, g, rfl, hU, hi, hρ'.2⟩
        · rw [Track.updSym_eq, Option.map_eq_some_iff] at hs
          obtain ⟨⟨ρ₁, g⟩, hU, rfl⟩ := hs
          exact ⟨ρ₀, l, ρ₁, g, rfl, hU, fun _ _ _ hA hF => ⟨hA, hF⟩, hρ'.2⟩
      · cases hρ
    · cases hρ
  refine ⟨by rw [h.idx]; rfl, fun ρ' hρ => ?_, fun ρ' hρ hl => ?_⟩ <;>
    obtain ⟨ρ₀, l, ρ₁, g, h₀, hU, hi, hl'⟩ := key ρ' hρ
  · exact ((h.state _ h₀).upd hU).weaken hi
  · exact ((h.land _ h₀ (hl' hl).1).upd (hl' hl).2 hU).weaken hi

theorem all (h : Tracks H ρ k) (x : Var) (p : PrimTy) :
    Tracks (H.all x p) (ρ.all p) (max k x.idx) := by
  refine ⟨by rw [h.idx]; rfl, fun ρ' hρ => ?_, fun ρ' hρ hl => ?_⟩
  · cases ρ with
    | none => cases hρ
    | some ρ => cases hρ; exact (h.state _ rfl).all x p
  · cases ρ with
    | none => cases hρ
    | some ρ => cases hρ; exact (h.land _ rfl hl).all x p

theorem bind (h : Tracks H ρ k) (m : Modality) (x : Var) (t : LTy) :
    Tracks (H.bind m x t) (ρ.bind t) (max k x.idx) := by
  refine ⟨by rw [h.idx]; rfl, fun ρ' hρ => ?_, fun ρ' hρ hl => ?_⟩
  · cases ρ with
    | none => cases hρ
    | some ρ => cases hρ; exact (h.state _ rfl).bind m x t
  · cases ρ with
    | none => cases hρ
    | some ρ => cases hρ; exact (h.land _ rfl hl).bind m x t

/-- **A local leaf is a proof**, beside a derivation behind the same
context: the sibling's premise `a` is any. -/
theorem closeHolds (h : Tracks H ρ k) {φ : Fml C Γ} (hc : ρ.closedAt φ = true)
    {χ : Fml C Γ} (live : ∀ σ, holds σ (H.wrap χ)) : Proves C R [] H φ := by
  unfold Track.closedAt at hc
  split at hc
  · rename_i ρ
    rw [Bool.and_eq_true] at hc
    obtain ⟨hm, hc⟩ := hc
    split at hc
    · rename_i l hl
      have hf := h.state _ rfl
      exact Proves.closeHolds (fun σ => hf.lift σ χ φ (fun τ ν hA hF _ =>
        (Fml.toLS_sound φ true hl τ ν hA hF).1 rfl (LFml.decideLift_valid hc σ ν)) (live σ))
        (hf.free φ hm)
    · cases hc
  · cases hc

/-- **A goal closed at the tracked state is proved**, where the context's
updates are known to land. -/
theorem here (h : Tracks H ρ k) {φ : Fml C Γ} (hl : ρ.lands = true) (hc : ρ.closedAt φ = true) :
    Proves C R [] H φ := by
  unfold Track.closedAt at hc
  split at hc
  · rename_i ρ
    rw [Bool.and_eq_true] at hc
    obtain ⟨hm, hc⟩ := hc
    split at hc
    · rename_i l hl'
      exact Proves.closeHolds (fun σ => h.land _ rfl hl σ φ fun τ ν hA hF =>
        (Fml.toLS_sound φ true hl' τ ν hA hF).1 rfl (LFml.decideLift_valid hc σ ν))
        ((h.state _ rfl).free φ hm)
    · cases hc
  · cases hc

/-- **A branch refuted at the tracked state**, beside the live one. -/
theorem refute (h : Tracks H ρ k) {c : Fml C Γ} (hc : ρ.closedAt (.imp c .ff) = true)
    {a φ : Fml C Γ} (live : Proves C R [] (H.pre a) φ) {ψ : Fml C Γ} :
    Proves C R [] (H.pre c) ψ := by
  have := Proves.sound (h.closeHolds (R := R) hc (χ := .imp a φ) live.sound)
  refine .closeFalse (.closeHolds this ?_)
  unfold Track.closedAt at hc
  split at hc
  · rw [Bool.and_eq_true] at hc
    exact (h.state _ rfl).free (.imp c .ff) hc.1
  · cases hc

end Tracks

/-- What a segment's sequent asks: a derivation, given what its carried data
says. -/
def TSeq.Goal (R : RuleSet) (s : TSeq C) : Prop := Tracks s.H s.ρ s.k → Proves C R [] s.H s.φ

/-- A tracked sequent from the empty context is the plain one. -/
theorem TSeq.Goal.start {φ : Fml C []} (h : TSeq.Goal R ⟨[], .nil, Track.init, 0, φ⟩) :
    Proves C R [] .nil φ := h .nil

theorem TSeq.nil : ∀ s ∈ ([] : List (TSeq C)), s.Goal R := fun _ h => nomatch h

theorem TSeq.cons {s : TSeq C} {ls : List (TSeq C)} (h : s.Goal R) (t : ∀ s ∈ ls, s.Goal R) :
    ∀ s' ∈ s :: ls, s'.Goal R := by
  intro s' hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact h
  · exact t s' hs

theorem tboth_sound {r r' : List TEntry → TRes C} {A B : Prop} {cs : List TEntry}
    {ls : List (TSeq C)} {cs' : List TEntry} (h : tboth r r' cs = some (ls, cs'))
    (hl : ∀ s ∈ ls, s.Goal R)
    (hr : ∀ cs ls cs', r cs = some (ls, cs') → (∀ s ∈ ls, s.Goal R) → A)
    (hr' : ∀ cs ls cs', r' cs = some (ls, cs') → (∀ s ∈ ls, s.Goal R) → B) : A ∧ B := by
  unfold tboth at h
  split at h
  · rename_i h₁
    split at h
    · rename_i h₂
      cases h
      exact ⟨hr _ _ _ h₁ fun x hx => hl x (List.mem_append_left _ hx),
        hr' _ _ _ h₂ fun x hx => hl x (List.mem_append_right _ hx)⟩
    · cases h
  · cases h

theorem cond_some {α : Type} {b : Bool} {x : Option α} {y : α} (h : cond b x none = some y) :
    b = true ∧ x = some y := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

theorem tpremise_sound
    {r : {Γ : Ctx} → Hyps C [] Γ → Track C Γ → Nat → Fml C Γ → List TEntry → TRes C}
    (hr : ∀ {Γ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) k (φ : Fml C Γ) cs ls cs',
      r H ρ k φ cs = some (ls, cs') → (∀ s ∈ ls, s.Goal R) → Tracks H ρ k → Proves C R [] H φ)
    {st : TEntry} {Γ Γ' Γ₁ Γ₂ : Ctx} {H : Hyps C [] Γ} {ρ : Track C Γ} {k : Nat}
    (hT : Tracks H ρ k) (m : Modality)
    (s : Stmt C Γ Γ') (ω : Prog C Γ' Γ₁) (κ : Frames C Γ₁ Γ₂) (φ : Fml C Γ₂) (p : Premise C Γ Γ')
    (d : s.stepIn R (H.fresh (.modal m (.cons s ω) κ φ)) m = some p) {cs : List TEntry}
    {ls : List (TSeq C)} {cs' : List TEntry}
    (h : tpremise r st H ρ k m ω κ φ p cs = some (ls, cs')) (hl : ∀ s ∈ ls, s.Goal R) :
    Proves C R [] H (.modal m (.cons s ω) κ φ) := by
  have hd := Stmt.step_of_stepIn d
  have hR := Stmt.admits_of_stepIn d
  cases p with
  | update U => exact .update (hR := hR) hd (hr _ _ _ _ _ _ _ (cond_some h).2 hl (hT.upd m U))
  | updates U V =>
    exact .updates (hR := hR) hd (hr _ _ _ _ _ _ _ (cond_some h).2 hl ((hT.upd m U).upd m V))
  | unfold P e => exact .unfold (hR := hR) hd (hr _ _ _ _ _ _ _ (cond_some h).2 hl hT)
  | bind x t P => exact .bind (hR := hR) hd (hr _ _ _ _ _ _ _ (cond_some h).2 hl (hT.bind m x t))
  | split bk c c' P Q =>
    simp only [tpremise] at h
    split at h
    · obtain ⟨hc, h⟩ := cond_some h
      have live := hr _ _ _ _ _ _ _ h hl (hT.pre c)
      exact .split (hR := hR) hd live (hT.refute hc live)
    · obtain ⟨hc, h⟩ := cond_some h
      have live := hr _ _ _ _ _ _ _ h hl (hT.pre c')
      exact .split (hR := hR) hd (hT.refute hc live) live
    · have := tboth_sound h hl (fun _ _ _ h hl => hr _ _ _ _ _ _ _ h hl (hT.pre c))
        (fun _ _ _ h hl => hr _ _ _ _ _ _ _ h hl (hT.pre c'))
      exact .split (hR := hR) hd this.1 this.2
    · cases h
  | check c =>
    simp only [tpremise] at h
    split at h
    · obtain ⟨hc, h⟩ := cond_some h
      have live := hr _ _ _ _ _ _ _ h hl (hT.pre c)
      exact .check (hR := hR) hd live
        (hT.closeHolds hc (χ := .imp c (.modalK m ω κ φ)) live.sound)
    · have := tboth_sound h hl (fun _ _ _ h hl => hr _ _ _ _ _ _ _ h hl (hT.pre c))
        (fun _ _ _ h hl => hr _ _ _ _ _ _ _ h hl hT)
      exact .check (hR := hR) hd this.1 this.2
    · cases h
  | done bo => exact .done (hR := hR) hd (hr _ _ _ _ _ _ _ (cond_some h).2 hl hT)
  | inline P e => exact .inline (hR := hR) hd (hr _ _ _ _ _ _ _ (cond_some h).2 hl hT)
  | branches | cases | inv | guardedUpdates | allocBranches => cases h

/-- **An accepted walk is a derivation** from what it leaves. -/
theorem twalk_sound : ∀ (n : Nat) {Γ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) (k : Nat)
    (φ : Fml C Γ) (cs : List TEntry) (ls : List (TSeq C)) (cs' : List TEntry),
    twalk R n H ρ k φ cs = some (ls, cs') → (∀ s ∈ ls, s.Goal R) → Tracks H ρ k →
      Proves C R [] H φ
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by simp only [twalk, reduceCtorEq] at h
  | n + 1, _, H, ρ, k, φ, cs, ls, cs', h, hl, hT => by
    have ih : ∀ {Γ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) k (φ : Fml C Γ) cs ls cs',
        twalk R n H ρ k φ cs = some (ls, cs') → (∀ s ∈ ls, s.Goal R) → Tracks H ρ k →
          Proves C R [] H φ := fun H ρ k φ cs ls cs' => twalk_sound n H ρ k φ cs ls cs'
    simp only [twalk] at h
    split at h
    · cases h
    split at h
    · cases h
      exact hl _ (List.mem_singleton_self _) hT
    · have := Bool.and_eq_true_iff.1 (cond_some h).1
      exact hT.here this.1 this.2
    · exact Witness.decide_sound (cond_some h).1
    cases φ with
    | tt => exact .closeTrue (Bool.and_eq_true_iff.1 (cond_some h).1).2
    | eq | wellFormed | not | havoc | anon | allocAll | grow => cases h
    | and ψ χ =>
      have := tboth_sound (cond_some h).2 hl (fun _ _ _ h hl => ih _ _ _ _ _ _ _ h hl hT)
        (fun _ _ _ h hl => ih _ _ _ _ _ _ _ h hl hT)
      exact .andIntro this.1 this.2
    | imp a ψ => exact .intro (ih _ _ _ _ _ _ _ (cond_some h).2 hl (hT.pre a))
    | upd m U ψ => exact .updIntro (ih _ _ _ _ _ _ _ (cond_some h).2 hl (hT.upd m U))
    | all x p ψ => exact .allIntro (ih _ _ _ _ _ _ _ (cond_some h).2 hl (hT.all x p))
    | bind m x t ψ => exact .bindIntro (ih _ _ _ _ _ _ _ (cond_some h).2 hl (hT.bind m x t))
    | modal m P κ ψ =>
      cases P with
      | nil => exact .empty (ih _ _ _ _ _ _ _ (cond_some h).2 hl hT)
      | cons s ω =>
        dsimp only at h
        split at h
        · rename_i p hp
          rw [hT.idx, ← Hyps.fresh_eq_freshK] at hp
          exact tpremise_sound ih hT m s ω κ ψ p hp h hl
        · cases h

/-- **A segment's goals prove its sequent.** -/
theorem TSeq.Goal.of_segment {s : TSeq C} (cs : List TEntry) {ls : List (TSeq C)}
    (h : segment R s cs = some ls) (hl : ∀ s ∈ ls, s.Goal R) : s.Goal R := by
  unfold segment at h
  split at h
  · rename_i hw
    cases h
    exact twalk_sound _ _ _ _ _ _ _ _ hw hl
  · cases h

/-- info: 'Solidity.Automation.Certificate.TSeq.Goal.of_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TSeq.Goal.of_segment

end Solidity.Automation.Certificate
