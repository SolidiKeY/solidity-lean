import Solidity.Calculus.LabelledOld.Simulation

/-!
# Labels on every control path

`Derives.paths`: a program with a derivation reads a label only where every
control path captured it, so a program that misses one has no obligation
(`Labelled.obligation_refused`).
-/

namespace Solidity.LabelledOld

variable {C : Contract}

/-- A path only adds labels. -/
theorem Exits.mono {Γ Γ' : Ctx} {P : Labelled C Γ Γ'} {ls ls' : List Label} (h : Exits P ls ls') :
    ∀ L ∈ ls, L ∈ ls' := by
  induction h with
  | nil => exact fun _ h => h
  | label _ ih => exact fun L hL => ih L (.tail _ hL)
  | code _ ih | assert _ ih | done _ ih => exact ih
  | thn _ _ ih₁ ih | els _ _ ih₁ ih | turn _ _ ih₁ ih => exact fun L hL => ih L (ih₁ L hL)

/-- A resolved claim reads labels in scope only. -/
theorem Scope.resolve_labels {Γ Δ : Ctx} {Λ : Scope Δ} {θ : Thin Γ Δ} {A : Claim C Γ} {φ : Fml C Δ}
    (h : Λ.resolve θ A = .ok φ) : ∀ L ∈ A.labels, ∃ x ∈ Λ, x.1 = L := by
  have key : ∀ (Ls : List Label) {r}, Λ.ren θ Ls = .ok r → ∀ L ∈ Ls, ∃ x ∈ Λ, x.1 = L := by
    intro Ls
    induction Ls with
    | nil => intro _ _ _ h; cases h
    | cons M Ls ih =>
      intro r hr L hL
      unfold Scope.ren at hr
      split at hr
      · cases hr
      · cases hr
      · next a _ ha hr' =>
        cases hL with
        | head => exact ⟨_, Scope.at?_mem ha, rfl⟩
        | tail _ hL => exact ih hr' L hL
  unfold Scope.resolve at h
  split at h
  · cases h
  · next hr => exact key _ hr

/-- The labels in scope are all on the path. -/
def Scope.On {Δ : Ctx} (Λ : Scope Δ) (ls : List Label) : Prop := ∀ x ∈ Λ, x.1 ∈ ls

/-- Locals do not change the labels in scope. -/
theorem Scope.On.ext {Δ Δ' : Ctx} {Λ : Scope Δ} {ls : List Label} (h : Λ.On ls) (e : Ext Δ Δ') :
    (Λ.ext e).On ls := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy

/-- A capture puts its label on the path. -/
theorem Scope.On.capture {Δ : Ctx} {Λ : Scope Δ} {ls : List Label} (h : Λ.On ls) (L : Label) :
    (Λ.capture L).On (L :: ls) := fun x hx => by
  cases hx with
  | head => exact .head _
  | tail _ hx => exact .tail _ (h.ext _ x hx)

/-- A loop's paths, by an invariant `K` of the labels at its head. -/
theorem Reaches.loop {Γ Γ' : Ctx} {P : Labelled C Γ Γ'} {ls Ls ls' : List Label}
    (h : Reaches P ls Ls ls') : ∀ {Γ₂ : Ctx} {I : Claim C Γ} {c : Val C Γ .bool}
      {body : Labelled C Γ Γ₂} {Q : Labelled C Γ Γ'}, P = .loop I c body Q →
      ∀ K : List Label → Prop, K ls → (∀ ls ls', K ls → (∀ L ∈ ls, L ∈ ls') → K ls') →
      (∀ ls, K ls → (∀ L ∈ I.labels, L ∈ ls) ∧
        (∀ Ls ls', Reaches body ls Ls ls' → ∀ L ∈ Ls, L ∈ ls') ∧
        ∀ Ls ls', Reaches Q ls Ls ls' → ∀ L ∈ Ls, L ∈ ls') → ∀ L ∈ Ls, L ∈ ls' := by
  induction h with
  | here | assert | code | label | thn | els | join => intro _ _ _ _ _ e; cases e
  | head => intro _ _ _ _ _ e K hK _ hs; cases e; exact (hs _ hK).1
  | body h => intro _ _ _ _ _ e K hK _ hs; cases e; exact (hs _ hK).2.1 _ _ h
  | turn h₁ _ ih => intro _ _ _ _ _ e K hK hm hs; cases e; exact ih rfl K (hm _ _ hK h₁.mono) hm hs
  | done h => intro _ _ _ _ _ e K hK _ hs; cases e; exact (hs _ hK).2.2 _ _ h

/-- A path through a loop leaves it past at least the labels it came with. -/
theorem Exits.loop {Γ Γ' : Ctx} {P : Labelled C Γ Γ'} {ls ls' : List Label}
    (h : Exits P ls ls') : ∀ {Γ₂ : Ctx} {I : Claim C Γ} {c : Val C Γ .bool}
      {body : Labelled C Γ Γ₂} {Q : Labelled C Γ Γ'}, P = .loop I c body Q →
      ∃ ls₁, (∀ L ∈ ls, L ∈ ls₁) ∧ Exits Q ls₁ ls' := by
  induction h with
  | nil | assert | code | label | thn | els => intro _ _ _ _ _ e; cases e
  | done h => intro _ _ _ _ _ e; cases e; exact ⟨_, fun _ h => h, h⟩
  | turn h₁ _ _ ih =>
    intro _ _ _ _ _ e
    cases e
    obtain ⟨ls₁, hm, h⟩ := ih rfl
    exact ⟨ls₁, fun L hL => hm L (h₁.mono L hL), h⟩

/-- **A derivation reads a label only where every path captured it**, and at
the program's end every label in scope is on every path. -/
theorem Derives.paths {Γ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {P : Labelled C Γ Γ'}
    {post : Post C Γ' Δ} {φ : Fml C Δ} (h : Derives θ Λ P @post φ) : ∀ ls, Λ.On ls →
    (∀ Ls ls', Reaches P ls Ls ls' → ∀ L ∈ Ls, L ∈ ls') ∧
    ∀ ls', Exits P ls ls' → ∃ (Δ' : Ctx) (e : Ext Δ Δ') (θ' : Thin Γ' Δ') (Λ' : Scope Δ')
      (ψ : Fml C Δ'), post e θ' Λ' ψ ∧ Λ'.On ls' := by
  have read : ∀ {Γ Δ : Ctx} {Λ : Scope Δ} {θ : Thin Γ Δ} {A : Claim C Γ} {φ : Fml C Δ} {ls},
      Λ.resolve θ A = .ok φ → Λ.On ls → ∀ L ∈ A.labels, L ∈ ls := fun hA hls L hL => by
    obtain ⟨x, hx, rfl⟩ := Scope.resolve_labels hA L hL
    exact hls x hx
  induction h with
  | emptyModality h =>
    intro ls hls
    exact ⟨nofun, fun ls' h' => by cases h'; exact ⟨_, _, _, _, _, h, hls⟩⟩
  | labelCode _ ih =>
    intro ls hls
    obtain ⟨h₁, h₂⟩ := ih ls (hls.ext _)
    refine ⟨fun _ _ h => ?_, fun _ h => ?_⟩
    · cases h with | code h => exact h₁ _ _ h
    · cases h with
      | code h => obtain ⟨_, _, _, _, _, hp, hl⟩ := h₂ _ h; exact ⟨_, _, _, _, _, hp, hl⟩
  | labelCapture _ _ ih =>
    intro ls hls
    obtain ⟨h₁, h₂⟩ := ih _ (hls.capture _)
    refine ⟨fun _ _ h => ?_, fun _ h => ?_⟩
    · cases h with | label h => exact h₁ _ _ h
    · cases h with
      | label h => obtain ⟨_, _, _, _, _, hp, hl⟩ := h₂ _ h; exact ⟨_, _, _, _, _, hp, hl⟩
  | labelAssert hA _ ih =>
    intro ls hls
    obtain ⟨h₁, h₂⟩ := ih ls hls
    refine ⟨fun _ _ h => ?_, fun _ h => ?_⟩
    · cases h with
      | here => exact read hA hls
      | assert h => exact h₁ _ _ h
    · cases h with | assert h => exact h₂ _ h
  | ifElseSplit _ _ _ ih ih₁ ih₂ =>
    intro ls hls
    have mono : ∀ {ls₁}, (∀ L ∈ ls, L ∈ ls₁) → Scope.On _ ls₁ := fun hm x hx => hm _ (hls x hx)
    refine ⟨fun _ _ h => ?_, fun _ h => ?_⟩
    · cases h with
      | thn h => exact (ih₁ ls hls).1 _ _ h
      | els h => exact (ih₂ ls hls).1 _ _ h
      | join h₁ h => exact (ih _ (mono h₁.mono)).1 _ _ h
    · cases h with
      | thn h₁ h | els h₁ h => exact (ih _ (mono h₁.mono)).2 _ h
  | whileInvariantBox hI _ _ _ ih ih₁ =>
    intro ls hls
    refine ⟨fun _ _ h => ?_, fun _ h => ?_⟩
    · exact h.loop rfl (Scope.On _) hls (fun _ _ h hm x hx => hm _ (h x hx))
        fun ls hls => ⟨read hI hls, (ih₁ ls hls).1, (ih ls hls).1⟩
    · obtain ⟨ls₁, hm, h⟩ := h.loop rfl
      exact (ih ls₁ fun x hx => hm _ (hls x hx)).2 _ h

/-- **A read of a label some path misses is refused**: the program has no
obligation. -/
theorem Labelled.obligation_refused {Γ Γ' : Ctx} {P : Labelled C Γ Γ'} {ens : Claim C Γ'}
    (h : MissesLabel P ens) (req : Fml C Γ) : ∃ r, P.obligation req ens = .error r := by
  cases ho : P.obligation req ens with
  | error r => exact ⟨r, rfl⟩
  | ok φ =>
    unfold Labelled.obligation at ho
    split at ho
    · cases ho
    · next ψ hψ =>
      obtain ⟨h₁, h₂⟩ := (P.vc_derives _ _ _ hψ).paths [.entry]
        (Scope.On.capture (Λ := ([] : Scope Γ)) (ls := []) nofun .entry)
      rcases h with ⟨Ls, ls, L, hr, hL, hn⟩ | ⟨ls, L, hr, hL, hn⟩
      · exact absurd (h₁ _ _ hr L hL) hn
      · obtain ⟨_, _, _, _, _, hp, hl⟩ := h₂ _ hr
        obtain ⟨x, hx, rfl⟩ := Scope.resolve_labels hp L hL
        exact absurd (hl x hx) hn

end Solidity.LabelledOld
