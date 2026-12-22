import Solidity.Calculus.CallFrames.Agree
import Solidity.Calculus.CallFrames.Locals
import Solidity.Calculus.Sound
import Solidity.Calculus.TermWk

/-!
# The conditions two locations part under

A pattern read with more locals around it (`Sym.wk`), the term it names
(`LocPat.tm`), and the formulas under which two locations are the same one
(`Sym.same`): `balances[c]` and `balances[to]` are when `c = to`.
-/

namespace Solidity.CallFrames

open Semantics (Selector)

variable {C : Contract}

/-! ## Symbolic locations with more locals around them -/

section Wk

variable {Γ Δ : Ctx} (h : Thin Γ Δ)

/-- A step read with more locals around it. -/
def Step.wk : Step C Γ → Step C Δ
  | .field f => .field f
  | .key p k => .key p (k.wk h)
  | .idx k => .idx (k.wk h)
  | .any => .any

/-- A base read with more locals around it. -/
def Base.wk : Base C Γ → Base C Δ
  | .root r => .root r
  | .alias R i => .alias R (i.wk h)

/-- A location read with more locals around it. -/
def Sym.wk (y : Sym C Γ) : Sym C Δ := ⟨y.base.wk h, y.steps.map (Step.wk h)⟩

theorem Simple.evalT_thin {p : PrimTy} (s : Simple C Γ p) (σ : State C Δ) :
    (s.wk h).evalT σ = s.evalT (σ.thin h) := by
  cases s with
  | «local» i => exact (TEnv.get_thin_wk h i σ.env).symm
  | _ => rfl

theorem Step.label_wk (σ : State C Δ) (d : Step C Γ) :
    (d.wk h).label σ = d.label (σ.thin h) := by
  cases d <;> simp only [Step.wk, Step.label, Simple.evalT_thin]

theorem Step.labels_wk (σ : State C Δ) (ds : List (Step C Γ)) :
    (ds.map (Step.wk h)).map (Step.label σ) = ds.map (Step.label (σ.thin h)) := by
  rw [List.map_map]
  exact List.map_congr_left fun d _ => Step.label_wk h σ d

theorem Sym.shape_wk (σ : State C Δ) (y : Sym C Γ) :
    (y.wk h).shape σ = y.shape (σ.thin h) := by
  obtain ⟨b, ds⟩ := y
  unfold Sym.shape Sym.wk
  dsimp only
  rw [Step.labels_wk]
  cases b with
  | root => rfl
  | alias R i =>
    unfold Base.wk Base.shape
    dsimp only
    rw [show TEnv.get i (σ.thin h).env = TEnv.get (i.wk h) σ.env from TEnv.get_thin_wk h i σ.env]

end Wk

/-! ## The location a pattern names -/

/-- The term of a pattern without `[*]`: `balances[c]`. -/
def LocPat.tm {Γ : Ctx} : {T : Ty} → LocPat C Γ T → Option (Tm C Γ (.path T))
  | _, l => LocPat.casesOn (motive := fun T _ => Option (Tm C Γ (.path T))) l
    (fun r h => some (.app0 (.root r h))) (fun i => some (.pvP i))
    (fun b _ h => (LocPat.tm b).map (.app1 (.field h) ·))
    (fun it b i => (LocPat.tm b).map (.app2 (.at it) · i.lower)) (fun _ _ => none)
  termination_by structural _ l => l

/-- What a pattern's term denotes fits what the pattern denotes. -/
theorem LocPat.tm_fits {Γ : Ctx} (σ : State C Γ) : {T : Ty} → (q : LocPat C Γ T) →
    {t : Tm C Γ (.path T)} → q.tm = some t → ∀ r, t.denote σ = .ref r →
    ∃ s, q.sym.shape σ = some s ∧ s.Fits r
  | _, .root n h, _, ht, r, hr => by
    cases ht
    cases hr
    refine ⟨⟨n, []⟩, rfl, rfl, ?_⟩
    show FitsL [] (Path.nil (T := _)).labels
    rw [Path.labels_nil]
    trivial
  | _, .alias (R := R) i, _, ht, r, hr => by
    cases ht
    simp only [Tm.denote] at hr
    split at hr
    · rename_i r' hr'
      cases hr
      refine ⟨⟨r.root, r.path.labels.map some ++ []⟩, ?_, rfl, ?_⟩
      · show ((TEnv.get i σ.env : Option (SRef C (.ref R))).map _).map _ = _
        rw [hr']
        rfl
      · rw [List.append_nil]; exact (fitsL_some _ _).2 rfl
    · cases hr
  | _, .field b f h, _, ht, r, hr => by
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 (show b.tm.map _ = some _ from ht)
    change ObsLoc.app (t'.denote σ) (Path.field h .nil) = .ref r at hr
    cases hd : t'.denote σ with
    | dangling => rw [hd] at hr; cases hr
    | ref r' =>
      rw [hd] at hr
      cases hr
      exact fits_snoc (st := .field f) (b := .field f)
        (by rw [Path.labels_field, Path.labels_nil]) (fun _ h => by cases h; rfl)
        (LocPat.tm_fits σ b ht' r' hd)
  | _, .index it b i, _, ht, r, hr => by
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 (show b.tm.map _ = some _ from ht)
    change ObsLoc.app (t'.denote σ) (Path.index it ((i.lower.denote σ).getD _)) = .ref r at hr
    rw [Simple.denote_lowerT] at hr
    cases hd : t'.denote σ with
    | dangling => rw [hd] at hr; cases hr
    | ref r' =>
      rw [hd] at hr
      cases hr
      refine fits_snoc (st := stepOf it i) (Path.labels_index it (i.evalT σ)) ?_
        (LocPat.tm_fits σ b ht' r' hd)
      exact stepAt_sound (σ₀ := σ) it (i := some i) fun s hs => by cases hs; rfl
  | _, .all .., _, ht, _, _ => by cases ht

/-! ## The conditions two locations part under -/

section Cond

variable {Δ : Ctx}

/-- What makes two steps the same: `none` where they part in every state, the
equation of the keys where the state decides, nothing where they are the same
or `[*]`. -/
def Step.same (d e : Step C Δ) : Option (List (Fml C Δ)) :=
  if d.parts e then none else if d.le e then some [] else
    match d, e with
    | .key p k, .key p' k' =>
      if h : p = p' then some [.eq k'.lower (Tm.castV h k.lower)] else some []
    | .idx k, .idx k' => some [.eq k'.lower k.lower]
    | _, _ => some []

/-- What makes one step list go through another. -/
def Step.sameAll : List (Step C Δ) → List (Step C Δ) → Option (List (Fml C Δ))
  | d :: ds, e :: es => (d.same e).bind fun fs => (Step.sameAll ds es).map (fs ++ ·)
  | _, _ => some []

/-- What makes two locations share storage: `c = to` for `balances[to]` and
`balances[c]`. -/
def Sym.same (d e : Sym C Δ) : Option (List (Fml C Δ)) :=
  match d.base, e.base with
  | .root r, .root r' => if r = r' then Step.sameAll d.steps e.steps else none
  | .alias R i, .alias R' j =>
    if (Base.alias (C := C) R i).same (.alias R' j) then Step.sameAll d.steps e.steps else some []
  | _, _ => some []

theorem holds_conj (τ : State C Δ) : (fs : List (Fml C Δ)) →
    (holds τ (Fml.conj fs) ↔ ∀ f ∈ fs, holds τ f)
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => trivial⟩
  | [φ] => by simp only [Fml.conj, List.mem_singleton, forall_eq]
  | φ :: ψ :: fs => by
    show holds τ φ ∧ holds τ (Fml.conj (ψ :: fs)) ↔ _
    rw [holds_conj τ (ψ :: fs), List.forall_mem_cons (a := φ)]

variable {τ : State C Δ}

theorem Step.same_sound {d e : Step C Δ}
    (h : ¬ ∃ fs, d.same e = some fs ∧ ∀ f ∈ fs, holds τ f) :
    ∃ x y, d.label τ = some x ∧ e.label τ = some y ∧ x ≠ y := by
  unfold Step.same at h
  split at h
  · rename_i hp; exact Step.parts_sound hp
  · split at h
    · exact (h ⟨[], rfl, fun _ h => by cases h⟩).elim
    · split at h
      · rename_i p k p' k' _ _
        split at h
        · rename_i hpp
          subst hpp
          refine ⟨_, _, rfl, rfl, fun he => h ⟨_, rfl, fun f hf => ?_⟩⟩
          cases List.mem_singleton.1 hf
          show k'.lower.denote τ = k.lower.denote τ
          rw [Simple.denote_lowerT, Simple.denote_lowerT]
          injection he with he
          exact congrArg some (eq_of_heq (Sigma.mk.inj he).2).symm
        · exact (h ⟨[], rfl, fun _ h => by cases h⟩).elim
      · rename_i k k' _ _
        refine ⟨_, _, rfl, rfl, fun he => h ⟨_, rfl, fun f hf => ?_⟩⟩
        cases List.mem_singleton.1 hf
        show k'.lower.denote τ = k.lower.denote τ
        rw [Simple.denote_lowerT, Simple.denote_lowerT]
        injection he with he
        exact congrArg some he.symm
      · exact (h ⟨[], rfl, fun _ h => by cases h⟩).elim

theorem Step.sameAll_sound : (ds es : List (Step C Δ)) →
    (¬ ∃ fs, Step.sameAll ds es = some fs ∧ ∀ f ∈ fs, holds τ f) →
    PartsS (ds.map (Step.label τ)) (es.map (Step.label τ))
  | [], _, h => (h ⟨[], rfl, fun _ h => by cases h⟩).elim
  | _ :: _, [], h => (h ⟨[], rfl, fun _ h => by cases h⟩).elim
  | d :: ds, e :: es, h => by
    by_cases h₁ : ∃ fs, d.same e = some fs ∧ ∀ f ∈ fs, holds τ f
    · refine .inr (Step.sameAll_sound ds es fun ⟨gs, hg, hgs⟩ => h ?_)
      obtain ⟨fs, hf, hfs⟩ := h₁
      refine ⟨fs ++ gs, ?_, fun f hf => (List.mem_append.1 hf).elim (hfs f) (hgs f)⟩
      show (d.same e).bind _ = _
      rw [hf, Option.bind_some, hg]
      rfl
    · exact .inl (Step.same_sound h₁)

/-- Where the conditions of `Sym.same` fail, the two locations share no
storage. -/
theorem Sym.same_sound {d e : Sym C Δ}
    (h : ¬ ∃ fs, d.same e = some fs ∧ ∀ f ∈ fs, holds τ f) {s t : Shape}
    (hs : d.shape τ = some s) (ht : e.shape τ = some t) : s.Disjoint t := by
  obtain ⟨db, ds⟩ := d
  obtain ⟨eb, es⟩ := e
  have no : ¬ ¬ ∃ fs, (some [] : Option (List (Fml C Δ))) = some fs ∧ ∀ f ∈ fs, holds τ f :=
    fun h => h ⟨[], rfl, fun _ h => by cases h⟩
  unfold Sym.same at h
  cases db with
  | root r =>
    cases eb with
    | alias => exact (no h).elim
    | root r' =>
      cases hs
      cases ht
      dsimp only at h
      split at h
      · exact .inr (Step.sameAll_sound ds es h)
      · rename_i hne; exact .inl hne
  | alias T i =>
    cases eb with
    | root => exact (no h).elim
    | alias T' j =>
      dsimp only at h
      split at h
      · rename_i hb
        rw [Base.same_sound hb] at hs
        unfold Sym.shape at hs ht
        dsimp only at hs ht
        cases hbs : (Base.alias T' j : Base C Δ).shape τ with
        | none => rw [hbs] at hs; cases hs
        | some b =>
          rw [hbs] at hs ht
          cases hs
          cases ht
          exact .inr (partsS_append_left b.steps (Step.sameAll_sound ds es h))
      · exact (no h).elim

theorem Shape.Disjoint.apart {s t : Shape} (h : s.Disjoint t) {U : Ty} {r : SRef C U}
    (hr : t.Fits r) : s.Apart r := by
  rcases h with h | h
  · exact .inl fun e => h (e.trans hr.1.symm)
  · exact .inr (parts_of_covers h (covers_of_fits hr.2))
where
  covers_of_fits : {s : List (Option Selector)} → {l : List Selector} → FitsL s l → CoversL s l
    | [], _, _ => trivial
    | _ :: _, [], h => h.elim
    | _ :: _, _ :: _, h => ⟨h.1, covers_of_fits h.2⟩

end Cond

end Solidity.CallFrames
