import Solidity.Calculus.CallFrames.Contract
import Solidity.Calculus.CallFrames.Reads

/-!
# The frame facts of a location set

`keep A args qs` is the frame fact of `useContractFrame_of_valid` at the caller's
locations `qs`, KeY's `selectOfAnon` at each: past `deposit(a, v);`,
`assignable balances[to]`, the location `balances[c]` is where it was,

```
  ¬ (c = to) → find(storage, balances[c]) = find(old, balances[c])
```

the parameter `to` read at the argument.  The keys are compared by the
formula where no state decides them; two roots, two members or two literal
keys need no condition, and a location no key parts from `A` has no fact.
An array's location gives its length, `len(storage, xs) = len(old, xs)`, which
a write of an entry `xs[i]` keeps too.

A storage parameter's locations are read at the argument's:
`assignable p.age` of `birthday(persons[i])` is `persons[i].age`.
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

/-! ## The locations of a call -/

section Call

variable {Γ ps : Ctx}

/-- The parameters, read past the call. -/
def pastP (ps Γ : Ctx) : Thin ps (Olds ++ (ps ++ Γ)) :=
  .drop (.drop (Thin.atop ps Γ))

/-- The caller's locals, read past the call. -/
def pastG (ps Γ : Ctx) : Thin Γ (Olds ++ (ps ++ Γ)) := Thin.ofExt (Ext.append Γ (Olds ++ ps))

/-- A location of the callee past the call: its keys read the parameters, a
storage parameter is the argument's location where that is known. -/
def Sym.at (args : Args C Γ ps) (d : Sym C ps) : Sym C (Olds ++ (ps ++ Γ)) :=
  match d.base with
  | .root r => ⟨.root r, d.steps.map (Step.wk (pastP ps Γ))⟩
  | .alias _ i =>
    match (AbsEnv.get i (absArgs (AbsEnv.self C Γ) args) : Option (Sym C Γ)) with
    | some y => ⟨y.base.wk (pastG ps Γ), y.steps.map (Step.wk (pastG ps Γ)) ++
        d.steps.map (Step.wk (pastP ps Γ))⟩
    | none => d.wk (pastP ps Γ)

/-- The state past a call from `σ` that leaves the storage `st`. -/
abbrev pastSt (σ : State C Γ) (a : TEnv C σ.H ps) (st : Storage C) :
    State C (Olds ++ (ps ++ Γ)) :=
  (σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance

theorem pastSt_G (σ : State C Γ) (a : TEnv C σ.H ps) (st : Storage C) :
    (pastSt σ a st).thin (pastG ps Γ) = σ.withStorage st := by
  refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl rfl
  show TEnv.thin (Thin.ofExt (Ext.append Γ (Olds ++ ps)))
    (TEnv.olds σ.net σ.storage (TEnv.append ps a σ.env)) = σ.env
  rw [TEnv.thin_ofExt]
  exact TEnv.drop_append ps a σ.env

theorem pastSt_P (σ : State C Γ) (a : TEnv C σ.H ps) (st : Storage C) :
    (pastSt σ a st).thin (pastP ps Γ) = (σ.withEnv a).withStorage st := by
  refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl rfl
  exact TEnv.thin_atop_append ps a σ.env

/-- A location's shape reads the locals and the transaction only. -/
theorem Sym.shape_withStorage {Δ : Ctx} (σ : State C Δ) (st : Storage C) (y : Sym C Δ) :
    y.shape (σ.withStorage st) = y.shape σ := by
  have hl : ∀ d : Step C Δ, d.label (σ.withStorage st) = d.label σ := by
    intro d
    cases d with
    | field | any => rfl
    | key p k => cases k <;> rfl
    | idx k => cases k <;> rfl
  obtain ⟨b, ds⟩ := y
  unfold Sym.shape
  dsimp only
  rw [show ds.map (Step.label (σ.withStorage st)) = ds.map (Step.label σ) from
    List.map_congr_left fun d _ => hl d]
  cases b <;> rfl

/-- A shape `s` no larger than `s'`: apart from what `s'` is apart from. -/
def Shape.Within (s s' : Shape) : Prop :=
  s'.steps.length = s.steps.length ∧
    (∀ {U : Ty} (r : SRef C U), s'.Apart r → s.Apart r)

theorem parts_fits (t : List (Option Selector)) : {u : List (Option Selector)} →
    {l m : List Selector} → FitsL u l → PartsL (u ++ t) m → PartsL (l.map some ++ t) m
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | a :: u, x :: l, y :: m, h, hp => by
    rcases hp with hp | hp
    · refine .inl fun hh => hp fun z hz => ?_
      rw [h.1 z hz]
      exact hh x rfl
    · exact .inr (parts_fits t h.2 hp)

theorem length_of_fits : {u : List (Option Selector)} → {l : List Selector} → FitsL u l →
    u.length = l.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => congrArg (· + 1) (length_of_fits h.2)

/-- The callee's location is within its reading past the call. -/
theorem Sym.at_sound (args : Args C Γ ps) (d : Sym C ps) {σ : State C Γ} {a : TEnv C σ.H ps}
    (ha : args.evalT σ = .ok a) (st : Storage C) {s : Shape}
    (hs : d.shape (σ.withEnv a) = some s) :
    ∃ s', (d.at args).shape (pastSt σ a st) = some s' ∧ Shape.Within (C := C) s s' := by
  have hP : ∀ y : Sym C ps, (y.wk (pastP ps Γ)).shape (pastSt σ a st) =
      y.shape (σ.withEnv a) := fun y => by
    rw [Sym.shape_wk, pastSt_P, Sym.shape_withStorage]
  obtain ⟨b, ds⟩ := d
  cases b with
  | root r => exact ⟨s, (hP ⟨.root r, ds⟩).trans hs, rfl, fun _ h => h⟩
  | alias R i =>
    unfold Sym.at
    dsimp only
    split
    · rename_i y hy
      have hag := absArgs_sound (σ₀ := σ) ⟨rfl, rfl⟩ (Agree.self σ) args ha
      cases hr : (TEnv.get i a : Option (SRef C (.ref R))) with
      | none =>
        change ((TEnv.get i a : Option (SRef C (.ref R))).map _).map _ = some s at hs
        rw [hr] at hs
        cases hs
      | some r =>
        obtain ⟨u, hu, hur, huf⟩ := hag.get i y r hy hr
        change ((TEnv.get i a : Option (SRef C (.ref R))).map _).map _ = some s at hs
        rw [hr] at hs
        cases hs
        have hu' : (y.wk (pastG ps Γ)).shape (pastSt σ a st) = some u := by
          rw [Sym.shape_wk, pastSt_G, Sym.shape_withStorage, hu]
        have hl : (ds.map (Step.wk (pastP ps Γ))).map (Step.label (pastSt σ a st)) =
            ds.map (Step.label (σ.withEnv a)) := by
          have h0 := hP ⟨.root "", ds⟩
          injection h0 with h0
          injection h0
        refine ⟨⟨u.root, u.steps ++ ds.map (Step.label (σ.withEnv a))⟩, ?_, ?_, ?_⟩
        · unfold Sym.shape Sym.wk at hu'
          unfold Sym.shape
          dsimp only at hu' ⊢
          cases hbs : (y.base.wk (pastG ps Γ)).shape (pastSt σ a st) with
          | none => rw [hbs] at hu'; cases hu'
          | some b' =>
            rw [hbs] at hu'
            cases hu'
            simp only [Option.map_some, List.map_append, hl, List.append_assoc]
        · simp only [List.length_append, List.length_map, length_of_fits huf]
        · intro U x hx
          rcases hx with hx | hx
          · exact .inl fun e => hx (hur.trans e)
          · exact .inr (parts_fits _ huf hx)
    · exact ⟨s, (hP ⟨.alias R i, ds⟩).trans hs, rfl, fun _ h => h⟩

/-! ## The facts -/

/-- `d` is a step below `e`, on the same base: `values[i]` below `values`. -/
def Sym.below {Δ : Ctx} (d e : Sym C Δ) : Bool :=
  d.base.same e.base && decide (e.steps.length < d.steps.length)

theorem length_of_covers : {s : List (Option Selector)} → {l : List Selector} → CoversL s l →
    s.length ≤ l.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => Nat.succ_le_succ (length_of_covers h.2)

/-- A location below another is longer in every state. -/
theorem Sym.below_length {Δ : Ctx} {τ : State C Δ} {d e : Sym C Δ} (h : d.below e = true)
    {s t : Shape} (hs : d.shape τ = some s) (ht : e.shape τ = some t) :
    t.steps.length < s.steps.length := by
  obtain ⟨db, ds⟩ := d
  obtain ⟨eb, es⟩ := e
  simp only [Sym.below, Bool.and_eq_true, decide_eq_true_eq] at h
  cases Base.same_sound h.1
  unfold Sym.shape at hs ht
  dsimp only at hs ht
  cases hb : db.shape τ with
  | none => rw [hb] at hs; cases hs
  | some b =>
    rw [hb] at hs ht
    cases hs
    cases ht
    simp only [List.length_append, List.length_map]
    exact Nat.add_lt_add_left h.2 _

/-- The snapshot `old`, past the call. -/
def oldTm (ps Γ : Ctx) : Tm C (Olds ++ (ps ++ Γ)) .st := .pvS (.there .here)

/-- What a location is past the call against before: a word its value, an
array its length. -/
def sameAt : {T : Ty} → Tm C (Olds ++ (ps ++ Γ)) (.path T) → Option (Fml C (Olds ++ (ps ++ Γ)))
  | .prim _, q => some (.eq (.app2 .find (.app0 .storage) q) (.app2 .find (oldTm ps Γ) q))
  | .ref (.array _), q => some (.eq (.app2 .len (.app0 .storage) q) (.app2 .len (oldTm ps Γ) q))
  | _, _ => none

/-- `φ` where every location of `ds` parts from `e`: `¬ (c = to) → φ`;
`none` where one never does. -/
def unlessSame (e : Sym C (Olds ++ (ps ++ Γ))) (φ : Fml C (Olds ++ (ps ++ Γ))) :
    List (Sym C (Olds ++ (ps ++ Γ))) → Option (Fml C (Olds ++ (ps ++ Γ)))
  | [] => some φ
  | d :: ds => (unlessSame e φ ds).bind fun ψ =>
    match d.same e with
    | none => some ψ
    | some [] => none
    | some fs => some (.imp (.not (Fml.conj fs)) ψ)

/-- The locations of `ds` a word's value or an array's length at `e` must part
from: all, but for an array's length those a step below it. -/
def against (T : Ty) (e : Sym C (Olds ++ (ps ++ Γ))) (ds : List (Sym C (Olds ++ (ps ++ Γ)))) :
    List (Sym C (Olds ++ (ps ++ Γ))) :=
  match T with
  | .ref (.array _) => ds.filter fun d => !d.below e
  | _ => ds

/-- **The frame fact at the caller's location `q`**: `¬ (c = to) →
find(storage, balances[c]) = find(old, balances[c])` for `assignable
balances[to]`, `len(storage, values) = len(old, values)` for `assignable
values[i]`; `none` where the keys do not part `q` from `A`, or `q` is not a
word or an array. -/
def keepAt (A : LocSet C ps) (args : Args C Γ ps) {T : Ty} (q : LocPat C Γ T) :
    Option (Fml C (Olds ++ (ps ++ Γ))) :=
  q.tm.bind fun t => (sameAt (t.wk (pastG ps Γ))).bind fun φ =>
    unlessSame (q.sym.wk (pastG ps Γ)) φ
      (against T (q.sym.wk (pastG ps Γ)) (A.syms.map (Sym.at args)))

/-- **The frame facts at the caller's locations `qs`**, those that have one
(`keeps`). -/
def keep (A : LocSet C ps) (args : Args C Γ ps) (qs : LocSet C Γ) :
    Fml C (Olds ++ (ps ++ Γ)) :=
  Fml.conj (qs.filterMap fun q => keepAt A args q.2)

/-- Every location of `qs` has a frame fact. -/
def keeps (A : LocSet C ps) (args : Args C Γ ps) (qs : LocSet C Γ) : Bool :=
  qs.all fun q => (keepAt A args q.2).isSome

/-- Two storages with the same value at a word have the same word there. -/
theorem word_of_find {st st' : Storage C} {p : PrimTy} {r : SRef C (.prim p)}
    (h : st'.find r = st.find r) : st'.obs.word (.ref r) = st.obs.word (.ref r) := by
  have h1 := congrArg (fun o : TVal (.prim p) => o.word .nil) (Storage.obs_find st' r)
  have h2 := congrArg (fun o : TVal (.prim p) => o.word .nil) (Storage.obs_find st r)
  rw [h] at h1
  simp only [Obs.find_word] at h1 h2
  rw [show (ObsLoc.app (SLoc.ref r) .nil : SLoc C _) = .ref r from
    congrArg SLoc.ref (SRef.append_nil r)] at h1 h2
  exact h1.trans h2.symm

/-- Two storages with an array of one size at a location have one length
there. -/
theorem len_of_size {st st' : Storage C} {E : Ty} {r : SRef C (.ref (.array E))}
    (h : (st'.find r).map size = (st.find r).map size) :
    st'.obs.len (.ref r) = st.obs.len (.ref r) := by
  have key : ∀ s : Storage C, s.obs.len (.ref r) = ((s.find r).map size).getD 0 := fun s => by
    have h1 := congrArg (fun o : TVal _ => o.len .nil) (Storage.obs_find s r)
    simp only [Obs.find_len] at h1
    rw [show (ObsLoc.app (SLoc.ref r) .nil : SLoc C _) = .ref r from
      congrArg SLoc.ref (SRef.append_nil r)] at h1
    rw [h1]
    cases s.find r with
    | none => rfl
    | some v => cases v; rfl
  rw [key, key, h]

/-- A location's term is the same in every storage: its keys are locals,
literals and values of the environment. -/
theorem LocPat.tm_withStorage {Γ : Ctx} (σ : State C Γ) (st : Storage C) :
    {T : Ty} → (q : LocPat C Γ T) → {t : Tm C Γ (.path T)} → q.tm = some t →
    t.denote (σ.withStorage st) = t.denote σ
  | _, .root .., _, h => by cases h; rfl
  | _, .alias (R := R) i, _, h => by
    cases h
    simp only [Tm.denote]
    rw [show (TEnv.get i (σ.withStorage st).env : Option (SRef C (.ref R))) =
      TEnv.get i σ.env from rfl]
    cases (TEnv.get i σ.env : Option (SRef C (.ref R))) <;> rfl
  | _, .field b _ _, _, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Tm.denote, LocPat.tm_withStorage σ st b hu]
    rfl
  | _, .index it b i, _, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    have hi : i.lower.denote (σ.withStorage st) = i.lower.denote σ := by
      rw [Simple.denote_lowerT, Simple.denote_lowerT]; cases i <;> rfl
    simp only [Tm.denote, LocPat.tm_withStorage σ st b hu, hi]
    cases it <;> rfl
  | _, .all .., _, h => by cases h

theorem unlessSame_sound {e : Sym C (Olds ++ (ps ++ Γ))} {φ : Fml C (Olds ++ (ps ++ Γ))}
    {τ : State C (Olds ++ (ps ++ Γ))} : (ds : List (Sym C (Olds ++ (ps ++ Γ)))) →
    {ψ : Fml C (Olds ++ (ps ++ Γ))} → unlessSame e φ ds = some ψ →
    ((∀ d ∈ ds, ∀ s t, d.shape τ = some s → e.shape τ = some t → s.Disjoint t) → holds τ φ) →
    holds τ ψ
  | [], _, h, k => by cases h; exact k fun _ h => by cases h
  | d :: ds, ψ, h, k => by
    obtain ⟨χ, hχ, h⟩ := Option.bind_eq_some_iff.1 (show (unlessSame e φ ds).bind _ = some ψ from h)
    have rest : (∀ s t, d.shape τ = some s → e.shape τ = some t → s.Disjoint t) → holds τ χ :=
      fun hd => unlessSame_sound ds hχ fun hds =>
        k fun d' hd' => (List.mem_cons.1 hd').elim (fun e => e ▸ hd) (hds d')
    split at h
    · rename_i hn
      cases h
      refine rest fun s t hs ht => Sym.same_sound ?_ hs ht
      rintro ⟨fs, hf, _⟩
      rw [hn] at hf
      cases hf
    · cases h
    · rename_i fs _ hf
      cases h
      intro hne
      refine rest fun s t hs ht => Sym.same_sound ?_ hs ht
      rintro ⟨gs, hg, hgs⟩
      rw [hf] at hg
      cases hg
      exact hne ((holds_conj τ _).2 hgs)

/-- **The frame facts are facts of the frame** (`selectOfAnon`): past every
call framed by `A`, each location of `qs` the keys part from `A` is where it
was. -/
theorem keepAt_frame {A : LocSet C ps} {args : Args C Γ ps} {T : Ty} {q : LocPat C Γ T}
    {F : Fml C (Olds ++ (ps ++ Γ))} (h : keepAt A args q = some F) : FrameFact A args F := by
  intro σ a ha st hst
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨φ, hφ, h⟩ := Option.bind_eq_some_iff.1 h
  refine unlessSame_sound (τ := pastSt σ a st) _ h fun hd => ?_
  have hq : (t.wk (pastG ps Γ)).denote (pastSt σ a st) = t.denote (σ.withStorage st) := by
    rw [Tm.denote_wk, pastSt_G]
  -- a location of `A` and `q` past the call, as shapes
  have hsh : ∀ r, t.denote (σ.withStorage st) = .ref r → ∀ s ∈ A.shapes (σ.withEnv a),
      ∃ d ∈ A.syms.map (Sym.at args), ∃ s' u, d.shape (pastSt σ a st) = some s' ∧
        (q.sym.wk (pastG ps Γ)).shape (pastSt σ a st) = some u ∧ u.Fits r ∧
        Shape.Within (C := C) s s' := by
    intro r hr s hs
    obtain ⟨d, hdA, hds⟩ := List.mem_filterMap.1 hs
    obtain ⟨s', hs', hw⟩ := Sym.at_sound args d ha st hds
    obtain ⟨u, hu, hur⟩ := LocPat.tm_fits (σ.withStorage st) q ht r hr
    exact ⟨_, List.mem_map.2 ⟨d, hdA, rfl⟩, s', u, hs', by rw [Sym.shape_wk, pastSt_G, hu], hur, hw⟩
  generalize q.sym.wk (pastG ps Γ) = e at hsh hd
  clear h ht
  match T, t, φ, hφ, hq, hsh, hd with
  | .prim p, t, _, hφ, hq, hsh, hd =>
    cases hφ
    show some (st.obs.word ((t.wk (pastG ps Γ)).denote (pastSt σ a st))) =
      some (σ.storage.obs.word ((t.wk (pastG ps Γ)).denote (pastSt σ a st)))
    rw [hq]
    cases hr : t.denote (σ.withStorage st) with
    | dangling => rfl
    | ref r =>
      refine congrArg some (word_of_find (hst.find r fun s hs => ?_))
      obtain ⟨d, hdA, s', u, hs', hu, hur, _, hw⟩ := hsh r hr s hs
      exact hw r ((hd d hdA s' u hs' hu).apart hur)
  | .ref (.array E), t, _, hφ, hq, hsh, hd =>
    cases hφ
    show lenW (st.obs.len ((t.wk (pastG ps Γ)).denote (pastSt σ a st))) =
      lenW (σ.storage.obs.len ((t.wk (pastG ps Γ)).denote (pastSt σ a st)))
    rw [hq]
    cases hr : t.denote (σ.withStorage st) with
    | dangling => rfl
    | ref r =>
      refine congrArg lenW (len_of_size (hst.size r fun s hs => ?_))
      obtain ⟨d, hdA, s', u, hs', hu, hur, hl, hw⟩ := hsh r hr s hs
      cases hb : d.below e with
      | true =>
        intro hc
        have h₁ := Sym.below_length hb hs' hu
        have h₂ := length_of_covers hc.2
        rw [hl, length_of_fits hur.2] at h₁
        exact absurd h₂ (Nat.not_le.2 h₁)
      | false =>
        refine (hw r ((hd d (List.mem_filter.2 ⟨hdA, ?_⟩) s' u hs' hu).apart hur)).not_covers
        rw [hb]; rfl
  | .ref (.mapping _ _), _, _, hφ, _, _, _ | .ref (.struct _), _, _, hφ, _, _, _
  | .ref (.fixed _ _), _, _, hφ, _, _, _ => cases hφ

/-- **The frame facts at `qs` are a frame fact**: what `useContractFrame_of_valid`
assumes. -/
theorem keep_frame (A : LocSet C ps) (args : Args C Γ ps) (qs : LocSet C Γ) :
    FrameFact A args (keep A args qs) := by
  intro σ a ha st hst
  refine (holds_conj _ _).2 fun F hF => ?_
  obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 hF
  exact keepAt_frame hq σ a ha st hst

/-- **The value of a location outside the frame is outside it**:
`balances[c] == b` past `deposit(a, v);`, `assignable balances[to]`, where `c`
is not `a`.  `v` is any value no storage changes, a local or a literal. -/
theorem OutsideAt.loc {A : LocSet C ps} {args : Args C Γ ps} {σ : State C Γ} {p : PrimTy}
    {q : LocPat C Γ (.prim p)} {t : Tm C Γ (.path (.prim p))} (ht : q.tm = some t)
    {v : Tm C Γ (.val p)} (hv : ∀ st, v.denote (σ.withStorage st) = v.denote σ)
    (h : ∀ a : TEnv C σ.H ps, args.evalT σ = .ok a → ∀ r, t.denote σ = .ref r →
      Outside (A.shapes (σ.withEnv a)) r) :
    OutsideAt A args (.eq (.app2 .find (.app0 .storage) t) v) σ := by
  intro a ha st hst hψ
  rw [holds_eq] at hψ ⊢
  rw [hv, ← hψ]
  show some (st.obs.word (t.denote (σ.withStorage st))) = some (σ.storage.obs.word (t.denote σ))
  rw [LocPat.tm_withStorage σ st q ht]
  cases hr : t.denote σ with
  | dangling => rfl
  | ref r => exact congrArg some (word_of_find (hst.find r (h a ha r hr)))

end Call

end Solidity.CallFrames
