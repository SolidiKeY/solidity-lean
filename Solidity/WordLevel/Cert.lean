import Solidity.WordLevel.Pipeline
import Solidity.Goals.WordLevel

/-!
# Word-level pilot: the composed certificate

`Goals.wordLevelPipeline`: a `Roadmap.Cert` of each pass (`certA` from
Pass A's simulation, `certB` from Pass B's), composed by `Cert.comp`.  What
the packaging adds: the view's observation of a related machine is the typed
one (`physTrees_rel`), `Rel` is functional in the typed storage on the
fragment (`rel_functional`, so `decode` returns the represented storage),
every typed storage has a clean machine representing it (`encode`), and
every clean view machine is an EVM machine's (`ofPhys`).
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views
open Semantics (structDef)

variable {C : Contract}

/-! ## The observation -/

theorem physTrees_rel (G : Geometry) (P : Params) (m : Phys) :
    ∀ {fs : List (Name × Ty)} (σ : SFields fs) (s : Nat),
      (∀ (T : Ty) (i : Pos fs T),
        (Ty.layout? T).bind (fun L => G.read P L ⟨.storage, (toWord (s + i.slot)).val, 0⟩ m) =
          SVal.tree? (SFields.at σ i)) →
      physTrees G P fs s m = SFields.trees σ
  | _, .nil, _, _ => rfl
  | _, @SFields.cons f T fs v rest, s, h => by
    simp only [physTrees, SFields.trees]
    have h0 := h T .here
    simp only [Pos.slot, Nat.add_zero, SFields.at] at h0
    rw [h0, physTrees_rel G P m rest (s + Ty.slots T) fun T' i => by
      have := h T' (.there i)
      simp only [Pos.slot, SFields.at, ← Nat.add_assoc] at this
      exact this]

/-! ## `Rel` is functional on the fragment -/

theorem PrimTy.word_inj : ∀ (p : PrimTy) (a b : p.Denote), PrimTy.word p a = PrimTy.word p b → a = b
  | .bool, a, b, h => by cases a <;> cases b <;> simp_all [PrimTy.word]
  | .uint, a, b, h => by
    have ha := a.2; have hb := b.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at ha hb
    simp only [PrimTy.word] at h
    exact Subtype.ext (by omega)
  | .int, ⟨x, hx⟩, ⟨y, hy⟩, h => by
    simp only [PrimTy.inRange, decide_eq_true_eq] at hx hy
    simp only [PrimTy.word] at h
    have e : ((2 : Int) ^ 256) = ((2 ^ 256 : Nat) : Int) := by simp only [Int.natCast_pow]; rfl
    have e' : ((2 ^ 255 : Nat) : Int) =
        57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
      rw [show (2 ^ 255 : Nat) =
        57896044618658097711785492504343953926634992332820282019728792003956564819968 from rfl]; rfl
    rw [e, two256] at h
    rw [e'] at hx hy
    apply Subtype.ext
    show x = y
    omega

theorem SFields.leaves_inj :
    ∀ {defs : List (Name × Ty)} (fs gs : SFields defs), defs.all (fun f => Ty.isPrim f.2) = true →
      SFields.leaves fs = SFields.leaves gs → fs = gs
  | _, .nil, .nil, _, _ => rfl
  | _, @SFields.cons _ T _ v rest, .cons w rest', hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    cases T with
    | ref _ => simp [Ty.isPrim] at hp
    | prim p =>
      cases v with
      | prim a =>
      cases w with
      | prim b =>
      obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp (SFields.leaves_isSome rest hp.2)
      obtain ⟨ts', hts'⟩ := Option.isSome_iff_exists.mp (SFields.leaves_isSome rest' hp.2)
      simp only [SFields.leaves, SVal.word?, hts, hts'] at h
      simp at h
      rw [PrimTy.word_inj p a b h.1, SFields.leaves_inj rest rest' hp.2 (by rw [hts, hts', h.2])]

theorem SVal.tree?_inj {T : Ty} (hl : (Ty.layout? T).isSome = true) (x y : SVal T)
    (h : SVal.tree? x = SVal.tree? y) : x = y := by
  cases T with
  | prim p =>
    cases x with | prim a => cases y with | prim b =>
    simp only [SVal.tree?, Option.some.injEq, Tree.leaf.injEq] at h
    rw [PrimTy.word_inj p a b h]
  | ref R =>
    cases R with
    | struct n =>
      have hp : (structDef n).all (fun f => Ty.isPrim f.2) = true := by
        simp only [Ty.layout?] at hl; split at hl
        · assumption
        · cases hl
      cases x with | struct fs => cases y with | struct gs =>
      obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp (SFields.leaves_isSome fs hp)
      obtain ⟨ts', hts'⟩ := Option.isSome_iff_exists.mp (SFields.leaves_isSome gs hp)
      simp only [SVal.tree?, hts, hts', Option.map_some, Option.some.injEq, Tree.node.injEq] at h
      rw [SFields.leaves_inj fs gs hp (by rw [hts, hts', h])]
    | _ => simp [Ty.layout?] at hl

theorem SFields.ext_at : ∀ {fs : List (Name × Ty)} (σ σ' : SFields fs),
    (∀ (T : Ty) (i : Pos fs T), SFields.at σ i = SFields.at σ' i) → σ = σ'
  | _, .nil, .nil, _ => rfl
  | _, .cons v rest, .cons w rest', h => by
    have h0 := h _ .here
    simp only [SFields.at] at h0
    rw [h0, SFields.ext_at rest rest' fun T i => h T (.there i)]

theorem rel_functional (G : Geometry) (P : Params) (hf : Frag C) {σ σ' : Storage C} {m : Phys}
    (h : Rel G P C σ m) (h' : Rel G P C σ' m) : σ = σ' :=
  SFields.ext_at σ σ' fun T i =>
    SVal.tree?_inj (Frag.layout hf.1 hf.1 i) _ _ ((h T i).symm.trans (h' T i))

theorem decode_eq (G : Geometry) (P : Params) (hf : Frag C) {σ : Storage C} {m : Phys}
    (h : Rel G P C σ m) : decode G P C m = σ := by
  have hx : ∃ σ, Rel G P C σ m := ⟨σ, h⟩
  simp only [decode, dif_pos hx]
  exact rel_functional G P hf hx.choose_spec h

/-! ## Every typed storage has a machine -/

/-- The `k`-th member word of a struct of primitives. -/
def SFields.leafAt : {fs : List (Name × Ty)} → SFields fs → Nat → Nat
  | _, .nil, _ => 0
  | _, .cons v _, 0 => (SVal.word? v).getD 0
  | _, .cons _ rest, k + 1 => SFields.leafAt rest k

/-- The word of slot `k` of a value laid out from its first slot. -/
def SVal.cell {T : Ty} : SVal T → Nat → Nat
  | @SVal.prim p v, _ => PrimTy.word p v
  | .struct fs, k => SFields.leafAt fs k
  | _, _ => 0

/-- The word of slot `a` of state variables laid out from slot `s`. -/
def SFields.cellAt : {fs : List (Name × Ty)} → SFields fs → Nat → Nat → Nat
  | _, .nil, _, _ => 0
  | _, @SFields.cons _ T _ v rest, s, a =>
    if s ≤ a ∧ a < s + Ty.slots T then SVal.cell v (a - s) else SFields.cellAt rest (s + Ty.slots T) a

theorem SFields.leafAt_lt : ∀ {fs : List (Name × Ty)} (x : SFields fs) (k : Nat),
    SFields.leafAt x k < 2 ^ 256
  | _, .nil, _ => Nat.pow_pos (by decide)
  | _, .cons v _, 0 => by
    cases v with
    | prim y => exact PrimTy.word_lt _ y
    | _ => exact Nat.pow_pos (by decide)
  | _, .cons _ rest, k + 1 => SFields.leafAt_lt rest k

theorem SVal.cell_lt {T : Ty} (x : SVal T) (k : Nat) : SVal.cell x k < 2 ^ 256 := by
  cases x with
  | prim y => exact PrimTy.word_lt _ y
  | struct fs => exact SFields.leafAt_lt fs k
  | _ => exact Nat.pow_pos (by decide)

theorem SFields.cellAt_lt : ∀ {fs : List (Name × Ty)} (σ : SFields fs) (s a : Nat),
    SFields.cellAt σ s a < 2 ^ 256
  | _, .nil, _, _ => Nat.pow_pos (by decide)
  | _, .cons v rest, s, a => by
    simp only [SFields.cellAt]; split
    · exact SVal.cell_lt v _
    · exact SFields.cellAt_lt rest _ a

theorem SFields.cellAt_pos : ∀ {fs : List (Name × Ty)} {T : Ty} (σ : SFields fs) (i : Pos fs T)
    (s k : Nat), k < Ty.slots T → SFields.cellAt σ s (s + i.slot + k) = SVal.cell (SFields.at σ i) k
  | _, _, .cons v rest, .here, s, k, hk => by
    simp only [SFields.cellAt, Pos.slot, SFields.at, Nat.add_zero]
    rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega
  | _, _, @SFields.cons _ U _ v rest, .there i, s, k, hk => by
    simp only [SFields.cellAt, Pos.slot, SFields.at]
    rw [if_neg (by omega), show s + (Ty.slots U + i.slot) + k = (s + Ty.slots U) + i.slot + k by omega]
    exact SFields.cellAt_pos rest i _ k hk

/-- A clean machine whose root slots hold a typed storage. -/
def encode (σ : Storage C) : Evm.Machine :=
  { Evm.Machine.init with
    store := ⟨fun sl => match sl with
      | .root a => ⟨SFields.cellAt σ 0 a % Evm.W, Nat.mod_lt _ Evm.W_pos⟩
      | _ => ⟨0, Evm.W_pos⟩⟩ }

theorem encode_storage (σ : Storage C) (w : Roadmap.Word) :
    ((physOf (encode σ)).storage w).val = SFields.cellAt σ 0 w.val :=
  Nat.mod_eq_of_lt (SFields.cellAt_lt σ 0 w.val)

theorem cellsFrom_leaves :
    ∀ {defs : List (Name × Ty)} (fs : SFields defs) (a : Nat) (st : SlotView),
      defs.all (fun f => Ty.isPrim f.2) = true →
      (∀ k, k < defs.length → (st (toWord (a + k))).val = SFields.leafAt fs k) →
      SFields.leaves fs = some (cellsFrom defs a st)
  | _, .nil, _, _, _, _ => rfl
  | _, @SFields.cons _ T _ v rest, a, st, hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    cases T with
    | ref _ => simp [Ty.isPrim] at hp
    | prim p =>
      cases v with
      | prim y =>
      have ih := cellsFrom_leaves rest (a + 1) st hp.2 fun k hk => by
        have := h (k + 1) (by simp; omega)
        simpa only [SFields.leafAt, show a + (k + 1) = a + 1 + k by omega] using this
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, SFields.leafAt, SVal.word?, Option.getD_some] at h0
      simp [SFields.leaves, SVal.word?, ih, cellsFrom, h0]

variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
theorem encode_rel (hf : Frag C) (σ : Storage C) : Rel V.geometry P C σ (physOf (encode σ)) := by
  rw [rel_iff hg P hf.2]
  intro T i
  have hb := Pos.slot_add_le i
  have hl := Frag.layout hf.1 hf.1 i
  have hcell : ∀ k, k < Ty.slots T →
      ((physOf (encode σ)).storage (toWord (i.slot + k))).val = SVal.cell (SFields.at σ i) k := by
    intro k hk
    rw [encode_storage, toWord_val (by have := hf.2; simp only [slotSum] at hb; omega)]
    have := SFields.cellAt_pos σ i 0 k hk
    rwa [Nat.zero_add] at this
  cases T with
  | prim p =>
    have h0 := hcell 0 (by simp [Ty.slots, Ty.layout?, Layout.slots])
    simp only [Nat.add_zero] at h0
    simp only [viewAt, h0]
    generalize SFields.at σ i = x
    cases x; rfl
  | ref R =>
    cases R with
    | struct n =>
      have hp := struct_all_prim i rfl hf
      have hs := slots_struct hp
      simp only [viewAt, if_pos hp]
      generalize hx : SFields.at σ i = x at hcell
      cases x with
      | struct fs =>
        simp only [SVal.tree?]
        rw [cellsFrom_leaves fs i.slot _ hp fun k hk => by
          rw [hcell k (by omega)]; rfl]
        rfl
    | _ => simp [Ty.layout?] at hl

/-! ## The certificates -/

/-- A view machine as an EVM machine: its slot `w` the root slot `w`. -/
def ofPhys (m : Phys) : Evm.Machine :=
  { Evm.Machine.init with
    store := ⟨fun sl => match sl with
      | .root a => m.storage (toWord a)
      | _ => ⟨0, Evm.W_pos⟩⟩ }

theorem physOf_ofPhys {m : Phys} (h : Clean m) : physOf (ofPhys m) = m := by
  obtain ⟨st, tr, mem⟩ := m
  obtain ⟨ht, hm⟩ := h
  simp only at ht hm
  subst ht; subst hm
  simp only [physOf, ofPhys, Phys.mk.injEq, and_true]
  funext w
  exact Fin.ext (congrArg (fun x => (st x).val) (toWord_self w))

theorem physOf_clean (e : Evm.Machine) : Clean (physOf e) := ⟨rfl, rfl⟩

include hg in
/-- Pass A's two runs observe the same. -/
theorem semA_eq (hf : Frag C) (p : TStmt C) (m : Phys) (hm : (wordLang V.geometry P C).Allowed m)
    (r r' : Nat) :
    (typedLang C).sem p (decode V.geometry P C m) r =
      (wordLang V.geometry P C).sem (p.compile V.geometry P) m r' := by
  obtain ⟨⟨σ, hr⟩, _⟩ := hm
  rw [decode_eq V.geometry P hf hr]
  obtain ⟨ws, hws, hr'⟩ := TStmt.compile_run hg P hf p σ m (fun _ => 0) hr
  show constant _ r = constant _ r'
  simp only [hws, Option.map_some]
  rw [physTrees_rel V.geometry P ws.phys (p.run σ) 0 fun T i => by
    simpa only [Nat.zero_add, rootLoc] using hr' T i]
  rfl

include hg in
/-- Pass B's two runs observe the same. -/
theorem semB_eq (p : WStmt) (hp : p.Words) (e : Evm.Machine)
    (he : (evmLang V.geometry P C).Allowed e) (r r' : Nat) :
    (wordLang V.geometry P C).sem p (physOf e) r = (evmLang V.geometry P C).sem p.toEvm e r' := by
  obtain ⟨_, _, hm⟩ := he
  have hsim : SimB ⟨fun _ => 0, physOf e⟩ e := ⟨rfl, fun x => by rw [hm x]; rfl, fun _ => Nat.pow_pos (by decide)⟩
  obtain ⟨ws', e', hrun, hcode, hs', _⟩ := WStmt.toEvm_run hg P p hp _ e hsim
  have hev : Evm.run p.toEvm e = .ok e' 0 := by
    have := hcode []; simpa only [List.append_nil, Evm.exec_nil] using this
  show constant _ r = constant _ r'
  simp only [hrun, Option.map_some, hev, hs'.phys]
  rfl

include hg in
/-- **Pass A's certificate.** -/
noncomputable def certA (hf : Frag C) : Roadmap.Cert (passA V.geometry P C) where
  envSound _ _ := trivial
  envOnto σ _ := ⟨physOf (encode σ), ⟨⟨σ, encode_rel hg P hf σ⟩, physOf_clean _⟩,
    decode_eq V.geometry P hf (encode_rel hg P hf σ)⟩
  need _ _ _ r := r
  need_ok p _ m r hm _ _ _ := ⟨trivial, trivial, trivial, by
    show Roadmap.Prefix.Le ((typedLang C).sem p (decode V.geometry P C m) r)
      ((wordLang V.geometry P C).sem (p.compile V.geometry P) m r)
    rw [semA_eq hg P hf p m hm r r]; exact Roadmap.Prefix.Le.refl _⟩
  back p _ m r hm _ _ := ⟨r, trivial, trivial, by
    show Roadmap.Prefix.Le ((wordLang V.geometry P C).sem (p.compile V.geometry P) m r)
      ((typedLang C).sem p (decode V.geometry P C m) r)
    rw [semA_eq hg P hf p m hm r r]; exact Roadmap.Prefix.Le.refl _⟩

include hg in
/-- **Pass B's certificate.** -/
def certB : Roadmap.Cert (passB V.geometry P C) where
  envSound _ he := he.1
  envOnto m hm := ⟨ofPhys m, ⟨by rw [physOf_ofPhys hm.2]; exact hm, rfl, fun _ => rfl⟩,
    physOf_ofPhys hm.2⟩
  need _ _ _ r := r
  need_ok p hp e r he _ _ _ := ⟨trivial, trivial, trivial, by
    show Roadmap.Prefix.Le ((wordLang V.geometry P C).sem p (physOf e) r)
      ((evmLang V.geometry P C).sem p.toEvm e r)
    rw [semB_eq hg P p hp e he r r]; exact Roadmap.Prefix.Le.refl _⟩
  back p hp e r he _ _ := ⟨r, trivial, trivial, by
    show Roadmap.Prefix.Le ((evmLang V.geometry P C).sem p.toEvm e r)
      ((wordLang V.geometry P C).sem p (physOf e) r)
    rw [semB_eq hg P p hp e he r r]; exact Roadmap.Prefix.Le.refl _⟩

end Solidity.WordLevel

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Roadmap (Cert)

/-- **The word-level pipeline**: Pass A's and Pass B's certificates, and
their composition by `Cert.comp`. -/
theorem pipeline_correct : Solidity.Goals.wordLevelPipeline := by
  intro V hg P C hf
  let cA := certA hg P hf
  let cB : Cert (passB V.geometry P C) := certB hg P
  exact ⟨⟨cA⟩, ⟨cB⟩, fun p _ => TStmt.compile_words hg P hf p,
    ⟨cA.comp cB fun p _ => TStmt.compile_words hg P hf p⟩⟩

end Solidity.WordLevel
