import Solidity.Theory.Typed.Mem

/-!
# A heap over older objects

What a function allocates and copies does not depend on the objects older
than its own.  `Heap.Over n k h` says so of two heaps: `h` holds `n` older
objects, then those of `k`, each reference `n` further on.  Allocation
(`Heap.Over.alloc`), both deep copies at every depth
(`SVal.over_copyStToM`, `MVal.over_copyMToSt`) and an element's read and
write keep it.  So a copy read out of any heap is the copy read out of the
heap holding only what the function made, which the kernel can compute.
-/

namespace Solidity

open Semantics (structDef tyRank fieldsRank)

/-! ## The relation -/

variable {K H K' H' : HTy} {n : Nat}

/-- One slot value over the other: the same word, or a reference `n` on. -/
def MVal.Over (n : Nat) : (T : Ty) → MVal K T → MVal H T → Prop
  | .prim _, v, w => v = w
  | .ref R, r, s => (s : HRef H R).id = n + (r : HRef K R).id

/-- A struct's members over the other's. -/
def MFields.Over (n : Nat) : (fs : List (Name × Ty)) → MFields K fs → MFields H fs → Prop
  | [], _, _ => True
  | (_, T) :: fs, x, y => MVal.Over n T x.1 y.1 ∧ MFields.Over n fs x.2 y.2

/-- An array's elements over the other's. -/
def MVal.OverL (n : Nat) (E : Ty) : List (MVal K E) → List (MVal H E) → Prop
  | [], [] => True
  | v :: l, w :: l' => MVal.Over n E v w ∧ MVal.OverL n E l l'
  | _, _ => False

/-- An object over the other. -/
def MObj.Over (n : Nat) : (R : RefTy) → MObj K R → MObj H R → Prop
  | .struct s, o, o' => MFields.Over n (structDef s) o o'
  | .array E, o, o' => MVal.OverL n E (o : {l : List (MVal K E) // l.length < 2 ^ 256}).1
      (o' : {l : List (MVal H E) // l.length < 2 ^ 256}).1
  | .fixed E m, o, o' => MVal.OverL n E (o : {l : List (MVal K E) // l.length = m}).1
      (o' : {l : List (MVal H E) // l.length = m}).1
  | .mapping _ _, _, _ => True

/-- `h` holds `n` objects, then those of `k`, each over `k`'s. -/
structure Heap.Over (n : Nat) (k : Heap K) (h : Heap H) : Prop where
  len : H.length = n + K.length
  ty : ∀ {i : Nat} {R : RefTy}, K[i]? = some R → H[n + i]? = some R
  obj : ∀ {R : RefTy} (r : HRef K R) (s : HRef H R), s.id = n + r.id →
    MObj.Over n R (k.get r) (h.get s)

/-! ## Weakening -/

theorem MVal.Over.wk (e : K <+: K') (e' : H <+: H') : (T : Ty) → {v : MVal K T} →
    {w : MVal H T} → MVal.Over n T v w → MVal.Over n T (v.wk e) (w.wk e')
  | .prim _, _, _, h => h
  | .ref _, _, _, h => h

theorem MFields.Over.wk (e : K <+: K') (e' : H <+: H') : (fs : List (Name × Ty)) →
    {x : MFields K fs} → {y : MFields H fs} → MFields.Over n fs x y →
    MFields.Over n fs (x.wk e) (y.wk e')
  | [], _, _, _ => trivial
  | (_, T) :: fs, _, _, h => ⟨MVal.Over.wk e e' T h.1, MFields.Over.wk e e' fs h.2⟩

theorem MVal.OverL.wk (e : K <+: K') (e' : H <+: H') {E : Ty} : {l : List (MVal K E)} →
    {l' : List (MVal H E)} → MVal.OverL n E l l' →
    MVal.OverL n E (l.map (MVal.wk e E)) (l'.map (MVal.wk e' E))
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨MVal.Over.wk e e' E h.1, MVal.OverL.wk e e' h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem MObj.Over.wk (e : K <+: K') (e' : H <+: H') : (R : RefTy) → {o : MObj K R} →
    {o' : MObj H R} → MObj.Over n R o o' → MObj.Over n R (o.wk e) (o'.wk e')
  | .struct s, _, _, h => MFields.Over.wk e e' (structDef s) h
  | .array _, _, _, h => MVal.OverL.wk e e' h
  | .fixed _ _, _, _, h => MVal.OverL.wk e e' h
  | .mapping _ _, _, _, _ => trivial

/-! ## Allocation -/

/-- A fresh object over a fresh object. -/
theorem Heap.Over.alloc {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) {R : RefTy}
    {o : MObj K R} {o' : MObj H R} (ho : MObj.Over n R o o') :
    Heap.Over n (k.alloc o).1 (h.alloc o').1 ∧
      MVal.Over n (.ref R) (k.alloc o).2 (h.alloc o').2 := by
  refine ⟨⟨?_, ?_, ?_⟩, hk.len⟩
  · rw [List.length_append, List.length_append, hk.len, Nat.add_assoc]
  · intro i R' hi
    rcases Nat.lt_or_ge i K.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      have := hk.ty hi
      exact HTy.getElem?_of_prefix (List.prefix_append H [R]) this
    · rw [List.getElem?_append_right hge] at hi
      rw [List.getElem?_append_right (by rw [hk.len]; exact Nat.add_le_add_left hge n), hk.len,
        Nat.add_sub_add_left]
      exact hi
  · intro R' r s hs
    rcases Nat.lt_or_ge r.id K.length with hlt | hge
    · have hr := r.get?
      rw [List.getElem?_append_left hlt] at hr
      let r₀ : HRef K R' := ⟨r.id, hr⟩
      let s₀ : HRef H R' := ⟨s.id, by rw [hs]; exact hk.ty hr⟩
      have e₁ := Heap.keeps_alloc k o r₀
      have e₂ := Heap.keeps_alloc h o' s₀
      rw [show r = r₀.wk (List.prefix_append K [R]) from rfl,
        show s = s₀.wk (List.prefix_append H [R]) from rfl, e₁, e₂]
      exact MObj.Over.wk _ _ R' (hk.obj r₀ s₀ hs)
    · have hr := r.get?
      have hid : r.id = K.length := by
        have := (List.getElem?_eq_some_iff.mp hr).1
        rw [List.length_append] at this
        exact Nat.le_antisymm (Nat.le_of_lt_succ this) hge
      rw [hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hr
      obtain rfl : R = R' := Option.some.inj hr
      obtain ⟨i, hi⟩ := r
      obtain ⟨j, hj⟩ := s
      obtain rfl : i = K.length := hid
      obtain rfl : j = H.length := hs.trans hk.len.symm
      show MObj.Over n R ((k.alloc o).1.get (k.alloc o).2) ((h.alloc o').1.get (h.alloc o').2)
      rw [Heap.get_alloc, Heap.get_alloc]
      exact MObj.Over.wk _ _ R ho

theorem Grown.over_alloc {R : RefTy} {g : Grown K (MObj · R)} {g' : Grown H (MObj · R)}
    (hg : Heap.Over n g.heap g'.heap) (hv : MObj.Over n R g.val g'.val) :
    Heap.Over n g.alloc.heap g'.alloc.heap ∧
      MVal.Over n (.ref R) g.alloc.val g'.alloc.val :=
  hg.alloc hv

/-! ## Storage to memory -/

mutual
/-- **A storage value deep-copied into one heap is over its copy into the
other**, at every depth. -/
theorem SVal.over_copyStToM : {T : Ty} → (v : SVal T) → (hT : T.mapFree = true) →
    {K H : HTy} → {k : Heap K} → {h : Heap H} → Heap.Over n k h →
    Heap.Over n (v.copyStToM k hT).heap (v.copyStToM h hT).heap ∧
      MVal.Over n T (v.copyStToM k hT).val (v.copyStToM h hT).val
  | _, .prim _, _, _, _, _, _, hk => by
    rw [SVal.copyStToM_prim, SVal.copyStToM_prim]
    exact ⟨hk, rfl⟩
  | _, @SVal.struct s fs, hT, _, _, _, _, hk => by
    rw [SVal.copyStToM_struct, SVal.copyStToM_struct]
    have := SFields.over_copyStToM fs
      (mapFree_structDef s (by simpa only [Ty.mapFree, decide_eq_true_eq] using hT)) hk
    exact Grown.over_alloc this.1 this.2
  | _, .array e _ _, hT, _, _, _, _, hk => by
    rw [SVal.copyStToM_array, SVal.copyStToM_array]
    have := SVec.over_copyStToM e hT hk
    exact Grown.over_alloc this.1 this.2
  | _, .fixed e, hT, _, _, _, _, hk => by
    rw [SVal.copyStToM_fixed, SVal.copyStToM_fixed]
    have := SVec.over_copyStToM e hT hk
    exact Grown.over_alloc this.1 this.2
  | _, .map _ _, h, _, _, _, _, _ => absurd h Bool.false_ne_true

theorem SFields.over_copyStToM : {fs : List (Name × Ty)} → (x : SFields fs) →
    (hT : ∀ fT ∈ fs, fT.2.mapFree = true) →
    {K H : HTy} → {k : Heap K} → {h : Heap H} → Heap.Over n k h →
    Heap.Over n (x.copyStToM k hT).heap (x.copyStToM h hT).heap ∧
      MFields.Over n fs (x.copyStToM k hT).val (x.copyStToM h hT).val
  | _, .nil, _, _, _, _, _, hk => by
    rw [SFields.copyStToM_nil, SFields.copyStToM_nil]
    exact ⟨hk, trivial⟩
  | _, .cons v rest, hT, _, _, _, _, hk => by
    rw [SFields.copyStToM_cons, SFields.copyStToM_cons]
    have h₁ := SVal.over_copyStToM v (hT _ List.mem_cons_self) hk
    have h₂ := SFields.over_copyStToM rest (fun fT hm => hT fT (List.mem_cons_of_mem _ hm)) h₁.1
    exact ⟨h₂.1, MVal.Over.wk _ _ _ h₁.2, h₂.2⟩

theorem SVec.over_copyStToM : {E : Ty} → {m : Nat} → (l : SVec E m) → (hT : E.mapFree = true) →
    {K H : HTy} → {k : Heap K} → {h : Heap H} → Heap.Over n k h →
    Heap.Over n (l.copyStToM k hT).heap (l.copyStToM h hT).heap ∧
      MVal.OverL n E (l.copyStToM k hT).val.1 (l.copyStToM h hT).val.1
  | _, _, .nil, _, _, _, _, _, hk => by
    rw [SVec.copyStToM_nil, SVec.copyStToM_nil]
    exact ⟨hk, trivial⟩
  | _, _, .cons v rest, hT, _, _, _, _, hk => by
    rw [SVec.copyStToM_cons, SVec.copyStToM_cons]
    have h₁ := SVal.over_copyStToM v hT hk
    have h₂ := SVec.over_copyStToM rest hT h₁.1
    exact ⟨h₂.1, MVal.Over.wk _ _ _ h₁.2, h₂.2⟩
end

/-! ## Memory to storage -/

theorem MFields.over_copyBelow {m : Nat} {ih : (T : Ty) → tyRank T < m → MVal K T → SVal T}
    {ih' : (T : Ty) → tyRank T < m → MVal H T → SVal T}
    (hi : ∀ T hT v w, MVal.Over n T v w → ih T hT v = ih' T hT w) : (fs : List (Name × Ty)) →
    (hf : fieldsRank fs < m) → (x : MFields K fs) → (y : MFields H fs) → MFields.Over n fs x y →
    MFields.copyBelow m ih fs hf x = MFields.copyBelow m ih' fs hf y
  | [], _, _, _, _ => rfl
  | (_, T) :: fs, _, x, y, h => by
    show SFields.cons _ _ = SFields.cons _ _
    rw [hi T _ _ _ h.1, MFields.over_copyBelow hi fs _ x.2 y.2 h.2]

theorem MVal.OverL.length_eq {E : Ty} : {l : List (MVal K E)} → {l' : List (MVal H E)} →
    MVal.OverL n E l l' → l.length = l'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length_eq
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem MVal.OverL.map_eq {E : Ty} {α : Type} {f : MVal K E → α} {g : MVal H E → α}
    (hf : ∀ v w, MVal.Over n E v w → f v = g w) : {l : List (MVal K E)} →
    {l' : List (MVal H E)} → MVal.OverL n E l l' → l.map f = l'.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [List.map_cons, List.map_cons, hf _ _ h.1, h.2.map_eq hf]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem MVal.OverL.ofLen_eq {E : Ty} {f : MVal K E → SVal E} {g : MVal H E → SVal E}
    (hf : ∀ v w, MVal.Over n E v w → f v = g w) : (m : Nat) → (l : List (MVal K E)) →
    (l' : List (MVal H E)) → (h : l.length = m) → (h' : l'.length = m) → MVal.OverL n E l l' →
    SVec.ofLen f m l h = SVec.ofLen g m l' h'
  | 0, [], [], _, _, _ => rfl
  | m + 1, v :: l, w :: l', h, h', hl => by
    show SVec.cons _ _ = SVec.cons _ _
    rw [hf _ _ hl.1, MVal.OverL.ofLen_eq hf m l l' _ _ hl.2]
  | _ + 1, [], [], h, _, _ => absurd h (Nat.succ_ne_zero _).symm
  | _, [], _ :: _, _, _, h => h.elim
  | _, _ :: _, [], _, _, h => h.elim
  | 0, _ :: _, _ :: _, h, _, _ => absurd h (Nat.succ_ne_zero _)

theorem SVal.array_congr {E : Ty} {l l' : List (SVal E)} (e : l = l') (h : l.length < 2 ^ 256)
    (h' : l'.length < 2 ^ 256) :
    SVal.array (SVec.ofList l) .nil h = SVal.array (SVec.ofList l') .nil h' := by
  subst e; rfl

mutual
theorem MVal.over_copyAt {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) (m : Nat)
    {ih : (T : Ty) → tyRank T < m → MVal K T → SVal T}
    {ih' : (T : Ty) → tyRank T < m → MVal H T → SVal T}
    (hi : ∀ T hT v w, MVal.Over n T v w → ih T hT v = ih' T hT w) : (T : Ty) →
    (hT : tyRank T < m + 1) → (v : MVal K T) → (w : MVal H T) → MVal.Over n T v w →
    MVal.copyAt k m ih T hT v = MVal.copyAt h m ih' T hT w
  | .prim _, _, _, _, e => by cases e; rfl
  | .ref R, hT, v, w, e => MVal.over_copyRefAt hk m hi R hT v w e

theorem MVal.over_copyRefAt {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) (m : Nat)
    {ih : (T : Ty) → tyRank T < m → MVal K T → SVal T}
    {ih' : (T : Ty) → tyRank T < m → MVal H T → SVal T}
    (hi : ∀ T hT v w, MVal.Over n T v w → ih T hT v = ih' T hT w) : (R : RefTy) →
    (hT : tyRank (.ref R) < m + 1) → (r : HRef K R) → (s : HRef H R) → s.id = n + r.id →
    MVal.copyRefAt k m ih R hT r = MVal.copyRefAt h m ih' R hT s
  | .struct s, _, r, r', e => by
    have := hk.obj r r' e
    rw [MVal.copyRefAt, MVal.copyRefAt]
    exact congrArg SVal.struct (MFields.over_copyBelow hi _ _ _ _ this)
  | .array E, _, r, r', e => by
    have := hk.obj r r' e
    rw [MVal.copyRefAt, MVal.copyRefAt]
    exact SVal.array_congr (MVal.OverL.map_eq (MVal.over_copyAt hk m hi E _) this) _ _
  | .fixed E _, _, r, r', e => by
    have := hk.obj r r' e
    rw [MVal.copyRefAt, MVal.copyRefAt]
    exact congrArg SVal.fixed (MVal.OverL.ofLen_eq (MVal.over_copyAt hk m hi E _) _ _ _ _ _ this)
  | .mapping _ _, _, r, _, _ => (k.get r : Empty).elim
end

theorem MVal.over_copyBelow {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) : (m : Nat) →
    (T : Ty) → (hT : tyRank T < m) → (v : MVal K T) → (w : MVal H T) → MVal.Over n T v w →
    MVal.copyBelow k m T hT v = MVal.copyBelow h m T hT w
  | 0, _, hT, _, _, _ => absurd hT (Nat.not_lt_zero _)
  | m + 1, T, hT, v, w, e => MVal.over_copyAt hk m (MVal.over_copyBelow hk m) T hT v w e

/-- **A memory value and the one over it copy to one storage value**, at
every depth. -/
theorem MVal.over_copyMToSt {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) {T : Ty}
    {v : MVal K T} {w : MVal H T} (e : MVal.Over n T v w) : v.copyMToSt k = w.copyMToSt h :=
  MVal.over_copyBelow hk _ T _ v w e

/-! ## An element read and written -/

theorem MVal.OverL.getElem? {E : Ty} : {l : List (MVal K E)} → {l' : List (MVal H E)} →
    MVal.OverL n E l l' → (i : Nat) → {v : MVal K E} → l[i]? = some v →
    ∃ w, l'[i]? = some w ∧ MVal.Over n E v w
  | v :: _, w :: _, h, 0, _, e => by cases e; exact ⟨w, rfl, h.1⟩
  | _ :: _, _ :: _, h, i + 1, _, e => h.2.getElem? i e
  | [], [], _, _, _, e => by cases e
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem MVal.OverL.set {E : Ty} {v : MVal K E} {w : MVal H E} (hv : MVal.Over n E v w) :
    {l : List (MVal K E)} → {l' : List (MVal H E)} → MVal.OverL n E l l' → (i : Nat) →
    MVal.OverL n E (l.set i v) (l'.set i w)
  | _ :: _, _ :: _, h, 0 => ⟨hv, h.2⟩
  | _ :: _, _ :: _, h, i + 1 => ⟨h.1, h.2.set hv i⟩
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem MObj.Over.elems {R : RefTy} {E : Ty} (a : ArrTy R E) {o : MObj K R} {o' : MObj H R}
    (h : MObj.Over n R o o') : MVal.OverL n E (o.elems a) (o'.elems a) := by
  cases a with
  | dyn => rw [MObj.elems_dyn, MObj.elems_dyn]; exact h
  | fixed => rw [MObj.elems_fixed, MObj.elems_fixed]; exact h

theorem MObj.Over.setElem {R : RefTy} {E : Ty} (a : ArrTy R E) {o : MObj K R} {o' : MObj H R}
    (h : MObj.Over n R o o') (i : Nat) {v : MVal K E} {w : MVal H E} (hv : MVal.Over n E v w) :
    MObj.Over n R (o.setElem a i v) (o'.setElem a i w) := by
  cases a with
  | dyn => rw [MObj.setElem_dyn, MObj.setElem_dyn]; exact MVal.OverL.set hv h i
  | fixed => rw [MObj.setElem_fixed, MObj.setElem_fixed]; exact MVal.OverL.set hv h i

/-- An object and the one over it replaced alike. -/
theorem Heap.Over.set {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) {R : RefTy}
    {r : HRef K R} {s : HRef H R} (hr : s.id = n + r.id) {o : MObj K R} {o' : MObj H R}
    (ho : MObj.Over n R o o') : Heap.Over n (k.set r o) (h.set s o') := by
  refine ⟨hk.len, hk.ty, ?_⟩
  intro R₂ r₂ s₂ h₂
  by_cases e : r.id = r₂.id
  · obtain rfl : R = R₂ := Option.some.inj (r.get?.symm.trans (e ▸ r₂.get?))
    obtain ⟨i, hi⟩ := r
    obtain ⟨j, hj⟩ := s
    obtain ⟨i₂, hi₂⟩ := r₂
    obtain ⟨j₂, hj₂⟩ := s₂
    obtain rfl : i = i₂ := e
    obtain rfl : j = j₂ := hr.trans h₂.symm
    rw [Heap.get_set_same, Heap.get_set_same]
    exact ho
  · rw [Heap.get_set_ne k r r₂ e o, Heap.get_set_ne h s s₂ (by omega) o']
    exact hk.obj r₂ s₂ h₂

theorem Heap.Over.ofId? {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) {R : RefTy} {i : Nat}
    {r : HRef K R} (e : HRef.ofId? K R i = some r) :
    ∃ s, HRef.ofId? H R (n + i) = some s ∧ s.id = n + r.id := by
  have hi := HRef.id_of_ofId? e
  subst hi
  exact ⟨⟨n + r.id, hk.ty r.get?⟩, by unfold HRef.ofId?; rw [dif_pos (hk.ty r.get?)], rfl⟩

/-- One element's address over the other; a member's is not related. -/
def MAddrT.Over (n : Nat) {T : Ty} : MAddrT T → MAddrT T → Prop
  | .index i a j, b => b = .index (n + i) a j
  | .field .., _ => False

theorem Grown.over_readT {K₀ H₀ : HTy} {m : Grown K₀ fun _ => Unit} {m' : Grown H₀ fun _ => Unit}
    (hm : Heap.Over n m.heap m'.heap) {T : Ty} {a b : MAddrT T} (ha : MAddrT.Over n a b)
    {v : MVal m.H' T} (e : m.readT a = some v) :
    ∃ w, m'.readT b = some w ∧ MVal.Over n T v w := by
  cases a with
  | field => exact ha.elim
  | @index R _ i ar j =>
    cases ha
    simp only [Grown.readT, MAddrT.resolve_eq_resolveM, MAddrT.resolveM, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := e
    obtain ⟨s, hs, hid⟩ := hm.ofId? hr
    obtain ⟨w, hw, ho⟩ := ((hm.obj r s hid).elems ar).getElem? _ e
    refine ⟨w, ?_, ho⟩
    simp only [Grown.readT, MAddrT.resolve_eq_resolveM, MAddrT.resolveM, Option.bind_eq_bind,
      hs, Option.map_some, Option.bind_some]
    exact hw

/-- One written value over the other. -/
def MvT.Over (n : Nat) : (T : Ty) → MvT T → MvT T → Prop
  | .prim _, v, w => v = w
  | .ref _, i, j => (j : Nat) = n + (i : Nat)

theorem Heap.Over.toMVal {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) : {T : Ty} →
    {a b : MvT T} → MvT.Over n T a b → {v : MVal K T} → MvT.toMVal K T a = some v →
    ∃ w, MvT.toMVal H T b = some w ∧ MVal.Over n T v w
  | .prim _, _, _, h, _, e => by cases h; cases e; exact ⟨_, rfl, rfl⟩
  | .ref _, _, _, h, _, e => by cases h; exact hk.ofId? e

theorem Grown.over_writeT {K₀ H₀ : HTy} {m : Grown K₀ fun _ => Unit}
    {m' : Grown H₀ fun _ => Unit} (hm : Heap.Over n m.heap m'.heap) {T : Ty} {a b : MAddrT T}
    (ha : MAddrT.Over n a b) {x y : MvT T} (hx : MvT.Over n T x y)
    {μ : Grown K₀ fun _ => Unit} (e : m.writeT a x = some μ) :
    ∃ μ', m'.writeT b y = some μ' ∧ Heap.Over n μ.heap μ'.heap := by
  cases a with
  | field => exact ha.elim
  | @index R _ i ar j =>
    cases ha
    simp only [Grown.writeT, MAddrT.resolve_eq_resolveM, MAddrT.resolveM, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨r, hr, rfl⟩, v, hv, k', hk', e⟩ := e
    cases e
    obtain ⟨s, hs, hid⟩ := hm.ofId? hr
    obtain ⟨w, hw, ho⟩ := hm.toMVal hx hv
    have hel := (hm.obj r s hid).elems ar
    change (if _ then _ else _) = _ at hk'
    split at hk'
    · rename_i hlt
      cases hk'
      refine ⟨⟨m'.ext, m'.heap.set s (MObj.setElem ar (m'.heap.get s) j.1.toNat w), ()⟩, ?_,
        hm.set hid ((hm.obj r s hid).setElem ar _ ho)⟩
      simp only [Grown.writeT, MAddrT.resolve_eq_resolveM, MAddrT.resolveM, Option.bind_eq_bind,
        hs, hw, Option.map_some, Option.bind_some, Heap.writeAddr, Heap.setIndex]
      rw [if_pos (hel.length_eq ▸ hlt)]
      rfl
    · cases hk'

theorem Heap.Over.lenU {k : Heap K} {h : Heap H} (hk : Heap.Over n k h) {E : Ty}
    {r : HRef K (.array E)} {s : HRef H (.array E)} (e : s.id = n + r.id) :
    k.lenU r = h.lenU s :=
  Heap.lenU_eq ((hk.obj r s e).elems .dyn).length_eq

end Solidity
