import Solidity.Calculus.LoopFrames.Locations
import Solidity.Calculus.CloseFrame
import Solidity.Semantics.RunFrame

/-!
# What a frame of locations means

A location of `Calculus/LoopFrames/Locations.lean` denotes places in the state
where the loop starts (`FLoc.At`, by the labels of a storage reference;
`FMem.Is`, by a memory address).  `Keeps σ₀ F σ τ` says that `τ` is `σ` with
storage and memory changed only at places of `F`, read at `σ₀`: every other
reference and address reads as it did, and so do the length and the bounds of
every array that `F` does not replace.  The syntactic comparisons (`covers`,
`apart`, `strictlyBelow`) are sound for it.

It is a relation, not an equation `τ = anon(σ, F, …)`: a mapping keeps its
entries in the order they were written, so two storages that read alike need
not be equal.
-/

namespace Solidity.LoopFrames

open Semantics (Selector)
open Theory (diverges)

variable {C : Contract} {Γ₀ Γ Δ : Ctx}

/-! ## Labels that part -/

/-- A common start plays no part in whether two paths part. -/
theorem diverges_append_same (b p q : List Selector) :
    diverges (b ++ p) (b ++ q) = diverges p q := by
  induction b with
  | nil => rfl
  | cons a b ih => simp only [List.cons_append, diverges, if_true, ih]

/-- Two lists that part still do when each goes on. -/
theorem diverges_append {p q : List Selector} (h : diverges p q = true) (x y : List Selector) :
    diverges (p ++ x) (q ++ y) = true := by
  induction p generalizing q with
  | nil => simp only [diverges, Bool.false_eq_true] at h
  | cons a p ih =>
    cases q with
    | nil => simp only [diverges, Bool.false_eq_true] at h
    | cons b q =>
      simp only [List.cons_append, diverges] at h ⊢
      split
      · rename_i e; rw [if_pos e] at h; exact ih h
      · rfl

/-- Paths that part go on parted: `accounts[0]` and `accounts[1]`, then `.balance`. -/
theorem diverges_append_left {p q : List Selector} (h : diverges p q = true) (x : List Selector) :
    diverges (p ++ x) q = true := by
  have := diverges_append h x []
  rwa [List.append_nil] at this

/-! ## Values where the loop starts -/

/-- Values found the same are equal. -/
theorem Simple.same_sound {p q : PrimTy} {v : Simple C Γ p} {w : Simple C Γ q}
    (h : Simple.same v w = true) (σ : State C Γ) :
    (⟨p, v.evalT σ⟩ : (p : PrimTy) × p.Denote) = ⟨q, w.evalT σ⟩ := by
  cases v <;> cases w <;> simp only [Simple.same, Bool.false_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · subst h; rfl
  · rename_i i j
    have ht := Idx.ty_eq_of_toNat h
    cases ht
    rw [Idx.toNat_inj i j h]
  · rename_i hp _ hq
    subst hp hq h
    rfl

/-- Values found different differ: `0` and `1`. -/
theorem Simple.differ_sound {p : PrimTy} {v w : Simple C Γ p}
    (h : Simple.differ v w = true) (σ : State C Γ) : v.evalT σ ≠ w.evalT σ := by
  cases v <;> cases w <;> simp only [Simple.differ, Bool.false_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, bne_iff_ne, ne_eq] at h
  · rename_i n hn m hm
    intro e
    refine h ?_
    cases p with
    | bool => simp only [PrimTy.inRange, Bool.false_eq_true] at hn
    | uint => exact congrArg Subtype.val e
    | int => exact congrArg Subtype.val e
  · exact h

/-- The same, for two types: the type and value together differ. -/
theorem Simple.differ_sound' {p q : PrimTy} {v : Simple C Γ p} {w : Simple C Γ q}
    (h : Simple.differ v w = true) (σ : State C Γ) :
    (⟨p, v.evalT σ⟩ : (p : PrimTy) × p.Denote) ≠ ⟨q, w.evalT σ⟩ := by
  intro e
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  exact Simple.differ_sound h σ (eq_of_heq e)

/-! ## The places of a storage location -/

/-- The labels one step may take. -/
def FStep.Is (σ₀ : State C Γ₀) : FStep C Γ₀ → Selector → Prop
  | .field f, s => s = .field f
  | .any, s => s ≠ .len
  | .key v, s => s = .key ⟨_, v.evalT σ₀⟩
  | .idx v, s => s = .idx (v.evalT σ₀)

/-- The selectors `accounts`, `[k]`, `.balance` are what the steps name. -/
def StepsAre (σ₀ : State C Γ₀) : List (FStep C Γ₀) → List Selector → Prop
  | [], [] => True
  | a :: p, s :: q => a.Is σ₀ s ∧ StepsAre σ₀ p q
  | _, _ => False

/-- Where a base is: at its state variable, or where its alias points. -/
def FBase.Is (σ₀ : State C Γ₀) : FBase Γ₀ → List Selector → Prop
  | .root r, p => p = [.root r]
  | .alias (R := R) i, p => ∃ r : SRef C (.ref R),
      (TEnv.get i σ₀.env : Option (SRef C (.ref R))) = some r ∧ p = r.labels

/-- **`p` is a place of `l`**: `bank.balances[*]` has one for every key. -/
def FLoc.At (σ₀ : State C Γ₀) {T : Ty} (l : FLoc C Γ₀ T) (p : List Selector) : Prop :=
  ∃ b s, l.base.Is σ₀ b ∧ StepsAre σ₀ l.steps s ∧ p = b ++ s

section Steps

variable {σ₀ : State C Γ₀}

/-- No step of a location is an array's length. -/
theorem FStep.Is.ne_len {a : FStep C Γ₀} {s : Selector} (h : a.Is σ₀ s) : s ≠ .len := by
  cases a with
  | any => exact h
  | _ => rw [show s = _ from h]; exact fun e => by cases e

/-- A covering step names what the covered one does. -/
theorem FStep.covers_sound {a b : FStep C Γ₀} {s : Selector} (h : a.covers b = true)
    (hb : b.Is σ₀ s) : a.Is σ₀ s := by
  cases a with
  | any => exact hb.ne_len
  | field f =>
    cases b <;> simp only [FStep.covers, Bool.false_eq_true, decide_eq_true_eq] at h
    subst h; exact hb
  | key v =>
    cases b <;> simp only [FStep.covers, Bool.false_eq_true] at h
    exact hb.trans (congrArg Selector.key (Simple.same_sound h σ₀).symm)
  | idx v =>
    cases b <;> simp only [FStep.covers, Bool.false_eq_true] at h
    refine hb.trans (congrArg Selector.idx ?_)
    exact eq_of_heq (Sigma.mk.inj (Simple.same_sound h σ₀)).2.symm

/-- Steps found apart name different selectors: `.balance` and `.nonce`. -/
theorem FStep.apart_sound {a b : FStep C Γ₀} {s t : Selector} (h : a.apart b = true)
    (ha : a.Is σ₀ s) (hb : b.Is σ₀ t) : s ≠ t := by
  intro e
  subst e
  cases a <;> cases b <;> simp only [FStep.apart, Bool.false_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  · exact h (Selector.field.inj (ha.symm.trans hb))
  · exact Simple.differ_sound' h σ₀ (Selector.key.inj (ha.symm.trans hb))
  · exact Simple.differ_sound h σ₀ (Selector.idx.inj (ha.symm.trans hb))

/-- One more step: `accounts[k]`, then `.balance`. -/
theorem StepsAre.snoc {p : List (FStep C Γ₀)} {q : List Selector} {a : FStep C Γ₀} {s : Selector}
    (h : StepsAre σ₀ p q) (ha : a.Is σ₀ s) : StepsAre σ₀ (p ++ [a]) (q ++ [s]) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨ha, trivial⟩
    | cons => exact h.elim
  | cons b p ih =>
    cases q with
    | nil => exact h.elim
    | cons t q => exact ⟨h.1, ih h.2⟩

/-- Covered steps pass through a place the covering ones name. -/
theorem coversSteps_sound : {p q : List (FStep C Γ₀)} → {s : List Selector} →
    coversSteps p q = true → StepsAre σ₀ q s → ∃ s₁ s₂, StepsAre σ₀ p s₁ ∧ s = s₁ ++ s₂
  | [], _, s, _, _ => ⟨[], s, trivial, rfl⟩
  | _ :: _, [], _, h, _ => by simp only [coversSteps, Bool.false_eq_true] at h
  | a :: p, b :: q, [], _, hq => hq.elim
  | a :: p, b :: q, s :: ss, h, hq => by
    simp only [coversSteps, Bool.and_eq_true] at h
    obtain ⟨s₁, s₂, h₁, rfl⟩ := coversSteps_sound h.2 hq.2
    exact ⟨s :: s₁, s₂, ⟨FStep.covers_sound h.1 hq.1, h₁⟩, rfl⟩

/-- Steps found apart name paths that part. -/
theorem apartSteps_sound : {p q : List (FStep C Γ₀)} → {s t : List Selector} →
    apartSteps p q = true → StepsAre σ₀ p s → StepsAre σ₀ q t → diverges s t = true
  | [], _, _, _, h, _, _ => by simp only [apartSteps, Bool.false_eq_true] at h
  | _ :: _, [], _, _, h, _, _ => by simp only [apartSteps, Bool.false_eq_true] at h
  | _ :: _, _ :: _, [], _, _, hp, _ => hp.elim
  | _ :: _, _ :: _, _ :: _, [], _, _, hq => hq.elim
  | a :: p, b :: q, s :: ss, t :: ts, h, hp, hq => by
    simp only [apartSteps, Bool.or_eq_true] at h
    simp only [diverges]
    split
    · rename_i e
      rcases h with h | h
      · exact absurd e (FStep.apart_sound h hp.1 hq.1)
      · exact apartSteps_sound h hp.2 hq.2
    · rfl

/-- Steps strictly below an array part from its length: `values[*]` and `values.length`. -/
theorem belowSteps_sound : {p q : List (FStep C Γ₀)} → {s t : List Selector} →
    belowSteps p q = true → StepsAre σ₀ p s → StepsAre σ₀ q t →
      diverges s (t ++ [Theory.lengthSeg]) = true
  | [], _, _, _, h, _, _ => by simp only [belowSteps, Bool.false_eq_true] at h
  | _ :: _, _, [], _, _, hp, _ => hp.elim
  | a :: p, [], s :: ss, [], _, hp, _ => by
    simp only [List.nil_append, diverges, if_neg hp.1.ne_len]
  | _ :: _, [], _, _ :: _, _, _, hq => hq.elim
  | _ :: _, _ :: _, _ :: _, [], _, _, hq => hq.elim
  | a :: p, b :: q, s :: ss, t :: ts, h, hp, hq => by
    simp only [belowSteps, Bool.or_eq_true] at h
    simp only [List.cons_append, diverges]
    split
    · rename_i e
      rcases h with h | h
      · exact absurd e (FStep.apart_sound h hp.1 hq.1)
      · exact belowSteps_sound h hp.2 hq.2
    · rfl

/-! ### Bases -/

/-- Starts found the same are at one place. -/
theorem FBase.same_sound {b b' : FBase Γ₀} {p p' : List Selector} (h : b.same b' = true)
    (hb : b.Is σ₀ p) (hb' : b'.Is σ₀ p') : p = p' := by
  cases b with
  | root r =>
    cases b' <;> simp only [FBase.same, Bool.false_eq_true, decide_eq_true_eq] at h
    subst h; exact Eq.trans hb hb'.symm
  | alias i =>
    cases b' <;> simp only [FBase.same, Bool.false_eq_true, beq_iff_eq] at h
    rename_i j
    have ht := Idx.ty_eq_of_toNat h
    cases ht
    obtain rfl := Idx.toNat_inj i j h
    obtain ⟨r, hr, rfl⟩ := hb
    obtain ⟨r', hr', rfl⟩ := hb'
    rw [hr] at hr'
    cases hr'
    rfl

/-- A start found the same is at the other's place. -/
theorem FBase.same_is {b b' : FBase Γ₀} {p : List Selector} (h : b.same b' = true)
    (hb' : b'.Is σ₀ p) : b.Is σ₀ p := by
  cases b with
  | root r =>
    cases b' <;> simp only [FBase.same, Bool.false_eq_true, decide_eq_true_eq] at h
    subst h; exact hb'
  | alias i =>
    cases b' <;> simp only [FBase.same, Bool.false_eq_true, beq_iff_eq] at h
    rename_i j
    have ht := Idx.ty_eq_of_toNat h
    cases ht
    obtain rfl := Idx.toNat_inj i j h
    exact hb'

/-- A reference to an object starts at no variable of a value type. -/
theorem root_ne_of_prim {r : Name} (h : primRoot C r = true) {R : RefTy} (q : SRef C (.ref R)) :
    q.root ≠ r := by
  rintro rfl
  obtain ⟨n, hn, path⟩ := q
  unfold primRoot at h
  rw [show C.rootType n = _ from hn] at h
  rename_i ty
  cases ty with
  | prim p => cases path
  | ref => simp only [Bool.false_eq_true] at h

/-- Starts found apart are at paths that part: `bank` and `accounts`. -/
theorem FBase.apart_sound {b b' : FBase Γ₀} {p p' : List Selector} (h : b.apart C b' = true)
    (hb : b.Is σ₀ p) (hb' : b'.Is σ₀ p') : diverges p p' = true := by
  cases b with
  | root r =>
    cases b' with
    | root r' =>
      simp only [FBase.apart, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rw [show p = _ from hb, show p' = _ from hb']
      simp only [diverges, Selector.root.injEq, h, if_false]
    | alias i =>
      obtain ⟨q, -, rfl⟩ := hb'
      rw [show p = _ from hb, SRef.labels_eq]
      simp only [diverges, Selector.root.injEq, (root_ne_of_prim h q).symm, if_false]
  | alias i =>
    cases b' with
    | root r' =>
      obtain ⟨q, -, rfl⟩ := hb
      rw [show p' = _ from hb', SRef.labels_eq]
      simp only [diverges, Selector.root.injEq, root_ne_of_prim h q, if_false]
    | alias => simp only [FBase.apart, Bool.false_eq_true] at h

/-! ### Locations -/

variable {T U : Ty}

/-- A covered place goes on below a place of the location that covers it. -/
theorem FLoc.covers_sound {l : FLoc C Γ₀ T} {l' : FLoc C Γ₀ U} {p : List Selector}
    (h : l.covers l' = true) (hl' : l'.At σ₀ p) : ∃ p₁ x, l.At σ₀ p₁ ∧ p = p₁ ++ x := by
  simp only [FLoc.covers, Bool.and_eq_true] at h
  obtain ⟨b, s, hb, hs, rfl⟩ := hl'
  obtain ⟨s₁, s₂, h₁, rfl⟩ := coversSteps_sound h.2 hs
  exact ⟨b ++ s₁, s₂, ⟨b, s₁, FBase.same_is h.1 hb, h₁, rfl⟩, (List.append_assoc ..).symm⟩

/-- **Locations found apart are apart**: `bank.balances[*]` and `bank.total`. -/
theorem FLoc.apart_sound {l : FLoc C Γ₀ T} {l' : FLoc C Γ₀ U} {p p' : List Selector}
    (h : l.apart l' = true) (hl : l.At σ₀ p) (hl' : l'.At σ₀ p') : diverges p p' = true := by
  obtain ⟨b, s, hb, hs, rfl⟩ := hl
  obtain ⟨b', s', hb', hs', rfl⟩ := hl'
  simp only [FLoc.apart, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, h'⟩
  · exact diverges_append (FBase.apart_sound h hb hb') _ _
  · obtain rfl := FBase.same_sound h hb hb'
    rw [diverges_append_same]
    exact apartSteps_sound h' hs hs'

/-- A location strictly below an array leaves its length alone. -/
theorem FLoc.strictlyBelow_sound {l : FLoc C Γ₀ T} {l' : FLoc C Γ₀ U} {p p' : List Selector}
    (h : l.strictlyBelow l' = true) (hl : l.At σ₀ p) (hl' : l'.At σ₀ p') :
    diverges p (p' ++ [Theory.lengthSeg]) = true := by
  obtain ⟨b, s, hb, hs, rfl⟩ := hl
  obtain ⟨b', s', hb', hs', rfl⟩ := hl'
  simp only [FLoc.strictlyBelow, Bool.or_eq_true, Bool.and_eq_true] at h
  rw [List.append_assoc]
  rcases h with h | ⟨h, h'⟩
  · exact diverges_append (FBase.apart_sound h hb hb') _ _
  · obtain rfl := FBase.same_sound h hb hb'
    rw [diverges_append_same]
    exact belowSteps_sound h' hs hs'

/-- The place of `b.f` from that of `b`. -/
theorem FLoc.At.field {s f : Name} {b : FLoc C Γ₀ (.ref (.struct s))}
    {h : C.fieldType s f = some T} {r : SRef C (.ref (.struct s))} (hb : b.At σ₀ r.labels) :
    (FLoc.field b f h).At σ₀ (r.field h).labels := by
  obtain ⟨p, q, hp, hq, e⟩ := hb
  have hs : FStep.Is σ₀ (.field f) (.field f) := Eq.refl (Selector.field f)
  refine ⟨p, q ++ [.field f], hp, hq.snoc hs, ?_⟩
  rw [← List.append_assoc, ← e]
  simp only [SRef.field, CloseS.labels_append, Path.labels]

/-- The step of an index names its key's selector. -/
theorem FKey.step_is {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) {i : FKey C Γ₀ k}
    {x : k.Denote} (h : ∀ v, i = .at v → x = v.evalT σ₀) : (i.step it).Is σ₀ (it.label x) := by
  cases i with
  | any => cases it <;> exact fun e => by cases e
  | «at» v =>
    rw [h v rfl]
    cases it <;> rfl

/-- The place of `b[i]` from that of `b`. -/
theorem FLoc.At.index {R : RefTy} {k : PrimTy} {V : Ty} {it : IndexTy R k V}
    {b : FLoc C Γ₀ (.ref R)} {i : FKey C Γ₀ k} {r : SRef C (.ref R)} {x : k.Denote}
    (hb : b.At σ₀ r.labels) (h : ∀ v, i = .at v → x = v.evalT σ₀) :
    (FLoc.index it b i).At σ₀ (r.index it x).labels := by
  obtain ⟨p, q, hp, hq, e⟩ := hb
  refine ⟨p, q ++ [it.label x], hp, hq.snoc (FKey.step_is it h), ?_⟩
  rw [← List.append_assoc, ← e]
  simp only [SRef.index, CloseS.labels_append, Path.labels_index]

end Steps

/-! ## The places of a memory location -/

/-- The object of an address, and its type. -/
def _root_.Solidity.MAddr.oid {H : HTy} {T : Ty} : MAddr H T → Nat
  | .field r _ => r.id
  | .index r _ _ => r.id

/-- The type of the object an address is in: `uint[]` for `xs[i]`. -/
def _root_.Solidity.MAddr.oty {H : HTy} {T : Ty} : MAddr H T → RefTy
  | @MAddr.field _ s _ _ _ _ => .struct s
  | @MAddr.index _ R _ _ _ _ => R

/-- The index names `x`: any does, `[k]` only the value of `k`. -/
def FKey.Is (σ₀ : State C Γ₀) {p : PrimTy} : FKey C Γ₀ p → p.Denote → Prop
  | .any, _ => True
  | .at v, x => x = v.evalT σ₀

/-- The object names the identity `n`: any does, `xs` only what `xs` points to. -/
def FObj.Is (σ₀ : State C Γ₀) {R : RefTy} : FObj Γ₀ R → Nat → Prop
  | .any, _ => True
  | .at i, n => ∃ r : HRef σ₀.H R, (TEnv.get i σ₀.env : Option (HRef σ₀.H R)) = some r ∧ r.id = n

/-- The slot names the address `a` within its object. -/
def FSlot.Is (σ₀ : State C Γ₀) {R : RefTy} {H : HTy} {T : Ty} : FSlot C Γ₀ R → MAddr H T → Prop
  | .any, _ => True
  | .field f, @MAddr.field _ _ g _ _ _ => f = g
  | .index _ i, .index _ _ x => i.Is σ₀ x
  | _, _ => False

/-- **`a` is a place of `m`**: `xs[*]` has one for every element of `xs`. -/
def FMem.Is (σ₀ : State C Γ₀) (m : FMem C Γ₀) {H : HTy} {T : Ty} (a : MAddr H T) : Prop :=
  m.R = a.oty ∧ m.obj.Is σ₀ a.oid ∧ m.slot.Is σ₀ a

section Mem

variable {σ₀ : State C Γ₀} {H : HTy} {T U : Ty}

/-- A covering index names what the covered one does. -/
theorem FKey.covers_sound {p : PrimTy} {i j : FKey C Γ₀ p} {x : p.Denote}
    (h : i.covers j = true) (hj : j.Is σ₀ x) : i.Is σ₀ x := by
  cases i with
  | any => trivial
  | «at» v =>
    cases j with
    | any => simp only [FKey.covers, Bool.false_eq_true] at h
    | «at» w => exact Eq.trans hj (eq_of_heq (Sigma.mk.inj (Simple.same_sound h σ₀)).2.symm)

/-- A covering memory location names what the covered one does. -/
theorem FMem.covers_sound {m m' : FMem C Γ₀} {a : MAddr H T} (h : m.covers m' = true)
    (hm' : m'.Is σ₀ a) : m.Is σ₀ a := by
  obtain ⟨R, o, s⟩ := m
  obtain ⟨R', o', s'⟩ := m'
  simp only [FMem.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, ho⟩, hs⟩ := h
  obtain ⟨hR, ho', hs'⟩ := hm'
  refine ⟨hR, ?_, ?_⟩
  · cases o with
    | any => trivial
    | «at» i =>
      cases o' with
      | any => simp only [FObj.covers, Bool.false_eq_true] at ho
      | «at» j =>
        simp only [FObj.covers, beq_iff_eq] at ho
        rwa [Idx.toNat_inj i j ho]
  · dsimp only at hs hs' ⊢
    cases s with
    | any => trivial
    | field f =>
      cases s' with
      | field g =>
        simp only [FSlot.covers, decide_eq_true_eq] at hs
        subst hs; exact hs'
      | any | index => simp only [FSlot.covers, Bool.false_eq_true] at hs
    | index b i =>
      cases s' with
      | index b' j =>
        cases a with
        | field => exact hs'.elim
        | index r b'' x => exact FKey.covers_sound hs hs'
      | any | field => simp only [FSlot.covers, Bool.false_eq_true] at hs

/-- **Memory locations found apart name no common address.** -/
theorem FMem.apart_sound {m m' : FMem C Γ₀} {a : MAddr H T} (h : m.apart m' = true)
    (hm : m.Is σ₀ a) (hm' : m'.Is σ₀ a) : False := by
  obtain ⟨R, o, s⟩ := m
  obtain ⟨R', o', s'⟩ := m'
  simp only [FMem.apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hR, -, hs⟩ := hm
  obtain ⟨hR', -, hs'⟩ := hm'
  dsimp only at hR hR' hs hs' h
  rcases h with h | h
  · exact h (hR.trans hR'.symm)
  cases s with
  | any => simp only [FSlot.apart, Bool.false_eq_true] at h
  | field f =>
    cases s' with
    | field g =>
      simp only [FSlot.apart, Bool.not_eq_true', decide_eq_false_iff_not] at h
      cases a with
      | field => exact h (Eq.trans hs (Eq.symm hs'))
      | index => exact hs
    | any | index => simp only [FSlot.apart, Bool.false_eq_true] at h
  | index b i =>
    cases s' with
    | index b' j =>
      cases a with
      | field => exact hs
      | index r b'' x =>
        cases i with
        | any => simp only [FSlot.apart, FKey.apart, Bool.false_eq_true] at h
        | «at» v =>
          cases j with
          | any => simp only [FSlot.apart, FKey.apart, Bool.false_eq_true] at h
          | «at» w => exact Simple.differ_sound h σ₀ (Eq.trans (Eq.symm hs) hs')
    | any | field => simp only [FSlot.apart, Bool.false_eq_true] at h

/-- A write at one object leaves every other. -/
theorem readAddr_writeAddr_other {hp hp' : Heap H} {a : MAddr H T} {b : MAddr H U} {v : MVal H T}
    (h : hp.writeAddr a v = some hp') (hne : a.oid ≠ b.oid) : hp'.readAddr b = hp.readAddr b := by
  have key : ∀ {R : RefTy} (r : HRef H R) (o : MObj H R), r.id ≠ b.oid →
      (hp.set r o).readAddr b = hp.readAddr b := by
    intro R r o hr
    cases b with
    | field r' hf => simp only [Heap.readAddr, Heap.field, Heap.get_set_ne _ r r' hr]
    | index r' a' j => simp only [Heap.readAddr, Heap.index, Heap.get_set_ne _ r r' hr]
  cases a with
  | field r hf =>
    simp only [Heap.writeAddr, Option.some.injEq] at h
    subst h
    exact key r _ hne
  | index r a i =>
    simp only [Heap.writeAddr, Heap.setIndex] at h
    split at h
    · cases h; exact key r _ hne
    · cases h

end Mem

/-! ## What a frame keeps -/

/-- **Storage changed only at places of `F`**: a reference that parts from
all of them reads as before, an array none of them replaces keeps its length
and its bounds, and a frame of state variables' places keeps the others whole
(`Storage.Framed`, what the frame of roots says). -/
structure KeptSt (σ₀ : State C Γ₀) (F : LoopFrame C Γ₀) (st st' : Storage C) : Prop where
  find : ∀ {U : Ty} (q : SRef C U),
    (∀ l ∈ F.store, ∀ p, l.2.At σ₀ p → diverges p q.labels = true) → st'.find q = st.find q
  bounds : ∀ {R : RefTy} {k : PrimTy} {V : Ty} (q : SRef C (.ref R)) (it : IndexTy R k V)
    (i : k.Denote),
    (∀ l ∈ F.store, ∀ p, l.2.At σ₀ p → diverges p (q.labels ++ [Theory.lengthSeg]) = true) →
      st'.checkIndex q it i = st.checkIndex q it i
  len : ∀ {E : Ty} (q : SRef C (.ref (.array E))),
    (∀ l ∈ F.store, ∀ p, l.2.At σ₀ p → diverges p (q.labels ++ [Theory.lengthSeg]) = true) →
      st'.len q = st.len q
  framed : ∀ L : List Name, (∀ l ∈ F.store, ∃ r ∈ L, l.2.base = .root r) → Storage.Framed L st st'

/-- **Memory changed only at places of `F`**: every other address reads as
before, and every array keeps its length. -/
structure KeptMem (σ₀ : State C Γ₀) (F : LoopFrame C Γ₀) {H : HTy} (hp hp' : Heap H) : Prop where
  read : ∀ {U : Ty} (a : MAddr H U), (∀ m ∈ F.mem, ¬ m.Is σ₀ a) → hp'.readAddr a = hp.readAddr a
  len : ∀ {R : RefTy} {E : Ty} (r : HRef H R) (a : ArrTy R E), hp'.len r a = hp.len r a
  same : F.mem = [] → hp' = hp

/-- `σ` with its storage, its objects and its locals replaced: the
transaction, the funds and the ledger are `σ`'s. -/
def _root_.Solidity.State.reframe (σ : State C Γ) (st : Storage C) (hp : Heap σ.H)
    (e : TEnv C σ.H Δ) : State C Δ :=
  { storage := st, H := σ.H, heap := hp, env := e, net := σ.net, selfBalance := σ.selfBalance,
    tx := σ.tx }

/-- **`τ` is `σ` but at places of `F`**, read at `σ₀`, and its locals. -/
def Keeps (σ₀ : State C Γ₀) (F : LoopFrame C Γ₀) (σ : State C Γ) (τ : State C Δ) : Prop :=
  ∃ st hp e, τ = σ.reframe st hp e ∧ KeptSt σ₀ F σ.storage st ∧ KeptMem σ₀ F σ.heap hp

section Kept

variable {σ₀ : State C Γ₀} {F G : LoopFrame C Γ₀} {Ε : Ctx}

/-- Nothing changed is all kept. -/
theorem KeptSt.refl (st : Storage C) : KeptSt σ₀ F st st :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun L _ => Storage.Framed.refl L st⟩

/-- Kept through one change and another is kept through both. -/
theorem KeptSt.trans {a b c : Storage C} (h₁ : KeptSt σ₀ F a b) (h₂ : KeptSt σ₀ F b c) :
    KeptSt σ₀ F a c :=
  ⟨fun q h => (h₂.find q h).trans (h₁.find q h),
    fun q it i h => (h₂.bounds q it i h).trans (h₁.bounds q it i h),
    fun q h => (h₂.len q h).trans (h₁.len q h),
    fun L h => (h₁.framed L h).trans (h₂.framed L h)⟩

/-- **A write at a place of `F` keeps the rest**: `bank.balances[i] = 1;`
under a frame with `bank.balances[*]`. -/
theorem KeptSt.save {T : Ty} {st st' : Storage C} {r : SRef C T} {v : SVal T}
    {l : (T : Ty) × FLoc C Γ₀ T} (hl : l ∈ F.store) (hr : l.2.At σ₀ r.labels)
    (h : st.save r v = some st') : KeptSt σ₀ F st st' :=
  ⟨fun _ hq => Storage.find_save_frame (hq l hl _ hr) h,
    fun _ it i hq => Storage.checkIndex_save_frame it i (hq l hl _ hr) h,
    fun _ hq => Storage.len_save_frame (hq l hl _ hr) h, fun L hL => by
      obtain ⟨n, hn, hb⟩ := hL l hl
      obtain ⟨b, s, hb', -, e⟩ := hr
      rw [hb] at hb'
      rw [show b = [Selector.root n] from hb', SRef.labels_eq] at e
      cases e
      exact Storage.Framed.save hn h⟩

/-- Nothing changed is all kept. -/
theorem KeptMem.refl {H : HTy} (hp : Heap H) : KeptMem σ₀ F hp hp :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Kept through one change and another is kept through both. -/
theorem KeptMem.trans {H : HTy} {a b c : Heap H} (h₁ : KeptMem σ₀ F a b)
    (h₂ : KeptMem σ₀ F b c) : KeptMem σ₀ F a c :=
  ⟨fun x h => (h₂.read x h).trans (h₁.read x h), fun r a => (h₂.len r a).trans (h₁.len r a),
    fun h => (h₂.same h).trans (h₁.same h)⟩

/-- **A memory write at a place of `F` keeps the rest**: `xs[i] = 0;` under a
frame with `xs[*]`. -/
theorem KeptMem.write {H : HTy} {T : Ty} {hp hp' : Heap H} {a : MAddr H T} {v : MVal H T}
    {m : FMem C Γ₀} (hm : m ∈ F.mem) (ha : m.Is σ₀ a) (h : hp.writeAddr a v = some hp') :
    KeptMem σ₀ F hp hp' := by
  refine ⟨fun {U} b hb => ?_, fun r x => Heap.len_writeAddr h r x,
    fun e => absurd (e ▸ hm) List.not_mem_nil⟩
  by_cases hid : a.oid = b.oid
  · refine Heap.readAddr_writeAddr_apart h (Classical.byContradiction fun hap => hb m hm ?_)
    obtain ⟨hR, ho, hs⟩ := ha
    cases a with
    | field r hf =>
      cases b with
      | field r' hg =>
        have hfg := Classical.not_not.1 hap
        exact ⟨hR.trans (HRef.heq_of_id r r' hid).1, hid ▸ ho, by
          revert hs; subst hfg
          obtain ⟨R, o, s⟩ := m
          cases s <;> exact id⟩
      | index => exact absurd trivial hap
    | index r x i =>
      cases b with
      | field => exact absurd trivial hap
      | index r' x' j =>
        have hij : i = j := Classical.byContradiction fun e => hap fun _ => e
        exact ⟨hR.trans (HRef.heq_of_id r r' hid).1, hid ▸ ho, by
          revert hs; subst hij
          obtain ⟨R, o, s⟩ := m
          cases s <;> exact id⟩
  · exact readAddr_writeAddr_other h hid

/-- A larger frame keeps less: what `G` keeps, `F` over it does. -/
theorem KeptSt.mono {st st' : Storage C}
    (hs : ∀ l' ∈ G.store, ∀ p, l'.2.At σ₀ p → ∃ l ∈ F.store, ∃ p₁ x, l.2.At σ₀ p₁ ∧ p = p₁ ++ x)
    (hb : ∀ l' ∈ G.store, ∃ l ∈ F.store, ∀ r, l.2.base = .root r → l'.2.base = .root r)
    (h : KeptSt σ₀ G st st') : KeptSt σ₀ F st st' := by
  have key : ∀ q : List Selector, (∀ l ∈ F.store, ∀ p, l.2.At σ₀ p → diverges p q = true) →
      ∀ l' ∈ G.store, ∀ p, l'.2.At σ₀ p → diverges p q = true := by
    intro q hq l' hl' p hp
    obtain ⟨l, hl, p₁, x, h₁, rfl⟩ := hs l' hl' p hp
    exact diverges_append_left (hq l hl p₁ h₁) x
  refine ⟨fun q hq => h.find q (key _ hq), fun q it i hq => h.bounds q it i (key _ hq),
    fun q hq => h.len q (key _ hq), fun L hL => h.framed L fun l' hl' => ?_⟩
  obtain ⟨l, hl, hr⟩ := hb l' hl'
  obtain ⟨r, hrL, e⟩ := hL l hl
  exact ⟨r, hrL, hr r e⟩

/-- A larger frame keeps less, in memory. -/
theorem KeptMem.mono {H : HTy} {hp hp' : Heap H}
    (hm : ∀ m' ∈ G.mem, ∃ m ∈ F.mem, ∀ {T : Ty} (a : MAddr H T), m'.Is σ₀ a → m.Is σ₀ a)
    (h : KeptMem σ₀ G hp hp') : KeptMem σ₀ F hp hp' := by
  refine ⟨fun a ha => h.read a fun m' hm' hi => ?_, h.len, fun e => h.same ?_⟩
  · obtain ⟨m, hm₁, hc⟩ := hm m' hm'
    exact ha m hm₁ (hc a hi)
  · cases hG : G.mem with
    | nil => rfl
    | cons m' M =>
      obtain ⟨m, hm₁, -⟩ := hm m' (hG ▸ List.mem_cons_self)
      exact absurd (e ▸ hm₁) List.not_mem_nil

namespace Keeps

/-- A state is itself but at places of `F`. -/
theorem refl (σ : State C Γ) : Keeps σ₀ F σ σ :=
  ⟨σ.storage, σ.heap, σ.env, rfl, KeptSt.refl _, KeptMem.refl _⟩

/-- One statement after another: `s; t` changes what `s` or `t` does. -/
theorem trans {σ : State C Γ} {τ : State C Δ} {υ : State C Ε} (h₁ : Keeps σ₀ F σ τ)
    (h₂ : Keeps σ₀ F τ υ) : Keeps σ₀ F σ υ := by
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := h₁
  obtain ⟨st', hp', e', rfl, hs', hm'⟩ := h₂
  exact ⟨st', hp', e', rfl, hs.trans hs', hm.trans hm'⟩

/-- **A larger frame keeps less**, so what a smaller one keeps is kept. -/
theorem of_covers {σ : State C Γ} {τ : State C Δ} (hc : F.covers G = true)
    (h : Keeps σ₀ G σ τ) : Keeps σ₀ F σ τ := by
  simp only [LoopFrame.covers, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hc
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := h
  refine ⟨st, hp, e, rfl, hs.mono (fun l' hl' p hp => ?_) (fun l' hl' => ?_),
    hm.mono fun m' hm' => ?_⟩
  · obtain ⟨l, hl, hc'⟩ := hc.1 l' hl'
    exact ⟨l, hl, FLoc.covers_sound hc' hp⟩
  · obtain ⟨l, hl, hc'⟩ := hc.1 l' hl'
    refine ⟨l, hl, fun r e => ?_⟩
    simp only [FLoc.covers, Bool.and_eq_true] at hc'
    have hs' := hc'.1
    rw [e] at hs'
    cases hb : l'.2.base <;> rw [hb] at hs' <;>
      simp only [FBase.same, Bool.false_eq_true, decide_eq_true_eq] at hs'
    rw [hs']
  · obtain ⟨m, hm₁, hc'⟩ := hc.2 m' hm'
    exact ⟨m, hm₁, fun _ => FMem.covers_sound hc'⟩

/-- A joined frame keeps what its first part does. -/
theorem joinL {σ : State C Γ} {τ : State C Δ} (h : Keeps σ₀ F σ τ) : Keeps σ₀ (F.join G) σ τ := by
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := h
  exact ⟨st, hp, e, rfl,
    hs.mono (fun l hl p hp => ⟨l, List.mem_append_left _ hl, p, [], hp, (List.append_nil p).symm⟩)
      fun l hl => ⟨l, List.mem_append_left _ hl, fun _ h => h⟩,
    hm.mono fun m hm => ⟨m, List.mem_append_left _ hm, fun _ h => h⟩⟩

/-- A joined frame keeps what its second part does. -/
theorem joinR {σ : State C Γ} {τ : State C Δ} (h : Keeps σ₀ G σ τ) : Keeps σ₀ (F.join G) σ τ := by
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := h
  exact ⟨st, hp, e, rfl,
    hs.mono (fun l hl p hp => ⟨l, List.mem_append_right _ hl, p, [], hp, (List.append_nil p).symm⟩)
      fun l hl => ⟨l, List.mem_append_right _ hl, fun _ h => h⟩,
    hm.mono fun m hm => ⟨m, List.mem_append_right _ hm, fun _ h => h⟩⟩

/-- The locals play no part at the end. -/
theorem withEnv {σ : State C Γ} {τ : State C Δ} (h : Keeps σ₀ F σ τ) (e : TEnv C τ.H Ε) :
    Keeps σ₀ F σ (τ.withEnv e) := by
  obtain ⟨st, hp, e', rfl, hs, hm⟩ := h
  exact ⟨st, hp, e, rfl, hs, hm⟩

/-- Nor at the start. -/
theorem envL {σ : State C Γ} {τ : State C Δ} (e : TEnv C σ.H Ε)
    (h : Keeps σ₀ F (σ.withEnv e) τ) : Keeps σ₀ F σ τ := h

/-- A storage write kept to `F`: `bank.balances[i] = 0;`. -/
theorem withStorage (σ : State C Γ) {st : Storage C} (h : KeptSt σ₀ F σ.storage st) :
    Keeps σ₀ F σ (σ.withStorage st) := ⟨st, σ.heap, σ.env, rfl, h, KeptMem.refl _⟩

/-- A memory write kept to `F`: `xs[i] = 0;`. -/
theorem withHeap (σ : State C Γ) {hp : Heap σ.H} (h : KeptMem σ₀ F σ.heap hp) :
    Keeps σ₀ F σ (σ.withHeap hp) := ⟨σ.storage, hp, σ.env, rfl, KeptSt.refl _, h⟩

/-- A write to a local: `i = i + 1;`. -/
theorem env (σ : State C Γ) (e : TEnv C σ.H Δ) : Keeps σ₀ F σ (σ.withEnv e) :=
  (refl σ).withEnv e

/-- A run that changes locals only. -/
theorem ofView {σ : State C Γ} {τ : State C Δ} (h : TGFrame .view σ τ) : Keeps σ₀ F σ τ := by
  obtain ⟨st, H, hp, e, net, sb, tx⟩ := τ
  obtain ⟨hH, hhp, hsb, htx, hk⟩ := h
  have hk' : st = σ.storage ∧ net = σ.net := hk (by decide)
  have hsb' : sb = σ.selfBalance := hsb (by decide)
  clear hk hsb
  dsimp only at hH hhp htx
  subst hH htx hsb'
  obtain ⟨rfl, rfl⟩ := hk'
  cases hhp
  exact ⟨σ.storage, σ.heap, e, rfl, KeptSt.refl _, KeptMem.refl _⟩

/-- No object is allocated. -/
theorem heq_H {σ : State C Γ} {τ : State C Δ} (h : Keeps σ₀ F σ τ) : τ.H = σ.H := by
  obtain ⟨st, hp, e, rfl, -⟩ := h; rfl

/-- The transaction is the same. -/
theorem tx {σ : State C Γ} {τ : State C Δ} (h : Keeps σ₀ F σ τ) : τ.tx = σ.tx := by
  obtain ⟨st, hp, e, rfl, -⟩ := h; rfl

/-- The contract's funds are the same. -/
theorem bal {σ : State C Γ} {τ : State C Δ} (h : Keeps σ₀ F σ τ) :
    τ.selfBalance = σ.selfBalance := by
  obtain ⟨st, hp, e, rfl, -⟩ := h; rfl

end Keeps

end Kept

end Solidity.LoopFrames
