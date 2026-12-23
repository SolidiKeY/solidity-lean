import Solidity.Calculus.LoopFrames.Footprint
import Solidity.Calculus.CloseFrame
import Solidity.Semantics.RunFrame

/-!
# The places a storage location names

A location of `Calculus/LoopFrames/Locations.lean` denotes places in the state
where the loop starts (`FLoc.At`, by the labels of a storage reference):
`accounts[k].balance` the one place its key has there, `bank.balances[*]` the
place of every entry.  The syntactic comparisons (`covers`, `apart`,
`strictlyBelow`) are sound for it: two locations found apart name no two paths
that meet.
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

end Solidity.LoopFrames
