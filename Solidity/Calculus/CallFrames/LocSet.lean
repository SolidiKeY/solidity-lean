import Solidity.Semantics.Run

/-!
# Typed location sets

The location sets a callee declares (KeY's `assignable`, Dafny's `modifies`
and `reads`), below the granularity of the roots.  `LocPat C ps T` is a
location of type `T` over the callee's parameters `ps`: a state variable, a
storage parameter, a member, an entry at a key (`balances[to]`), or every
entry (`balances[*]`).  A member needs its lookup proof and an index its key
type, so an ill-typed location cannot be written (Gate G0).

A pattern is compared by its symbolic reading `Sym` (the base and the steps),
and read in a state as a `Shape`: the root's name and one label per step,
`none` for a wildcard.  A shape *covers* a reference it is a prefix of
(`balances` covers `balances[a]`) and is *apart* from one it parts from
(`balances[a]` from `balances[b]`, `a ≠ b`).

`Storage.FramedBy S st st'` is the frame: every value apart from `S` is kept,
and every array not covered by `S` keeps its length, so a write of
`values[i]` keeps `values.length`.  A save at a covered reference is framed
(`Storage.FramedBy.save`), which the checker (`CallFrames/Check.lean`) lifts
to programs.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {Γ : Ctx}

/-! ## Patterns -/

/-- A typed storage location over `Γ`: the locations `assignable` and `reads`
name.  A key is a parameter, a literal or a value of the environment
(`balances[msg.sender]`), read where the callee is entered. -/
inductive LocPat (C : Contract) (Γ : Ctx) : Ty → Type where
  /-- A state variable: `total`. -/
  | root {T : Ty} (r : Name) (h : C.rootType r = some T) : LocPat C Γ T
  /-- What a storage parameter names: `p` of `Person storage p`. -/
  | alias {R : RefTy} (i : Idx Γ (.alias R)) : LocPat C Γ (.ref R)
  /-- A member: `p.age`. -/
  | field {s : Name} {T : Ty} (b : LocPat C Γ (.struct s)) (f : Name)
      (h : C.fieldType s f = some T) : LocPat C Γ T
  /-- An entry: `balances[to]`. -/
  | index {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) (b : LocPat C Γ (.ref R))
      (i : Simple C Γ k) : LocPat C Γ V
  /-- Every entry: `balances[*]`. -/
  | all {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) (b : LocPat C Γ (.ref R)) :
      LocPat C Γ V

/-- A location set over `Γ`: what `assignable balances[from], balances[to];`
or `reads owner;` declares, each location at its type. -/
abbrev LocSet (C : Contract) (Γ : Ctx) := List ((T : Ty) × LocPat C Γ T)

/-! ## Symbolic readings -/

/-- A simple value without its type index, for the comparison of two keys. -/
inductive KeyCode where
  | lit (p : PrimTy) (n : Int)
  | bool (b : Bool)
  | loc (p : PrimTy) (n : Nat)
  | env (k : EnvKey)
  deriving DecidableEq

/-- The code of a key: `to` and `from` differ by position. -/
def keyCode {p : PrimTy} (s : Simple C Γ p) : KeyCode :=
  Simple.casesOn s (fun {p} n _ => .lit p n) (fun b => .bool b)
    (fun {p} i => .loc p i.toNat) (fun k _ => .env k)

/-- Two keys of one code are one key of one type. -/
theorem keyCode_inj {p q : PrimTy} (a : Simple C Γ p) (b : Simple C Γ q)
    (h : keyCode a = keyCode b) : (⟨p, a⟩ : (p : PrimTy) × Simple C Γ p) = ⟨q, b⟩ := by
  cases a <;> cases b <;> simp only [keyCode, KeyCode.lit.injEq, KeyCode.bool.injEq,
    KeyCode.loc.injEq, KeyCode.env.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · subst h; rfl
  · obtain ⟨rfl, h⟩ := h; cases Idx.toNat_inj _ _ h; rfl
  · rename_i h₁ _ h₂; subst h₁ h₂; cases h; rfl

/-- A step of a symbolic location. -/
inductive Step (C : Contract) (Γ : Ctx) where
  | field (f : Name)
  | key (p : PrimTy) (k : Simple C Γ p)
  | idx (k : Simple C Γ .uint)
  | any

/-- What a symbolic location starts at: a root, or a storage parameter. -/
inductive Base (C : Contract) (Γ : Ctx) where
  | root (r : Name)
  | alias (R : RefTy) (i : Idx Γ (.alias R))

/-- A location without its type index: its base and its steps in order. -/
structure Sym (C : Contract) (Γ : Ctx) where
  base : Base C Γ
  steps : List (Step C Γ)

/-- One step further: `balances` to `balances[to]`. -/
def Sym.snoc (y : Sym C Γ) (s : Step C Γ) : Sym C Γ := ⟨y.base, y.steps ++ [s]⟩

/-- The step an index takes: a mapping's key, an array's index. -/
def stepOf {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) : Simple C Γ k → Step C Γ :=
  IndexTy.casesOn (motive := fun _ k _ _ => Simple C Γ k → Step C Γ) it
    (fun i => .key _ i) (fun _ i => .idx i)

/-- The symbolic reading of a pattern. -/
def LocPat.sym : {T : Ty} → LocPat C Γ T → Sym C Γ
  | _, l => LocPat.casesOn (motive := fun _ _ => Sym C Γ) l (fun r _ => ⟨.root r, []⟩)
    (fun {R} i => ⟨.alias R i, []⟩) (fun b f _ => (LocPat.sym b).snoc (.field f))
    (fun it b i => (LocPat.sym b).snoc (stepOf it i)) (fun _ b => (LocPat.sym b).snoc .any)
  termination_by structural _ l => l

/-- The symbolic readings of a location set. -/
def LocSet.syms (L : LocSet C Γ) : List (Sym C Γ) := L.map fun l => l.2.sym

/-! ## Comparison -/

/-- Every label `w` may denote, `d` denotes: `[*]` over `[a]`, or the same
step. -/
def Step.le (d w : Step C Γ) : Bool :=
  Step.casesOn d
    (fun f => Step.casesOn w (fun g => decide (f = g)) (fun _ _ => false) (fun _ => false) false)
    (fun _ k => Step.casesOn w (fun _ => false) (fun _ k' => decide (keyCode k = keyCode k'))
      (fun _ => false) false)
    (fun k => Step.casesOn w (fun _ => false) (fun _ _ => false)
      (fun k' => decide (keyCode k = keyCode k')) false)
    true

/-- `d` is a prefix of `w`, step by step. -/
def Step.prefixes : List (Step C Γ) → List (Step C Γ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | d :: ds, w :: ws => d.le w && Step.prefixes ds ws

/-- `d` and `w` are comparable: one is a prefix of the other. -/
def Step.touches : List (Step C Γ) → List (Step C Γ) → Bool
  | [], _ => true
  | _ :: _, [] => true
  | d :: ds, w :: ws => d.le w && Step.touches ds ws

/-- The same root, or the same storage parameter. -/
def Base.same (a b : Base C Γ) : Bool :=
  Base.casesOn a
    (fun r => Base.casesOn b (fun r' => decide (r = r')) (fun _ _ => false))
    (fun _ i => Base.casesOn b (fun _ => false) (fun _ j => decide (i.toNat = j.toNat)))

/-- `d` covers `w` symbolically: `balances[to]` is covered by `balances[to]`,
`balances[*]` and `balances`. -/
def Sym.covers (d w : Sym C Γ) : Bool := d.base.same w.base && Step.prefixes d.steps w.steps

/-- `d` meets `w` symbolically: `balances[to]` meets `balances`. -/
def Sym.meets (d w : Sym C Γ) : Bool := d.base.same w.base && Step.touches d.steps w.steps

/-- Two steps no state reads alike: two members, or two literal keys. -/
def Step.parts (d e : Step C Γ) : Bool :=
  Step.casesOn d
    (fun f => Step.casesOn e (fun g => decide (f ≠ g)) (fun _ _ => false) (fun _ => false) false)
    (fun _ k => Step.casesOn e (fun _ => false)
      (fun _ k' => litParts (keyCode k) (keyCode k')) (fun _ => false) false)
    (fun k => Step.casesOn e (fun _ => false) (fun _ _ => false)
      (fun k' => litParts (keyCode k) (keyCode k')) false)
    false
where
  /-- Two distinct literals of one type. -/
  litParts : KeyCode → KeyCode → Bool
    | .lit p n, .lit q m => decide (p = q) && decide (n ≠ m)
    | .bool b, .bool c => b != c
    | _, _ => false

/-- Two step lists part at a common position. -/
def Step.partsAll : List (Step C Γ) → List (Step C Γ) → Bool
  | d :: ds, e :: es => d.parts e || Step.partsAll ds es
  | _, _ => false

/-- Two locations that share no storage in any state: two roots, or a path
that parts at a member or a literal key.  `balances[a]` and `balances[b]` are
not: their keys may be equal. -/
def Sym.disjoint (d e : Sym C Γ) : Bool :=
  match d.base, e.base with
  | .root r, .root r' => decide (r ≠ r') || Step.partsAll d.steps e.steps
  | .alias _ i, .alias _ j => decide (i.toNat = j.toNat) && Step.partsAll d.steps e.steps
  | _, _ => false

/-- Two location sets that share no storage in any state (`assignable
balances[*]` and `reads owner`), decided. -/
def LocSet.disjoint (L R : LocSet C Γ) : Bool :=
  L.syms.all fun d => R.syms.all fun e => d.disjoint e

/-! ## Shapes -/

/-- A location in a state: the root and a label per step, `none` for `[*]`. -/
structure Shape where
  root : Name
  steps : List (Option Selector)

/-- The label a step denotes in the state it is read in. -/
def Step.label (σ : State C Γ) : Step C Γ → Option Selector
  | .field f => some (.field f)
  | .key p k => some (.key ⟨p, k.evalT σ⟩)
  | .idx k => some (.idx (k.evalT σ))
  | .any => none

/-- The base in a state: none for a storage parameter bound to nothing. -/
def Base.shape (σ : State C Γ) : Base C Γ → Option Shape
  | .root r => some ⟨r, []⟩
  | .alias R i => (TEnv.get i σ.env : Option (SRef C (.ref R))).map fun r =>
      ⟨r.root, r.path.labels.map some⟩

/-- The shape a symbolic location denotes in a state. -/
def Sym.shape (σ : State C Γ) (y : Sym C Γ) : Option Shape :=
  (y.base.shape σ).map fun s => ⟨s.root, s.steps ++ y.steps.map (Step.label σ)⟩

/-- The shapes of symbolic locations in a state. -/
def shapesOf (σ : State C Γ) (L : List (Sym C Γ)) : List Shape := L.filterMap (Sym.shape σ)

/-- **The locations a set denotes where the callee is entered**: `assignable
balances[to]` at the value `to` has there. -/
def LocSet.shapes (σ : State C Γ) (L : LocSet C Γ) : List Shape := shapesOf σ L.syms

/-- A label pattern matches a label. -/
def Hit (a : Option Selector) (b : Selector) : Prop := ∀ x, a = some x → x = b

/-- The steps are a prefix of the labels. -/
def CoversL : List (Option Selector) → List Selector → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: s, b :: l => Hit a b ∧ CoversL s l

/-- The steps match the labels, one for one. -/
def FitsL : List (Option Selector) → List Selector → Prop
  | [], [] => True
  | a :: s, b :: l => Hit a b ∧ FitsL s l
  | _, _ => False

/-- The steps and the labels part at a common position. -/
def PartsL : List (Option Selector) → List Selector → Prop
  | a :: s, b :: l => ¬ Hit a b ∨ PartsL s l
  | _, _ => False

/-- Two label lists part at a common position. -/
def PartL : List Selector → List Selector → Prop
  | a :: s, b :: l => a ≠ b ∨ PartL s l
  | _, _ => False

/-- `s` covers `r`: it names `r` or a location `r` is part of. -/
def Shape.Covers (s : Shape) {U : Ty} (r : SRef C U) : Prop :=
  s.root = r.root ∧ CoversL s.steps r.path.labels

/-- `s` names exactly the location `r`. -/
def Shape.Fits (s : Shape) {U : Ty} (r : SRef C U) : Prop :=
  s.root = r.root ∧ FitsL s.steps r.path.labels

/-- `s` and `r` share no storage. -/
def Shape.Apart (s : Shape) {U : Ty} (r : SRef C U) : Prop :=
  s.root ≠ r.root ∨ PartsL s.steps r.path.labels

/-- `r` shares no storage with the locations `S`: `balances[c]` with
`balances[a], balances[b]` when `c ≠ a` and `c ≠ b`. -/
def Outside (S : List Shape) {U : Ty} (r : SRef C U) : Prop := ∀ s ∈ S, s.Apart r

/-! ### Laws of labels -/

theorem coversL_append {s t : List (Option Selector)} {l m : List Selector}
    (h : FitsL s l) (h' : CoversL t m) : CoversL (s ++ t) (l ++ m) := by
  induction s generalizing l with
  | nil => cases l with
    | nil => exact h'
    | cons => exact h.elim
  | cons a s ih => cases l with
    | nil => exact h.elim
    | cons b l => exact ⟨h.1, ih h.2⟩

theorem fitsL_append {s t : List (Option Selector)} {l m : List Selector}
    (h : FitsL s l) (h' : FitsL t m) : FitsL (s ++ t) (l ++ m) := by
  induction s generalizing l with
  | nil => cases l with
    | nil => exact h'
    | cons => exact h.elim
  | cons a s ih => cases l with
    | nil => exact h.elim
    | cons b l => exact ⟨h.1, ih h.2⟩

/-- Exact labels match exactly themselves. -/
theorem fitsL_some : (l m : List Selector) → (FitsL (l.map some) m ↔ l = m)
  | [], [] => ⟨fun _ => rfl, fun _ => trivial⟩
  | [], _ :: _ => ⟨False.elim, nofun⟩
  | _ :: _, [] => ⟨False.elim, nofun⟩
  | a :: l, b :: m => by
    simp only [List.map_cons, FitsL, fitsL_some l m, Hit, Option.some.injEq, forall_eq',
      List.cons.injEq]

/-- A location that fits a shape past exact labels goes through them. -/
theorem fitsL_some_append : (l : List Selector) → (t : List (Option Selector)) →
    (m : List Selector) → FitsL (l.map some ++ t) m → ∃ m', m = l ++ m' ∧ FitsL t m'
  | [], _, m, h => ⟨m, rfl, h⟩
  | _ :: _, _, [], h => h.elim
  | a :: l, t, b :: m, h => by
    obtain ⟨m', rfl, h'⟩ := fitsL_some_append l t m h.2
    cases h.1 a rfl
    exact ⟨m', rfl, h'⟩

/-- Covered and parted locations part. -/
theorem partL_of_covers : (s : List (Option Selector)) → (l m : List Selector) →
    CoversL s l → PartsL s m → PartL l m
  | _ :: s, _ :: l, _ :: m, h, h' => by
    rcases h' with h' | h'
    · refine .inl fun e => h' ?_
      cases e
      exact h.1
    · exact .inr (partL_of_covers s l m h.2 h')

/-- A covered location and one not covered part, or the second is strictly
above the first: `values` above `values[i]`. -/
theorem part_or_above : (s : List (Option Selector)) → (l m : List Selector) →
    CoversL s l → ¬ CoversL s m → PartL l m ∨ ∃ a t, l = m ++ a :: t
  | [], _, _, _, h' => (h' trivial).elim
  | _ :: _, a :: l, [], _, _ => .inr ⟨a, l, rfl⟩
  | x :: s, a :: l, b :: m, h, h' => by
    by_cases e : a = b
    · subst e
      rcases part_or_above s l m h.2 (fun hc => h' ⟨h.1, hc⟩) with h | ⟨c, t, rfl⟩
      · exact .inl (.inr h)
      · exact .inr ⟨c, t, rfl⟩
    · exact .inl (.inl e)

theorem not_covers_of_parts : (s : List (Option Selector)) → (m : List Selector) →
    PartsL s m → ¬ CoversL s m
  | _ :: s, _ :: m, h, h' => h.elim (· h'.1) (not_covers_of_parts s m · h'.2)

/-- A location parted from is parted from below too. -/
theorem partsL_append : (s : List (Option Selector)) → (l m : List Selector) →
    PartsL s l → PartsL s (l ++ m)
  | _ :: s, _ :: l, m, h => h.imp id (partsL_append s l m)

theorem Shape.Apart.append {s : Shape} {U W : Ty} {r : SRef C U} (h : s.Apart r) (q : Path U W) :
    s.Apart (r.append q) := by
  refine h.imp id fun h => ?_
  show PartsL s.steps (r.path.append q).labels
  rw [Path.labels_append]
  exact partsL_append _ _ _ h

theorem Shape.Apart.not_covers {s : Shape} {U : Ty} {r : SRef C U} (h : s.Apart r) :
    ¬ s.Covers r :=
  fun hc => h.elim (· hc.1) (not_covers_of_parts _ _ · hc.2)

/-- What is below a location outside `S` is outside `S`: `persons[a].age` with
`persons[a]`. -/
theorem Outside.append {S : List Shape} {U W : Ty} {r : SRef C U} (h : Outside S r)
    (q : Path U W) : Outside S (r.append q) := fun s hs => (h s hs).append q

/-! ## Saves -/

/-- Two typed paths whose labels part, part (`Path.Diverges`). -/
theorem diverges_of_partL : {T U W : Ty} → (p : Path T U) → (q : Path T W) →
    PartL p.labels q.labels → Path.Diverges p q
  | _, _, _, .nil, q, h => by rw [Path.labels_nil] at h; exact h.elim
  | _, _, _, .field hf p, .nil, h | _, _, _, .at _ p, .nil, h | _, _, _, .atF _ p, .nil, h
  | _, _, _, .key _ p, .nil, h => by
    simp only [Path.labels_nil, Path.labels_field, Path.labels_at, Path.labels_atF,
      Path.labels_key, PartL] at h
  | _, _, _, @Path.field s f T U hf p, @Path.field _ g T' _ hg q, h => by
    rw [Path.labels_field, Path.labels_field] at h
    by_cases e : f = g
    · subst e
      have hT : T = T' := Option.some.inj (hf.symm.trans hg)
      subst hT
      exact .fieldIn hf (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .field hf hg p q e
  | _, _, _, .at i p, .at j q, h => by
    rw [Path.labels_at, Path.labels_at] at h
    by_cases e : i = j
    · subst e; exact .atIn i (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .at p q e
  | _, _, _, .atF i p, .atF j q, h => by
    rw [Path.labels_atF, Path.labels_atF] at h
    by_cases e : i = j
    · subst e; exact .atFIn i (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .atF p q e
  | _, _, _, .key i p, .key j q, h => by
    rw [Path.labels_key, Path.labels_key] at h
    by_cases e : i = j
    · subst e; exact .keyIn i (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .key p q e

/-- The live length of an array, `0` at the other types: the part of a value
a write below it keeps. -/
def size : {T : Ty} → SVal T → Nat
  | _, @SVal.array _ n _ _ _ => n
  | _, _ => 0

/-- **A save strictly below a value keeps its length**: `values[i] = v;`
keeps `values.length`. -/
theorem size_saveM_below : {T U W : Ty} → (p : Path T U) → (q : Path T W) → (x x' : SVal T) →
    (v : SVal U) → (∃ a t, p.labels = q.labels ++ a :: t) → x.saveM p v = some x' →
    (x'.findM q).map size = (x.findM q).map size
  | _, _, _, .nil, q, _, _, _, h, _ => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_nil] at h
    exact absurd h.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | _, _, _, .field hf p, .nil, .struct fs, x', v, _, hs => by
    simp only [SVal.saveM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨_, _, rfl⟩ := hs
    simp only [SVal.findM, Option.map_some, size]
  | _, _, _, .at i p, .nil, .array e sh hn, x', v, _, hs => by
    simp only [SVal.saveM] at hs
    split at hs
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, _, rfl⟩ := hs
      simp only [SVal.findM, Option.map_some, size, List.length_take, List.length_set,
        List.length_append, SVec.length_toList]
      congr 1
      omega
    · simp only [reduceCtorEq] at hs
  | _, _, _, .atF i p, .nil, .fixed e, x', v, _, hs => by
    simp only [SVal.saveM] at hs
    split at hs
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, _, rfl⟩ := hs
      simp only [SVal.findM, Option.map_some, size]
    · simp only [reduceCtorEq] at hs
  | _, _, _, .key k p, .nil, .map m d, x', v, _, hs => by
    simp only [SVal.saveM] at hs
    split at hs <;>
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, _, rfl⟩ := hs
      simp only [SVal.findM, Option.map_some, size]
  | _, _, _, @Path.field s f T U hf p, @Path.field _ g T' _ hg q, .struct fs, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_field, Path.labels_field, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    have hT : T = T' := Option.some.inj (hf.symm.trans hg)
    subst hT
    simp only [SVal.saveM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    simp only [SVal.findM, SFields.get_set_same]
    exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
  | _, _, _, .at i p, .at j q, .array e sh hn, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_at, Path.labels_at, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    simp only [SVal.saveM] at hs
    split at hs
    · rename_i x0 hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      have hl : i.1.toNat < (e.toList ++ sh.toList).length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [SVal.findM, SVec.toList_ofList, SList.toList_ofList, List.take_append_drop,
        List.getElem?_set_self hl, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
    · simp only [reduceCtorEq] at hs
  | _, _, _, .atF i p, .atF j q, .fixed e, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_atF, Path.labels_atF, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    simp only [SVal.saveM] at hs
    split at hs
    · rename_i x0 hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      have hl : i.1.toNat < e.toList.length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [SVal.findM, SVec.toList_set, List.getElem?_set_self hl, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
    · simp only [reduceCtorEq] at hs
  | _, _, _, .key k p, .key j q, .map m d, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_key, Path.labels_key, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    simp only [SVal.saveM] at hs
    split at hs
    · rename_i x0 hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      simp only [SVal.findM, SMap.toList_ofList, Semantics.lookupBy_setBy_self, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
    · rename_i hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      simp only [SVal.findM, SMap.toList_ofList, Semantics.lookupBy_setBy_self, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy

/-! ## The storage frame -/

/-- **`st'` is `st` outside the locations `S`**: every value that shares no
storage with `S` is the same, and so is the length of every array `S` does
not cover (`values.length` past a write of `values[i]`). -/
structure FramedBy (S : List Shape) (st st' : Storage C) : Prop where
  find : ∀ {U : Ty} (r : SRef C U), Outside S r → st'.find r = st.find r
  size : ∀ {U : Ty} (r : SRef C U), (∀ s ∈ S, ¬ s.Covers r) →
    (st'.find r).map size = (st.find r).map size

namespace FramedBy

variable {S : List Shape} {st st₁ st₂ : Storage C}

theorem refl (S : List Shape) (st : Storage C) : FramedBy S st st :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem trans (h : FramedBy S st st₁) (h' : FramedBy S st₁ st₂) : FramedBy S st st₂ :=
  ⟨fun r hr => (h'.find r hr).trans (h.find r hr), fun r hr => (h'.size r hr).trans (h.size r hr)⟩

/-- An array outside the set's cover keeps its length. -/
theorem len (h : FramedBy S st st₁) {E : Ty} (r : SRef C (.ref (.array E)))
    (hr : ∀ s ∈ S, ¬ s.Covers r) : st₁.len r = st.len r := by
  have hs := h.size r hr
  unfold Storage.len
  cases h₁ : st₁.find r with
  | none =>
    rw [h₁] at hs
    cases h₀ : st.find r with
    | none => rfl
    | some v => rw [h₀] at hs; cases hs
  | some v =>
    rw [h₁] at hs
    cases h₀ : st.find r with
    | none => rw [h₀] at hs; cases hs
    | some w =>
      rw [h₀] at hs
      cases v with
      | array e sh hn =>
        cases w with
        | array e' sh' hn' =>
          have hs := Option.some.inj hs
          simp only [CallFrames.size] at hs
          subst hs
          rfl

/-- **A save at a covered location is framed**: `balances[to] = v;` by
`assignable balances[to]`. -/
theorem save {U : Ty} {r : SRef C U} {v : SVal U} (hr : ∃ s ∈ S, s.Covers r)
    (h : st.save r v = some st₁) : FramedBy S st st₁ := by
  obtain ⟨s, hs, hroot, hsteps⟩ := hr
  unfold Storage.save at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, hx, rfl⟩ := h
  rw [SVal.save_eq_saveM] at hx
  have key : ∀ {W : Ty} (q : SRef C W), (r.root = q.root → PartL r.path.labels q.path.labels) →
      Storage.find (SFields.set st r.hroot x) q = st.find q := by
    intro W q hq
    unfold Storage.find
    by_cases e : r.root = q.root
    · obtain ⟨n, hn, p⟩ := r
      obtain ⟨m, hm, q⟩ := q
      cases e
      have hT := Option.some.inj (hn.symm.trans hm)
      subst hT
      rw [SFields.get_set_same, SVal.find_eq_findM, SVal.find_eq_findM]
      exact SVal.findM_saveM_diverges (diverges_of_partL p q (hq rfl)) _ v hx
    · rw [SFields.get_set_ne _ _ _ e]
  refine ⟨fun q hq => key q fun e => ?_, fun q hq => ?_⟩
  · exact partL_of_covers _ _ _ hsteps ((hq s hs).resolve_left fun hn => hn (hroot.trans e))
  · by_cases e : r.root = q.root
    · rcases part_or_above _ _ q.path.labels hsteps
        (fun hc => hq s hs ⟨hroot.trans e, hc⟩) with hp | ha
      · rw [key q fun _ => hp]
      · obtain ⟨n, hn, p⟩ := r
        obtain ⟨m, hm, q⟩ := q
        cases e
        have hT := Option.some.inj (hn.symm.trans hm)
        subst hT
        unfold Storage.find
        rw [SFields.get_set_same, SVal.find_eq_findM, SVal.find_eq_findM]
        exact size_saveM_below p q _ _ v ha hx
    · rw [key q fun h => absurd h e]

/-- An assignment at a covered location is framed. -/
theorem write {U : Ty} {r : SRef C U} {v : SVal U} (hr : ∃ s ∈ S, s.Covers r)
    (h : st.write r v = some st₁) : FramedBy S st st₁ := by
  unfold Storage.write at h
  split at h
  · exact save hr h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact save hr h

/-- `delete balances[a];` at a covered location is framed. -/
theorem delete {U : Ty} {r : SRef C U} (hr : ∃ s ∈ S, s.Covers r)
    (h : st.delete r = some st₁) : FramedBy S st st₁ := by
  unfold Storage.delete at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  exact save hr h

/-- `values.push(v);` with `values` covered is framed. -/
theorem push {E : Ty} {r : SRef C (.ref (.array E))} {val : SVal E → Option (SVal E)}
    (hr : ∃ s ∈ S, s.Covers r) (h : st.push r val = some st₁) : FramedBy S st st₁ := by
  unfold Storage.push at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · exact save hr h
  · cases h

/-- `values.push()` as a place, with `values` covered, is framed. -/
theorem pushPlace {E : Ty} {r : SRef C (.ref (.array E))} {n : PrimTy.uint.Denote}
    (hr : ∃ s ∈ S, s.Covers r) (h : st.pushPlace r = some (st₁, n)) : FramedBy S st st₁ :=
  push hr (Storage.push_of_pushPlace h)

/-- `values.pop();` with `values` covered is framed. -/
theorem pop {E : Ty} {r : SRef C (.ref (.array E))} {keep : Bool}
    (hr : ∃ s ∈ S, s.Covers r) (h : st.pop keep r = some st₁) : FramedBy S st st₁ := by
  unfold Storage.pop at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
  · exact save hr h

/-- A larger set frames more. -/
theorem mono {S' : List Shape} (hS : ∀ s ∈ S, s ∈ S') (h : FramedBy S st st₁) :
    FramedBy S' st st₁ :=
  ⟨fun r hr => h.find r fun s hs => hr s (hS s hs),
    fun r hr => h.size r fun s hs => hr s (hS s hs)⟩

end FramedBy

/-! ## Symbolic comparison is sound -/

/-- A step below another denotes at least its labels. -/
theorem Step.le_sound (σ : State C Γ) {d w : Step C Γ} (h : d.le w = true) {b : Selector}
    (hw : Hit (w.label σ) b) : Hit (d.label σ) b := by
  cases d <;> cases w <;> simp only [Step.le, Bool.false_eq_true, decide_eq_true_eq] at h
  · subst h; exact hw
  · cases keyCode_inj _ _ h; exact hw
  · cases keyCode_inj _ _ h; exact hw
  all_goals exact fun _ h => by cases h

theorem Step.prefixes_sound (σ : State C Γ) : (ds ws : List (Step C Γ)) → (l : List Selector) →
    Step.prefixes ds ws = true → FitsL (ws.map (Step.label σ)) l →
    CoversL (ds.map (Step.label σ)) l
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => h.elim
  | d :: ds, w :: ws, b :: l, h, hf => by
    simp only [Step.prefixes, Bool.and_eq_true] at h
    exact ⟨Step.le_sound σ h.1 hf.1, Step.prefixes_sound σ ds ws l h.2 hf.2⟩

theorem Step.touches_sound (σ : State C Γ) : (ds ws : List (Step C Γ)) → (l : List Selector) →
    Step.touches ds ws = true → FitsL (ws.map (Step.label σ)) l →
    ¬ PartsL (ds.map (Step.label σ)) l
  | [], _, _, _, _ => id
  | _ :: _, _, [], _, _ => id
  | _ :: _, [], _ :: _, _, h => h.elim
  | d :: ds, w :: ws, b :: l, h, hf => by
    simp only [Step.touches, Bool.and_eq_true] at h
    exact fun hp => hp.elim (· (Step.le_sound σ h.1 hf.1))
      (Step.touches_sound σ ds ws l h.2 hf.2)

theorem Base.same_sound {a b : Base C Γ} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Base.same, Bool.false_eq_true, decide_eq_true_eq] at h
  · rw [h]
  · rename_i R i R' j
    have h' := i.getElem?_toNat.symm.trans ((congrArg (Γ[·]?) h).trans j.getElem?_toNat)
    cases h'
    rw [Idx.toNat_inj _ _ h]

/-- `r` is a location `y` names, past the base `y` starts at. -/
theorem fits_split {σ : State C Γ} {y : Sym C Γ} {s b : Shape} {U : Ty} {r : SRef C U}
    (hs : y.shape σ = some s) (hb : y.base.shape σ = some b) (hf : s.Fits r) :
    ∃ l m, r.path.labels = l ++ m ∧ b.steps = l.map some ∧ b.root = r.root ∧
      FitsL (y.steps.map (Step.label σ)) m := by
  unfold Sym.shape at hs
  rw [hb] at hs
  cases hs
  have hex : ∃ l : List Selector, b.steps = l.map some := by
    cases hy : y.base with
    | root r => rw [hy] at hb; cases hb; exact ⟨[], rfl⟩
    | alias R i =>
      rw [hy] at hb
      simp only [Base.shape, Option.map_eq_some_iff] at hb
      obtain ⟨r, _, rfl⟩ := hb
      exact ⟨r.path.labels, rfl⟩
  obtain ⟨l, hl⟩ := hex
  have hf2 : FitsL (b.steps ++ y.steps.map (Step.label σ)) r.path.labels := hf.2
  rw [hl] at hf2
  obtain ⟨m, hm, hm'⟩ := fitsL_some_append l _ _ hf2
  exact ⟨l, m, hm, hl, hf.1, hm'⟩

/-- A location the symbolic check covers is covered in every state. -/
theorem Sym.covers_sound {σ : State C Γ} {d w : Sym C Γ} (h : d.covers w = true) {s : Shape}
    (hs : w.shape σ = some s) {U : Ty} {r : SRef C U} (hf : s.Fits r) :
    ∃ s', d.shape σ = some s' ∧ s'.Covers r := by
  simp only [Sym.covers, Bool.and_eq_true] at h
  have hb := Base.same_sound h.1
  cases hbs : w.base.shape σ with
  | none => unfold Sym.shape at hs; rw [hbs] at hs; cases hs
  | some b =>
    obtain ⟨l, m, hl, hbl, hr, hm⟩ := fits_split hs hbs hf
    refine ⟨⟨b.root, b.steps ++ d.steps.map (Step.label σ)⟩, ?_, hr, ?_⟩
    · unfold Sym.shape; rw [hb, hbs]; rfl
    · rw [hl]
      refine coversL_append ?_ (Step.prefixes_sound σ _ _ _ h.2 hm)
      rw [hbl]
      exact (fitsL_some l l).2 rfl

/-- A location the symbolic check meets is met in every state. -/
theorem Sym.meets_sound {σ : State C Γ} {d w : Sym C Γ} (h : d.meets w = true) {s : Shape}
    (hs : w.shape σ = some s) {U : Ty} {r : SRef C U} (hf : s.Fits r) :
    ∃ s', d.shape σ = some s' ∧ ¬ s'.Apart r := by
  simp only [Sym.meets, Bool.and_eq_true] at h
  have hb := Base.same_sound h.1
  cases hbs : w.base.shape σ with
  | none => unfold Sym.shape at hs; rw [hbs] at hs; cases hs
  | some b =>
    obtain ⟨l, m, hl, hbl, hr, hm⟩ := fits_split hs hbs hf
    refine ⟨⟨b.root, b.steps ++ d.steps.map (Step.label σ)⟩, ?_, ?_⟩
    · unfold Sym.shape; rw [hb, hbs]; rfl
    · rintro (hp | hp)
      · exact hp hr
      · rw [hl, hbl] at hp
        revert hp
        show ¬ PartsL (l.map some ++ _) (l ++ m)
        clear hl hbl hf hs
        induction l with
        | nil => exact Step.touches_sound σ _ _ _ h.2 hm
        | cons a l ih => exact fun hp => hp.elim (fun h => h fun _ e => (Option.some.inj e).symm) ih

end Solidity.CallFrames
