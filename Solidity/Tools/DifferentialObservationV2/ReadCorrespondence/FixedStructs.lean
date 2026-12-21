import Solidity.Tools.DifferentialObservationV2.ReadCorrespondence

/-! # R7(a): fixed arrays of structs

`contractRoots` leaves out fixed arrays of reference types. This module takes the
top-level fixed arrays of structs: element `i` of a `T[n]` with `T` a struct of `m`
slots starts at the array's slot plus `i·m` (`Layout.elementLayout (.slots m) i`), and
its roots are the struct's members' roots (`rootsOfFields`) shifted there. Fixed arrays
of other reference types, and such arrays inside structs, stay out. -/

namespace Solidity.Tools.DifferentialObservationV2.ReadCorrespondence

open Semantics (structDef lookupBy nodupKeysB)

/-- The slots one struct `s` takes, as `Layout.shape` places it. -/
def structSlots (s : Name) : Option Nat :=
  match Layout.shape Layout.depth [] "" (.ref (.struct s)) with
  | some (.slots m, _) => some m
  | _ => none

/-- The roots of a fixed array's struct elements from index `i`: element `i`'s members'
roots, shifted to `base + i·m`. -/
def structElemRoots {s : Name} (ms : List Layout.Entry) (m base : Nat) :
    Nat → List (SVal (.ref (.struct s))) → List Root
  | _, [] => []
  | i, .struct fs :: rest =>
    (rootsOfFields (Semantics.structWidths s) ms fs).map (Root.shift (base + i * m)) ++
      structElemRoots ms m base (i + 1) rest

/-- The fixed-array-of-struct roots among the members `fs`, in order. -/
def fixedStructFieldRoots (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → SFields fs → List Root
  | _, .nil => []
  | _, @SFields.cons x _ _ (@SVal.fixed (.ref (.struct s)) _ xs) rest =>
    (match es.find? (·.label == x), Layout.memberLayout s, structSlots s with
      | some e, some ms, some m => structElemRoots ms m e.slot 0 xs.toList
      | _, _, _ => []) ++ fixedStructFieldRoots es rest
  | _, .cons _ rest => fixedStructFieldRoots es rest

/-- The roots of a contract's top-level fixed arrays of structs. -/
def contractFixedStructRoots (C : Contract) (st : Storage C) : List Root :=
  match Layout.packedLayout C with
  | some es => fixedStructFieldRoots es st
  | none => []

theorem structElemRoots_fits {s : Name} (ms : List Layout.Entry) (m base : Nat) :
    ∀ (i : Nat) (ys : List (SVal (.ref (.struct s)))), ∀ r ∈ structElemRoots ms m base i ys, r.Fits
  | _, [], r, h => by simp [structElemRoots] at h
  | i, .struct fs :: rest, r, h => by
    simp only [structElemRoots, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨r', h', rfl⟩ := List.mem_map.mp h
      exact Root.shift_fits _ _ (rootsOfFields_fits _ ms fs r' h')
    · exact structElemRoots_fits ms m base (i + 1) rest r h

theorem fixedStructFieldRoots_fits (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (x : SFields fs) → ∀ r ∈ fixedStructFieldRoots es x, r.Fits
  | _, .nil, r, h => by simp [fixedStructFieldRoots] at h
  | _, @SFields.cons x _ _ (@SVal.fixed (.ref (.struct s)) _ xs) rest, r, h => by
    simp only [fixedStructFieldRoots, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact structElemRoots_fits _ _ _ 0 _ r h
      · simp at h
    · exact fixedStructFieldRoots_fits es rest r h
  | _, @SFields.cons _ _ _ (.prim _) rest, r, h | _, @SFields.cons _ _ _ (.struct _) rest, r, h
  | _, @SFields.cons _ _ _ (.array _ _ _) rest, r, h
  | _, @SFields.cons _ _ _ (@SVal.fixed (.prim _) _ _) rest, r, h
  | _, @SFields.cons _ _ _ (@SVal.fixed (.ref (.array _)) _ _) rest, r, h
  | _, @SFields.cons _ _ _ (@SVal.fixed (.ref (.fixed _ _)) _ _) rest, r, h
  | _, @SFields.cons _ _ _ (@SVal.fixed (.ref (.mapping _ _)) _ _) rest, r, h
  | _, @SFields.cons _ _ _ (.map _ _) rest, r, h =>
    fixedStructFieldRoots_fits es rest r (by simpa [fixedStructFieldRoots] using h)

/-- Every root of a contract's fixed arrays of structs lies within one slot. -/
theorem contractFixedStructRoots_fits (C : Contract) (st : Storage C) :
    ∀ r ∈ contractFixedStructRoots C st, r.Fits := by
  unfold contractFixedStructRoots
  split
  · exact fixedStructFieldRoots_fits _ st
  · simp

/-- Every root of a fixed array's struct elements is, unshifted, one of `rootsOfFields`'s
roots of the struct that `SVal.find` reads at `.atF j` (indices below `2^256`). -/
theorem structElemRoots_mem {s : Name} {n : Nat} (ms : List Layout.Entry) (m base : Nat)
    (xs : SVec (.ref (.struct s)) n) (hn : n ≤ 2 ^ 256) (r : Root)
    (h : r ∈ structElemRoots ms m base 0 xs.toList) :
    ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (fs : SFields (structDef s)) (r' : Root),
      (SVal.fixed xs).find (.atF ⟨(j : Int), hj⟩ .nil) = some (.struct fs) ∧
      r' ∈ rootsOfFields (Semantics.structWidths s) ms fs ∧ r = r'.shift (base + j * m) := by
  have key : ∀ (i : Nat) (ys : List (SVal (.ref (.struct s)))), r ∈ structElemRoots ms m base i ys →
      ∃ k fs r', ys[k]? = some (.struct fs) ∧ r' ∈ rootsOfFields (Semantics.structWidths s) ms fs ∧
        r = r'.shift (base + (i + k) * m) := by
    intro i ys
    induction ys generalizing i with
    | nil => simp [structElemRoots]
    | cons y rest ih =>
      cases y with
      | struct fs =>
        intro h
        simp only [structElemRoots, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨r', h', rfl⟩ := List.mem_map.mp h
          exact ⟨0, fs, r', rfl, h', by simp⟩
        · obtain ⟨k, fs', r', hk, h', hr⟩ := ih (i + 1) h
          exact ⟨k + 1, fs', r', by simpa using hk, h', by rw [hr, show i + 1 + k = i + (k + 1) by omega]⟩
  obtain ⟨j, fs, r', hy, h', rfl⟩ := key 0 _ h
  have hjn : j < n := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simpa [SVec.length_toList] using this
  have hj : PrimTy.uint.inRange (j : Int) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  refine ⟨j, hj, fs, r', ?_, h', by simp⟩
  rw [SVal.find_atF]; simp [hy, SVal.find_nil]

/-- Every root of a fixed array's struct elements carries the value `SVal.find` reads in
the array at some path (`.atF j`, then the member's), for fixed arrays of at most `2^256`
elements at or below it. Values only, as `ReadIn`. -/
theorem structElemRoots_read {s : Name} {n : Nat} (ms : List Layout.Entry) (m base : Nat)
    (xs : SVec (.ref (.struct s)) n) (hF : FixedBounded (.ref (.fixed (.ref (.struct s)) n)))
    (r : Root) (h : r ∈ structElemRoots ms m base 0 xs.toList) : ReadIn (SVal.fixed xs) r := by
  obtain ⟨j, hj, fs, r', hfind, hr', rfl⟩ := structElemRoots_mem ms m base xs (hF _ _ .nil) r h
  obtain ⟨f, T, hf, U, P, w, hw, hh⟩ :=
    rootsOfFields_read _ ms fs (structDef_nodup s)
      (fun f T hf E k q => hF E k (.atF ⟨(j : Int), hj⟩ (.field hf q))) r' hr'
  refine ⟨U, .atF ⟨(j : Int), hj⟩ (.field hf P), w, ?_, (Root.shift_holds _ _ _).2 hh⟩
  rw [SVal.find_atF] at hfind ⊢
  split at hfind
  · rename_i x hx
    rw [SVal.find_nil] at hfind
    cases hfind
    rw [SVal.find_field]; exact hw
  · simp at hfind

/-- Every root of `fixedStructFieldRoots` over members with distinct names carries the value
`SVal.find` reads in some member at some path (values only). -/
theorem fixedStructFieldRoots_read (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (st : SFields fs) → nodupKeysB fs = true →
    (∀ f T, lookupBy f fs = some T → FixedBounded T) →
    ∀ r ∈ fixedStructFieldRoots es st, ∃ (f : Name) (T : Ty) (hf : lookupBy f fs = some T),
      ReadIn (st.get hf) r
  | _, .nil, _, _, r, h => by simp [fixedStructFieldRoots] at h
  | _, @SFields.cons x T fs v rest, hnd, hF, r, h => by
    simp only [nodupKeysB, Bool.and_eq_true] at hnd
    have hx : lookupBy x ((x, T) :: fs) = some T := by simp [lookupBy]
    have tail : r ∈ fixedStructFieldRoots es rest →
        ∃ (f : Name) (U : Ty) (hf : lookupBy f ((x, T) :: fs) = some U),
          ReadIn ((SFields.cons v rest).get hf) r := fun h' => by
      have hF' : ∀ f U, lookupBy f fs = some U → FixedBounded U := fun f U hf => by
        have hne : ¬f = x := by rintro rfl; rw [hf] at hnd; simp at hnd
        exact hF f U (by simp only [lookupBy, if_neg hne]; exact hf)
      obtain ⟨y, U, hy, hr⟩ := fixedStructFieldRoots_read es rest hnd.2 hF' r h'
      have hne : ¬y = x := by rintro rfl; rw [hy] at hnd; simp at hnd
      exact ⟨y, U, by simp only [lookupBy, if_neg hne]; exact hy,
        by rw [SFields.get_cons, dif_neg hne]; exact hr⟩
    match T, v with
    | .ref (.fixed (.ref (.struct s)) n), .fixed xs =>
      simp only [fixedStructFieldRoots, List.mem_append] at h
      rcases h with h | h
      · split at h
        · refine ⟨x, _, hx, ?_⟩
          rw [SFields.get_cons, dif_pos rfl]
          exact structElemRoots_read _ _ _ xs (hF x _ hx) r h
        · simp at h
      · exact tail h
    | _, .prim _ | _, .struct _ | _, .array _ _ _ | _, @SVal.fixed (.prim _) _ _
    | _, @SVal.fixed (.ref (.array _)) _ _ | _, @SVal.fixed (.ref (.fixed _ _)) _ _
    | _, @SVal.fixed (.ref (.mapping _ _)) _ _ | _, .map _ _ =>
      exact tail (by simpa [fixedStructFieldRoots] using h)

/-- Every root of a contract's fixed arrays of structs carries the value `SVal.find` reads
in some root variable at some path (values only; `vars_nodup`). -/
theorem contractFixedStructRoots_read (C : Contract) (st : Storage C)
    (hF : ∀ f T, lookupBy f C.vars = some T → FixedBounded T) (r : Root)
    (h : r ∈ contractFixedStructRoots C st) :
    ∃ (f : Name) (T : Ty) (hf : lookupBy f C.vars = some T), ReadIn (SFields.get st hf) r := by
  unfold contractFixedStructRoots at h
  split at h
  · exact fixedStructFieldRoots_read _ st C.vars_nodup hF r h
  · simp at h

end Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
