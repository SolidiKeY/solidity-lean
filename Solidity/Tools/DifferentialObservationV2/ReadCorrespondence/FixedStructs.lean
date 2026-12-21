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

end Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
