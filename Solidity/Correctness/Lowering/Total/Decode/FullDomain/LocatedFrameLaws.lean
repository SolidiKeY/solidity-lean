import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete

namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocatedFrames
open FunctionTypeDecode

-- Refer to the unchanged private implementation without copying the reader.
local macro "frameWalk" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete
  `Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocatedFrames.walk)
local macro "exceptSome" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete
  `Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.StorageReading.except_some)

private theorem walk_nil (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (start : Nat) :
    frameWalk refs E scope i owner start [] = some [] := rfl

private theorem walk_cons (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (start : Nat) (name : String)
    (original : LocalTy) (rest : ECtx) :
    frameWalk refs E scope i owner start ((name, original) :: rest) =
      (slot refs E scope i owner start).bind (fun ty =>
        (frameWalk refs E scope i owner (start + 1) rest).bind (fun tail =>
          some ((name, ty) :: tail))) := rfl

/-- The unchanged walk reads each position, including repeated names. -/
private theorem walk_iff (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (L : ECtx) :
    ∀ start out, frameWalk refs E scope i owner start L = some out ↔
      out.map Prod.fst = L.map Prod.fst ∧
      ∀ j name ty, out[j]? = some (name, ty) →
        slot refs E scope i owner (start + j) = some ty := by
  induction L with
  | nil =>
    intro start out
    cases out <;> simp [walk_nil]
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro start out
    cases out with
    | nil => simp [walk_cons, Option.bind_eq_some_iff]
    | cons head tail =>
      rcases head with ⟨n, t⟩
      constructor
      · intro h
        simp only [walk_cons, Option.bind_eq_some_iff] at h
        obtain ⟨ty, ht, xs, hx, he⟩ := h
        cases he
        obtain ⟨hn, hs⟩ := (ih (start + 1) tail).mp hx
        refine ⟨by simp only [List.map_cons, hn], ?_⟩
        intro j n t hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
          rcases hj with ⟨rfl, rfl⟩
          simpa only [Nat.add_zero] using ht
        | succ j =>
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hs j n t hj
      · rintro ⟨hn, hs⟩
        simp only [List.map_cons, List.cons.injEq] at hn
        rcases hn with ⟨rfl, hn⟩
        have ht : slot refs E scope i owner start = some t := by
          simpa only [Nat.add_zero] using hs 0 n t rfl
        have hx : frameWalk refs E scope i owner (start + 1) rest = some tail :=
          (ih (start + 1) tail).mpr ⟨hn, by
            intro j n ty hj
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hs (j + 1) n ty hj⟩
        simp only [walk_cons, ht, hx, Option.bind_some]

/-- Exact characterization over the selected original table, with a slot read
at the same owner and index for every output binding. -/
theorem locals_iff (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy)) :
    locals refs E scope i owner = some out ↔ ∃ L,
      localTable i.base.request owner = some L ∧
      out.map Prod.fst = L.map Prod.fst ∧
      ∀ j name ty, out[j]? = some (name, ty) → slot refs E scope i owner j = some ty := by
  simp only [locals, Option.bind_eq_bind, Option.bind_eq_some_iff, walk_iff, Nat.zero_add]

/-- Every successful output slot retains its original name and position. -/
theorem locals_index (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : locals refs E scope i owner = some out) :
    ∃ L, localTable i.base.request owner = some L ∧ out.length = L.length ∧
      ∀ j name ty, out[j]? = some (name, ty) →
        (L[j]?).map Prod.fst = some name ∧ slot refs E scope i owner j = some ty := by
  obtain ⟨L, hl, hn, hs⟩ := (locals_iff refs E scope i owner out).mp h
  refine ⟨L, hl, ?_, ?_⟩
  · simpa only [List.length_map] using congrArg List.length hn
  · intro j name ty hj
    refine ⟨?_, hs j name ty hj⟩
    have he := congrArg (fun xs : List String => xs[j]?) hn
    simpa only [List.getElem?_map, hj, Option.map_some] using he.symm

/-- Reading an original position yields the same named output at that position. -/
theorem locals_original_index (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : locals refs E scope i owner = some out) (L : ECtx)
    (hl : localTable i.base.request owner = some L) (j : Nat) (name : String)
    (original : LocalTy) (hj : L[j]? = some (name, original)) :
    ∃ ty, out[j]? = some (name, ty) ∧ slot refs E scope i owner j = some ty := by
  obtain ⟨L', hl', hn, hs⟩ := (locals_iff refs E scope i owner out).mp h
  have he : L' = L := Option.some.inj (hl'.symm.trans hl)
  subst L'
  have hn := congrArg (fun xs : List String => xs[j]?) hn
  simp only [List.getElem?_map, hj, Option.map_some] at hn
  cases ho : out[j]? with
  | none => simp only [ho, Option.map_none] at hn; cases hn
  | some p =>
    rcases p with ⟨n, ty⟩
    simp only [ho, Option.map_some, Option.some.injEq] at hn
    subst n
    exact ⟨ty, rfl, hs j name ty ho⟩

/-- The frozen complete-frame bridge preserves positional observations too. -/
theorem frozen_original_index (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : MarkedFrames.locals refs E scope i.base owner = some out) (L : ECtx)
    (hl : localTable i.base.request owner = some L) (j : Nat) (name : String)
    (original : LocalTy) (hj : L[j]? = some (name, original)) :
    ∃ ty, out[j]? = some (name, ty) ∧ slot refs E scope i owner j = some ty :=
  locals_original_index refs E scope i owner out
    (locals_frozen refs E scope i owner out h) L hl j name original hj

/-- Complete indexed conditions are also sufficient, without lookup by name. -/
theorem locals_iff_indexed (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy)) :
    locals refs E scope i owner = some out ↔ ∃ L,
      localTable i.base.request owner = some L ∧ out.length = L.length ∧
      (∀ (j : Nat), (out[j]?).map Prod.fst = (L[j]?).map Prod.fst) ∧
      (∀ j name ty, out[j]? = some (name, ty) → slot refs E scope i owner j = some ty) := by
  rw [locals_iff]
  constructor
  · rintro ⟨L, hl, hn, hs⟩
    refine ⟨L, hl, ?_, ?_, hs⟩
    · simpa only [List.length_map] using congrArg List.length hn
    · intro j
      simpa only [List.getElem?_map] using congrArg (fun xs : List String => xs[j]?) hn
  · rintro ⟨L, hl, _, hn, hs⟩
    refine ⟨L, hl, List.ext_getElem? (fun j => ?_), hs⟩
    simpa only [List.getElem?_map] using hn j

/-- The selected metadata, complete located frame and return-slot reading are
exposed together with the exact body context; context locals remain empty. -/
theorem entry_iff (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (e : Recursive.Contextual.Entry) :
    entry T R refs i = some e ↔ ∃ u L s,
      Decode.Metadata.unit T R i.base.request.contract = .ok u ∧
      locals refs u.env (some contractName) i (FrameReading.owner i.base.request) = some L ∧
      Decode.Metadata.Slots.read T R i.base.request u.env L = some s ∧
      e = ({ env := u.env, scope := some contractName, locals := [], rets := s.rets, msgValue := s.msgValue }, .body, L) := by
  simp only [entry, Option.bind_eq_bind, Option.bind_eq_some_iff,
    exceptSome, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨u, hu, L, hl, s, hs, he⟩
    exact ⟨u, L, s, hu, hl, hs, he.symm⟩
  · rintro ⟨u, L, s, hu, hl, hs, he⟩
    exact ⟨u, hu, L, hl, s, hs, he.symm⟩

/-- Entry success has the same complete positional characterization. -/
theorem entry_iff_indexed (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (e : Recursive.Contextual.Entry) :
    entry T R refs i = some e ↔ ∃ u L s original,
      Decode.Metadata.unit T R i.base.request.contract = .ok u ∧
      localTable i.base.request (FrameReading.owner i.base.request) = some original ∧
      L.length = original.length ∧
      (∀ (j : Nat), (L[j]?).map Prod.fst = (original[j]?).map Prod.fst) ∧
      (∀ j name ty, L[j]? = some (name, ty) →
        slot refs u.env (some contractName) i (FrameReading.owner i.base.request) j = some ty) ∧
      Decode.Metadata.Slots.read T R i.base.request u.env L = some s ∧
      e = ({ env := u.env, scope := some contractName, locals := [], rets := s.rets, msgValue := s.msgValue }, .body, L) := by
  rw [entry_iff]
  constructor
  · rintro ⟨u, L, s, hu, hl, hs, he⟩
    obtain ⟨original, ho, hn, hi, ht⟩ := (locals_iff_indexed ..).mp hl
    exact ⟨u, L, s, original, hu, ho, hn, hi, ht, hs, he⟩
  · rintro ⟨u, L, s, original, hu, ho, hn, hi, ht, hs, he⟩
    exact ⟨u, L, s, hu, (locals_iff_indexed ..).mpr ⟨original, ho, hn, hi, ht⟩, hs, he⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocatedFrames
