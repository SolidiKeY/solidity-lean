import Solidity.Theory.Typed.Leaves
import Solidity.Semantics.IntrinsicStorage.Preimages.Ops

/-! Every storage word an operation changes has its hash inputs among the slots the observer
of that operation lists. Overview: `Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.IntrinsicStorage

/-- The word a value holds at its own location: a primitive, or the length of an array. -/
def word : {T : Ty} → SVal T → Option Int
  | _, .prim x => some (PrimTy.toWord x).1
  | _, @SVal.array _ n _ _ _ => some n
  | _, _ => none

variable {C : Contract}

/-- **Every word that differs between two storages has the hash inputs of its location in
`slots`.** It counts a word that appears or disappears; mapping entries included. -/
def Listed (s t : Storage C) (slots : List (List UInt8)) : Prop :=
  ∀ (T : Ty) (r : SRef C T), (t.find r).bind word ≠ (s.find r).bind word →
    ∀ p ∈ ancestry (reference r), encoded p ∈ slots

theorem Listed.refl (s : Storage C) (slots) : Listed s s slots := fun _ _ h => (h rfl).elim

theorem Listed.trans {s t u : Storage C} {slots} (a : Listed s t slots) (b : Listed t u slots) :
    Listed s u slots := fun _ r h => by
  by_cases eq : (t.find r).bind word = (s.find r).bind word
  · exact b _ r fun e => h (e.trans eq)
  · exact a _ r eq

theorem Listed.mono {s t : Storage C} {a b : List (List UInt8)} (h : Listed s t a)
    (sub : ∀ x ∈ a, x ∈ b) : Listed s t b := fun _ r ne p mem => sub _ (h _ r ne p mem)

/-! ## Where a save changes a word -/

/-- A path from the same value either parts from `p`, runs through it, or stops before it. -/
theorem split {T U : Ty} (p : Path T U) : ∀ {W : Ty} (q : Path T W), Path.Diverges p q ∨
    (∃ t, q = p.append t) ∨ ∀ (x x' : SVal T) (v : SVal U), x.saveM p v = some x' →
      (x'.findM q).bind word = (x.findM q).bind word := by
  induction p with
  | nil => exact fun q => .inr (.inl ⟨q, (Path.append_nil q).symm⟩)
  | @field s f T U h p ih =>
    intro W q
    cases q with
    | nil => exact .inr (.inr fun x x' v eq => by
        cases x; cases x'; simp only [SVal.findM_nil', Option.bind_some, word])
    | @field _ f' T' _ h' q =>
      by_cases e : f = f'
      · subst e
        cases h.symm.trans h'
        rcases ih q with d | ⟨t, rfl⟩ | keep
        · exact .inl (.fieldIn h d)
        · exact .inr (.inl ⟨t, (Path.append_field ..).symm⟩)
        · refine .inr (.inr fun x x' v eq => ?_)
          cases x with
          | struct fs =>
            simp only [SVal.saveM, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq] at eq
            obtain ⟨y, hy, rfl⟩ := eq
            simpa only [SVal.findM, SFields.get_set_same] using keep _ _ v hy
      · exact .inl (.field h h' p q e)
  | «at» i p ih =>
    intro W q
    cases q with
    | nil => exact .inr (.inr fun x x' v eq => by
        have := SVal.saveM_at_n eq
        cases x; cases x'
        simpa only [SVal.findM_nil', Option.bind_some, word, Option.some.injEq,
          Int.natCast_inj] using this)
    | «at» j q =>
      by_cases e : i = j
      · subst e
        rcases ih q with d | ⟨t, rfl⟩ | keep
        · exact .inl (.atIn i d)
        · exact .inr (.inl ⟨t, (Path.append_at ..).symm⟩)
        · refine .inr (.inr fun x x' v eq => ?_)
          cases x with
          | array e sh hn =>
            simp only [SVal.saveM] at eq
            split at eq
            · rename_i x0 hx
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at eq
              obtain ⟨y, hy, rfl⟩ := eq
              simpa only [SVal.findM, SVec.toList_ofList, SList.toList_ofList,
                List.take_append_drop, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1,
                hx] using keep _ _ v hy
            · cases eq
      · exact .inl (.at p q e)
  | atF i p ih =>
    intro W q
    cases q with
    | nil => exact .inr (.inr fun x x' v eq => by
        cases x; cases x'; simp only [SVal.findM_nil', Option.bind_some, word])
    | atF j q =>
      by_cases e : i = j
      · subst e
        rcases ih q with d | ⟨t, rfl⟩ | keep
        · exact .inl (.atFIn i d)
        · exact .inr (.inl ⟨t, (Path.append_atF ..).symm⟩)
        · refine .inr (.inr fun x x' v eq => ?_)
          cases x with
          | fixed e =>
            simp only [SVal.saveM] at eq
            split at eq
            · rename_i x0 hx
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at eq
              obtain ⟨y, hy, rfl⟩ := eq
              simpa only [SVal.findM, SVec.toList_set,
                List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1, hx] using keep _ _ v hy
            · cases eq
      · exact .inl (.atF p q e)
  | key k p ih =>
    intro W q
    cases q with
    | nil => exact .inr (.inr fun x x' v eq => by
        cases x; cases x'; simp only [SVal.findM_nil', Option.bind_some, word])
    | key k' q =>
      by_cases e : k = k'
      · subst e
        rcases ih q with d | ⟨t, rfl⟩ | keep
        · exact .inl (.keyIn k d)
        · exact .inr (.inl ⟨t, (Path.append_key ..).symm⟩)
        · refine .inr (.inr fun x x' v eq => ?_)
          cases x with
          | map m d =>
            simp only [SVal.saveM] at eq
            split at eq <;> rename_i hx <;>
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at eq
              obtain ⟨y, hy, rfl⟩ := eq
              simpa only [SVal.findM, SMap.toList_ofList, Semantics.lookupBy_setBy_self, hx]
                using keep _ _ v hy
      · exact .inl (.key p q e)

/-- **A save lists its changes** when the slots cover every place inside the old value, and
every place inside the new value that the old one lacks. -/
theorem listed_save {U : Ty} {st st' : Storage C} {r : SRef C U} {old new : SVal U} {slots}
    (found : st.find r = some old) (saved : st.save r new = some st')
    (inOld : ∀ {W : Ty} (t : Path U W), (old.findM t).isSome →
      ∀ p ∈ ancestry (locate t (reference r)), encoded p ∈ slots)
    (inNew : ∀ {W : Ty} (t : Path U W), (new.findM t).isSome → old.findM t = none →
      ∀ p ∈ ancestry (locate t (reference r)), encoded p ∈ slots) : Listed st st' slots := by
  obtain ⟨n, hn, path⟩ := r
  intro T ⟨m, hm, q⟩ ne
  simp only [Storage.save, SVal.save_eq_saveM, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at saved
  obtain ⟨y, hy, rfl⟩ := saved
  simp only [Storage.find, SVal.find_eq_findM] at ne found
  by_cases e : n = m
  · subst e
    cases hn.symm.trans hm
    rw [SFields.get_set_same] at ne
    rcases split path q with d | ⟨t, rfl⟩ | keep
    · exact (ne (congrArg (·.bind word) (SVal.findM_saveM_diverges d _ _ hy))).elim
    · rw [SVal.findM_append, SVal.findM_append, SVal.findM_saveM _ _ _ hy, found,
        Option.bind_some, Option.bind_some] at ne
      simp only [reference, locate_append]
      cases ho : old.findM t with
      | some _ => exact inOld t (by rw [ho]; rfl)
      | none =>
        cases hv : new.findM t with
        | some _ => exact inNew t (by rw [hv]; rfl) ho
        | none => exact (ne (by rw [ho, hv])).elim
    · exact (ne (keep _ _ _ hy)).elim
  · exact (ne (by rw [SFields.get_set_ne _ hn hm e])).elim

/-- The places inside a value are among its structural inputs. -/
theorem inside {U W : Ty} {v : SVal U} (t : Path U W) (l : Solidity.Storage.Loc)
    (hl : BoundedKeys l) (h : (v.findM t).isSome) :
    ∀ p ∈ ancestry (locate t l), encoded p ∈ valueInputs v l := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  exact fun p mem => valueInputs_covers v l hl
    ⟨W, w, _, below_find t v ((SVal.find_eq_findM v t).trans hw) l, .ancestor w _ mem⟩

/-! ## No operation invents a place -/

theorem map_find {E W : Ty} {l : List (SVal E)} {f : SVal E → SVal E} {j : Nat} {t : Path E W}
    (h : ((l.map f)[j]?.bind (·.findM t)).isSome)
    (go : ∀ v, ((f v).findM t).isSome → (v.findM t).isSome) : (l[j]?.bind (·.findM t)).isSome := by
  rw [List.getElem?_map] at h
  cases e : l[j]? <;> rw [e] at h
  · exact h
  · exact go _ h

theorem defaultOf_find : {T W : Ty} → (v : SVal T) → (t : Path T W) →
    (v.defaultOf.findM t).isSome → (v.findM t).isSome
  | _, _, v, .nil, _ => by rw [SVal.findM_nil']; rfl
  | _, _, .struct fs, .field h t, some' => by
    rw [SVal.defaultOf_struct, SVal.findM_field', SFields.get_defaultOf] at some'
    exact defaultOf_find _ t some'
  | _, _, .array e sh hn, .at i t, some' => by
    rw [SVal.defaultOf_array, SVal.findM_at', SVec.toList_nil, List.nil_append,
      SList.toList_ofList, SVec.toList_defaultOf] at some'
    rw [SVal.findM_at']
    by_cases hi : i.1.toNat < e.toList.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
        List.getElem?_eq_getElem hi] at some'
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      exact defaultOf_find _ t some'
    · rw [List.getElem?_append_right (by simpa using hi), List.length_map] at some'
      rwa [List.getElem?_append_right (by simpa using hi)]
  | _, _, .fixed e, .atF i t, some' => by
    rw [SVal.defaultOf_fixed, SVal.findM_atF', SVec.toList_defaultOf] at some'
    rw [SVal.findM_atF']; exact map_find some' fun v => defaultOf_find v t
  | _, _, .map m d, .key k t, some' => by rwa [SVal.defaultOf_map] at some'

theorem strip_find : {T W : Ty} → (v : SVal T) → (t : Path T W) →
    (v.strip.findM t).isSome → (v.findM t).isSome
  | _, _, v, .nil, _ => by rw [SVal.findM_nil']; rfl
  | _, _, .struct fs, .field h t, some' => by
    rw [SVal.strip_struct, SVal.findM_field', SFields.get_strip] at some'
    exact strip_find _ t some'
  | _, _, .array e sh hn, .at i t, some' => by
    rw [SVal.strip_array, SVal.findM_at', SVec.toList_strip, SList.toList_nil,
      List.append_nil, List.getElem?_map] at some'
    rw [SVal.findM_at']
    cases h : e.toList[i.1.toNat]? <;> rw [h] at some'
    · cases some'
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
      exact strip_find _ t some'
  | _, _, .fixed e, .atF i t, some' => by
    rw [SVal.strip_fixed, SVal.findM_atF', SVec.toList_strip] at some'
    rw [SVal.findM_atF']; exact map_find some' fun v => strip_find v t
  | _, _, .map m d, .key k t, some' => by rwa [SVal.strip_map] at some'

/-- A copy has only places of the old value and of the copied one. -/
theorem overlay_find : {T W : Ty} → (o v : SVal T) → (t : Path T W) →
    ((o.overlay v).findM t).isSome → (o.findM t).isSome ∨ (v.findM t).isSome
  | _, _, o, _, .nil, _ => by rw [SVal.findM_nil']; exact .inl rfl
  | _, _, .struct os, .struct vs, .field h t, some' => by
    rw [SVal.overlay_struct, SVal.findM_field', SFields.get_overlay] at some'
    exact overlay_find _ _ t some'
  | _, _, @SVal.array _ m oe os _, @SVal.array _ n ve vs _, .at i t, some' => by
    rw [SVal.overlay_array, SVal.findM_at', SList.toList_ofList] at some'
    rw [SVal.findM_at', SVal.findM_at']
    by_cases hi : i.1.toNat < n
    · rw [List.getElem?_append_left (by rwa [SVec.length_toList]), SVec.getElem?_overlayOn] at some'
      have hv : i.1.toNat < ve.toList.length := by rwa [SVec.length_toList]
      rw [List.getElem?_append_left (l₁ := ve.toList) hv, List.getElem?_eq_getElem hv]
      rw [List.getElem?_eq_getElem hv] at some'
      cases h : (oe.toList ++ os.toList)[i.1.toNat]? <;> rw [h] at some'
      · exact .inr (strip_find _ t some')
      · exact overlay_find _ _ t some'
    · refine .inl ?_
      rw [List.getElem?_append_right (by rw [SVec.length_toList]; omega),
        SVec.length_toList] at some'
      by_cases hm : i.1.toNat < m
      · have ho : i.1.toNat < oe.toList.length := by rwa [SVec.length_toList]
        rw [List.getElem?_append_left (by
            rw [List.length_map, List.length_drop, SVec.length_toList]; omega),
          List.getElem?_map, List.getElem?_drop, Nat.add_sub_cancel' (by omega),
          List.getElem?_eq_getElem ho] at some'
        rw [List.getElem?_append_left ho, List.getElem?_eq_getElem ho]
        exact defaultOf_find _ t some'
      · rw [List.getElem?_append_right (by
            rw [List.length_map, List.length_drop, SVec.length_toList]; omega),
          List.length_map, List.length_drop, SVec.length_toList, List.getElem?_drop] at some'
        rw [List.getElem?_append_right (by rw [SVec.length_toList]; omega), SVec.length_toList]
        rwa [show n - m + (i.1.toNat - n - (m - n)) = i.1.toNat - m by omega] at some'
  | _, _, .fixed oe, .fixed ve, .atF i t, some' => by
    rw [SVal.overlay_fixed, SVal.findM_atF', SVec.getElem?_overlayOn] at some'
    rw [SVal.findM_atF', SVal.findM_atF']
    cases h : oe.toList[i.1.toNat]? <;> cases h' : ve.toList[i.1.toNat]? <;>
      rw [h, h'] at some' <;> first
      | exact .inl some'
      | exact .inr (strip_find _ t some')
      | exact overlay_find _ _ t some'
      | cases some'
  | _, _, .map m d, .map _ _, .key k t, some' => by rw [SVal.overlay_map] at some'; exact .inl some'

/-! ## The operations -/

/-- The slots an observer of the reference `r` holding `v` lists cover the places inside. -/
theorem inside_ref {U W : Ty} {r : SRef C U} {v : SVal U} (t : Path U W)
    (h : (v.findM t).isSome) : ∀ p ∈ ancestry (locate t (reference r)),
      encoded p ∈ valueInputs v (reference r) := inside t _ (reference_bounded r) h

theorem listed_write {T : Ty} {st st' : Storage C} {r : SRef C T} {v : SVal T}
    (h : st.write r v = some st') : Listed st st' (Audit.write st r v).inputs.slots := by
  have cover {o : SVal T} (ho : st.find r = some o) {W : Ty} (t : Path T W)
      (has : (o.findM t).isSome ∨ (v.findM t).isSome) :
      ∀ p ∈ ancestry (locate t (reference r)), encoded p ∈ (Audit.write st r v).inputs.slots := by
    intro p mem
    simp only [Audit.write, ho, List.mem_append]
    rcases has with has | has
    · exact .inr (inside_ref t has p mem)
    · exact .inl (.inr (inside_ref t has p mem))
  unfold Storage.write at h
  split at h
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (Storage.find_of_save h)
    exact listed_save ho h (fun t has => cover ho t (.inl has)) fun t has _ => cover ho t (.inr has)
  · obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
    exact listed_save ho h (fun t has => cover ho t (.inl has))
      fun t has _ => cover ho t (overlay_find _ _ t has)

theorem listed_delete {T : Ty} {st st' : Storage C} {r : SRef C T}
    (h : st.delete r = some st') : Listed st st' (Audit.read st r).inputs.slots := by
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
  refine listed_save ho h (fun t has p mem => ?_) fun t has no => ?_
  · simp only [Audit.read, ho]
    exact List.mem_append_right _ (inside_ref t has p mem)
  · rw [Option.isSome_iff_ne_none] at has
    exact absurd no (Option.isSome_iff_ne_none.1
      (defaultOf_find _ t (Option.isSome_iff_ne_none.2 has)))

/-- Saving a word changes that word alone. -/
theorem listed_word {P : PrimTy} {st st' : Storage C} {r : SRef C (.prim P)} {v : SVal (.prim P)}
    {slots} (h : st.save r v = some st') (own : ∀ p ∈ ancestry (reference r), encoded p ∈ slots) :
    Listed st st' slots := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (Storage.find_of_save h)
  exact listed_save ho h (fun t _ => by cases t; exact own) fun t _ _ => by cases t; exact own

theorem listed_pop {E : Ty} {st st' : Storage C} {keep : Bool} {r : SRef C (.ref (.array E))}
    (h : st.pop keep r = some st') {α : Type} (a : TRes α) :
    Listed st st' (Audit.arrayOp st r true a).inputs.slots := by
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
  cases o with
  | @array _ n e sh hn =>
    simp only [SVal.view_array] at h
    split at h
    · cases h
    rename_i last front rev
    have shape : e.toList = front.reverse ++ [last] := by
      rw [← List.reverse_reverse e.toList, rev, List.reverse_cons]
    have pos : n ≠ 0 := by
      intro z; have := congrArg List.length shape
      rw [SVec.length_toList] at this; simp at this; omega
    refine listed_save ho h (fun t has p mem => ?_) fun t has no => ?_
    · simp only [Audit.arrayOp, ho, SVal.view_array, pos, decide_false, Bool.and_false]
      exact List.mem_append_right _ (List.mem_append_left _ (inside_ref t has p mem))
    · exfalso
      cases t with
      | nil => rw [SVal.findM_nil'] at no; cases no
      | «at» i t =>
        rw [SVal.findM_at', SVec.toList_ofList, SList.toList_ofList, shape,
          List.dropLast_concat] at has
        rw [SVal.findM_at', shape, List.append_assoc] at no
        by_cases hi : i.1.toNat < front.reverse.length
        · rw [List.getElem?_append_left hi] at has no; rw [no] at has; cases has
        · rw [List.getElem?_append_right (by omega)] at has no
          cases hk : i.1.toNat - front.reverse.length with
          | succ k =>
            simp only [hk, List.getElem?_cons_succ, List.singleton_append] at has no
            rw [no] at has; cases has
          | zero =>
            simp only [hk, List.getElem?_cons_zero, List.singleton_append,
              Option.bind_some] at has no
            cases keep
            · have := defaultOf_find _ t has
              rw [no] at this; cases this
            · simp only [if_true] at has; rw [no] at has; cases has

theorem listed_push {E : Ty} {st st' : Storage C} {r : SRef C (.ref (.array E))}
    {val : SVal E → Option (SVal E)} (h : st.push r val = some st') :
    Listed st st' (Audit.push st r val).inputs.slots := by
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
  cases o with
  | @array _ n e sh hn =>
    simp only [SVal.view_array, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · refine listed_save ho h (fun t has p mem => ?_) fun t has no p mem => ?_
      · simp only [Audit.push, Audit.arrayOp, ho, Bool.false_and]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
          (inside_ref t has p mem)))
      · cases t with
        | nil => rw [SVal.findM_nil'] at no; cases no
        | «at» i t =>
          rw [SVal.findM_at', SVec.toList_ofList, SList.toList_ofList, List.append_assoc] at has
          rw [SVal.findM_at'] at no
          by_cases hi : i.1.toNat < e.toList.length
          · rw [List.getElem?_append_left hi] at has no; rw [no] at has; cases has
          · rw [List.getElem?_append_right (by omega)] at has no
            cases hk : i.1.toNat - e.toList.length with
            | succ k =>
              rw [hk] at has no
              cases hs : sh.toList <;> rw [hs] at has no <;>
                simp only [pushSlot, List.singleton_append, List.getElem?_cons_succ] at has no
              · cases has
              · rw [no] at has; cases has
            | zero =>
              rw [hk] at has
              rw [SVec.length_toList] at hk hi
              have here : i.1.toNat = n := by omega
              simp only [Audit.push, ho, SVal.view_array, hx]
              have there : p ∈ ancestry (locate t (.data (reference r) (i.1.toNat * size E))) := mem
              rw [here] at there
              simp only [List.getElem?_cons_zero, List.singleton_append, Option.bind_some] at has
              exact List.mem_append_right _ (inside t (.data (reference r) (n * size E))
                (reference_bounded r) has p there)
    · cases h

end Solidity.Correctness.Panic.Preimages
