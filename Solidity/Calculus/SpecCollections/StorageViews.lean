import Solidity.Calculus.SpecCollections.Definedness
import Solidity.Calculus.TermLaws.Storage
import Solidity.Theory.Typed.Leaves

/-!
# Storage arrays as sequences

KeY's `array2seq` with its rules `lenOfArray2seq` and `getOfArray2seq`, for a
storage array of primitive elements at a path (the length
of a dynamic one), and what the writes of the program logic do to the view:
an element written is `s[i := v]`, a push is `s ++ [v]`, a pop is the prefix
without the last element, and a save or a push under another state variable leaves it.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {R : RefTy} {p : PrimTy}

/-! ## The scalar terms of the views -/

/-- `find(st, r[i])`, the index checked. -/
abbrev storGet (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) : Tm C Γ (.val p) := .app2 .find st (.app3 (.atIn (.arr a)) st r i)
/-- `save(st, r[i], v)`, the index checked. -/
abbrev storPut (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) (v : Tm C Γ (.val p)) : Tm C Γ .st :=
  .app3 .save st (.app3 (.atIn (.arr a)) st r i) (.app1 .sval v)
/-! ## Values -/

/-- An array value's live words. -/
def words (a : ArrTy R (.prim p)) (v : SVal (.ref R)) : List p.Denote :=
  (arrElems a v).map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote)

theorem storSeqV_eq {a : ArrTy R (.prim p)} {st : Storage C} {r : SRef C (.ref R)}
    {l : List p.Denote} :
    storSeqV a st r = some l ↔ ∃ v, st.find r = some v ∧ words a v = l :=
  Option.map_eq_some_iff

theorem prim_view (x : SVal (.prim p)) : x = .prim (SVal.view x : p.Denote) := by
  cases x; rfl

/-- An index is checked against the length of the view. -/
theorem atT_arr {a : ArrTy R (.prim p)} {st : Storage C} {r : SRef C (.ref R)}
    {v : SVal (.ref R)} (hv : st.find r = some v) (i : PrimTy.uint.Denote) :
    st.atT (.arr a) r i =
      if i.1.toNat < (words a v).length then some (r.index (.arr a) i) else none := by
  have hc : st.atT (.arr a) r i =
      (Storage.inBounds (.arr a) i v).bind fun _ => some (r.index (.arr a) i) := by
    simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
  have hb : Storage.inBounds (.arr a) i v =
      if i.1.toNat < (words a v).length then some () else none := by
    unfold words
    rw [List.length_map]
    cases a with
    | dyn => cases v with
      | array e sh hn =>
        show (if _ then _ else _) = if _ < e.toList.length then _ else _
        rw [SVec.length_toList]; rfl
    | fixed => cases v with
      | fixed e =>
        show (if _ then _ else _) = if _ < e.toList.length then _ else _
        rw [SVec.length_toList]
  rw [hc, hb]
  split <;> rfl

/-- An element in range, read. -/
theorem find_elem (a : ArrTy R (.prim p)) (st : Storage C) (r : SRef C (.ref R))
    (i : PrimTy.uint.Denote) (v : SVal (.ref R)) (hv : st.find r = some v) (x : p.Denote) :
    (∃ q, st.atT (.arr a) r i = some q ∧ st.find q = some (.prim x)) ↔
      (words a v)[i.1.toNat]? = some x := by
  rw [atT_arr hv]
  by_cases hi : i.1.toNat < (words a v).length
  · have hf : (st.find (r.index (.arr a) i)).map (fun (y : SVal (.prim p)) => (SVal.view y : p.Denote)) =
        (words a v)[i.1.toNat]? := by
      unfold words at hi ⊢
      rw [List.length_map] at hi
      rw [List.getElem?_map]
      refine congrArg _ ?_
      cases a with
      | dyn => cases v with
        | array e sh hn =>
          change _ < e.toList.length at hi
          rw [SRef.index, Path.index_dyn, Storage.find_appendM, hv, Option.bind_some,
            SVal.findM_at_nil, List.getElem?_append_left hi]
          rfl
      | fixed => cases v with
        | fixed e =>
          rw [SRef.index, Path.index_fixed, Storage.find_appendM, hv, Option.bind_some,
            SVal.findM_atF']
          show _ = e.toList[i.1.toNat]?
          cases e.toList[i.1.toNat]? with
          | none => rfl
          | some y => exact SVal.findM_nil' y
    rw [if_pos hi, ← hf]
    constructor
    · rintro ⟨q, hq, h⟩
      cases hq
      rw [h]; rfl
    · intro h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, rfl, hy.trans (congrArg some (prim_view y))⟩
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]
    exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩

/-- An element written: the view with it replaced. -/
theorem words_save {a : ArrTy R (.prim p)} {st st' : Storage C} {r : SRef C (.ref R)}
    {i : PrimTy.uint.Denote} {q : SRef C (.prim p)} (hq : st.atT (.arr a) r i = some q)
    {x : p.Denote} (h : st.write q (.prim x) = some st') :
    ∃ v v', st.find r = some v ∧ st'.find r = some v' ∧ i.1.toNat < (words a v).length ∧
      words a v' = (words a v).set i.1.toNat x := by
  rw [Storage.write_word] at h
  cases hv : st.find r with
  | none =>
    simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_none,
      reduceCtorEq] at hq
  | some v =>
    rw [atT_arr hv] at hq
    obtain ⟨hi, hq⟩ := ite_some hq
    cases hq
    have hi' := hi
    unfold words at hi'
    rw [List.length_map] at hi'
    cases a with
    | dyn => cases v with
      | array e sh hn =>
        change _ < e.toList.length at hi'
        rw [SRef.index, Path.index_dyn, Storage.save_append, hv, Option.bind_some,
          Option.bind_eq_some_iff] at h
        obtain ⟨v', hs, h⟩ := h
        refine ⟨_, v', rfl, Storage.find_save_same h, hi, ?_⟩
        have hl := SVec.length_toList e
        have hg : (e.toList ++ sh.toList)[i.1.toNat]? = some e.toList[i.1.toNat] := by
          rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
        simp only [SVal.saveM, hg, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hs
        subst hs
        show (SVec.toList (SVec.ofList _)).map _ = (e.toList.map _).set _ _
        rw [SVec.toList_ofList, List.set_append_left _ _ hi',
          List.take_append_of_le_length (by rw [List.length_set]; omega),
          List.take_of_length_le (by rw [List.length_set]; omega), List.map_set]
        rfl
    | fixed => cases v with
      | fixed e =>
        change _ < e.toList.length at hi'
        rw [SRef.index, Path.index_fixed, Storage.save_append, hv, Option.bind_some,
          Option.bind_eq_some_iff] at h
        obtain ⟨v', hs, h⟩ := h
        refine ⟨_, v', rfl, Storage.find_save_same h, hi, ?_⟩
        simp only [SVal.saveM, List.getElem?_eq_getElem hi',
          Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hs
        subst hs
        show (SVec.toList (SVec.set e _ _)).map _ = (e.toList.map _).set _ _
        rw [SVec.toList_set, List.map_set]
        rfl

/-- A push: the view with the word after it. -/
theorem words_push {st st' : Storage C} {r : SRef C (.ref (.array (.prim p)))} {x : p.Denote}
    (h : st.push r (fun _ => some (.prim x)) = some st') :
    ∃ v v', st.find r = some v ∧ st'.find r = some v' ∧ words .dyn v' = words .dyn v ++ [x] := by
  obtain ⟨n, e, sh, hn, y, h', hf, hy, hs⟩ := Storage.push_some h
  cases hy
  refine ⟨_, _, hf, Storage.find_save_same hs, ?_⟩
  show (SVec.toList (SVec.ofList _)).map _ = e.toList.map _ ++ [x]
  rw [SVec.toList_ofList, List.map_append]; rfl

/-- A pop: the view without its last word. -/
theorem words_pop {st st' : Storage C} {keep : Bool} {r : SRef C (.ref (.array (.prim p)))}
    (h : st.pop keep r = some st') :
    ∃ v v', st.find r = some v ∧ st'.find r = some v' ∧ words .dyn v ≠ [] ∧
      words .dyn v' = (words .dyn v).dropLast := by
  unfold Storage.pop at h
  cases hf : st.find r with
  | none => simp only [hf, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some a =>
    cases a with
    | array e sh hn =>
      simp only [hf, Option.bind_eq_bind, Option.bind_some, SVal.view_array] at h
      split at h
      · cases h
      · rename_i hr
        refine ⟨_, _, rfl, Storage.find_save_same h, ?_, ?_⟩
        · show e.toList.map _ ≠ []
          intro h0
          rw [List.map_eq_nil_iff] at h0
          rw [h0] at hr; cases hr
        · show (SVec.toList (SVec.ofList _)).map _ = (e.toList.map _).dropLast
          rw [SVec.toList_ofList, List.map_dropLast]

/-- A save under one state variable leaves the others: `Storage.find_save_frame` at
two roots (also `find_save_other` of `Optimizer/Loads.lean`,
which this module does not import). -/
theorem find_save_root {T U : Ty} {st st' : Storage C} {q : SRef C T} {r : SRef C U} {x : SVal T}
    (hne : q.root ≠ r.root) (h : st.save q x = some st') : st'.find r = st.find r := by
  refine Storage.find_save_frame ?_ h
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg (mt Semantics.Selector.root.inj hne)]

/-! ## Rules -/

variable {σ : State C Γ} {ρ : CEnv Δ}

theorem eval_storSeq {a : ArrTy R (.prim p)} {st : Tm C Γ .st} {r : Tm C Γ (.path (.ref R))}
    {l : List p.Denote} : (CTm.storSeq a st r : CTm C Γ Δ _).eval ρ σ = some l ↔
      ∃ s, st.eval σ = some s ∧ ∃ q, r.eval σ = some q ∧ ∃ v, s.find q = some v ∧ words a v = l := by
  simp only [CTm.eval, Option.bind_eq_some_iff, storSeqV_eq]

theorem eval_index {i : Tm C Γ (.val .uint)} {n : Int} :
    (dl{cterm toInt(tm(i))} : CTm C Γ Δ .int).eval ρ σ = some n ↔
      ∃ x : PrimTy.uint.Denote, i.eval σ = some x ∧ x.1 = n := eval_app1

/-- The lookup and the index of a scalar storage read. -/
theorem eval_storGet {a : ArrTy R (.prim p)} {st : Tm C Γ .st} {r : Tm C Γ (.path (.ref R))}
    {i : Tm C Γ (.val .uint)} {x : p.Denote} : (storGet a st r i).eval σ = some x ↔
      ∃ s, st.eval σ = some s ∧ ∃ q, r.eval σ = some q ∧ ∃ n, i.eval σ = some n ∧
        ∃ t, s.atT (.arr a) q n = some t ∧ s.find t = some (.prim x) := by
  show (st.eval σ).bind (fun s => ((st.eval σ).bind fun s => (r.eval σ).bind fun q =>
    (i.eval σ).bind fun n => s.atT (.arr a) q n).bind fun t => (s.find t).bind
      fun v => some (SVal.view v)) = some x ↔ _
  cases st.eval σ with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some s =>
    simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨t, ⟨q, hq, n, hn, ht⟩, v, hv, e⟩
      exact ⟨q, hq, n, hn, t, ht, hv.trans (congrArg some ((prim_view v).trans (congrArg _ e)))⟩
    · rintro ⟨q, hq, n, hn, t, ht, hv⟩
      exact ⟨t, ⟨q, hq, n, hn, ht⟩, _, hv, rfl⟩

/-- Where the view is defined: the storage has a value at the path. -/
theorem wdArray2seq {R : RefTy} (a : ArrTy R (.prim p)) (st : Tm C Γ .st)
    (r : Tm C Γ (.path (.ref R))) (σ : State C Γ) (ρ : CEnv Δ) :
    (dl{cfml wd(array2seq[a](st, r))} : CFml C Γ Δ).sat σ ρ ↔
      ∃ s q v, st.eval σ = some s ∧ r.eval σ = some q ∧ s.find q = some v := by
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨_, h⟩
    obtain ⟨s, hs, q, hq, v, hv, _⟩ := eval_storSeq.1 h
    exact ⟨s, q, v, hs, hq, hv⟩
  · rintro ⟨s, q, v, hs, hq, hv⟩
    exact ⟨_, eval_storSeq.2 ⟨s, hs, q, hq, v, hv, rfl⟩⟩

/-- `lenOfArray2seq`, for a dynamic array. -/
theorem lenOfArray2seq (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref (.array (.prim p))))) :
    TRule (Δ := Δ) dl{cterm |array2seq[.dyn](st, r)|}
      dl{cterm toInt(tm(.app2 .len st r))} := by
  intro σ ρ v h
  obtain ⟨l, hl, rfl⟩ := eval_len.1 h
  obtain ⟨s, hs, q, hq, w, hw, rfl⟩ := eval_storSeq.1 hl
  cases w with
  | array e sh hn =>
    refine eval_index.2 ⟨lenU _ hn, ?_, ?_⟩
    · show (st.eval σ).bind (fun s => (r.eval σ).bind fun q => s.len q) = _
      rw [hs, hq, Option.bind_some, Option.bind_some, Storage.len, hw]; rfl
    · show ((_ : Nat) : Int) = ((e.toList.map _).length : Int)
      rw [List.length_map, SVec.length_toList]

/-- `getOfArray2seq`: the view at an index is the element there, … -/
theorem getOfArray2seq (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) :
    TRule (Δ := Δ) dl{cterm array2seq[a](st, r)[toInt(tm(i))]}
      dl{cterm tm(storGet a st r i)} := by
  intro σ ρ v h
  obtain ⟨l, h, n, hn, _, hg⟩ := eval_get.1 h
  obtain ⟨s, hs, q, hq, w, hw, rfl⟩ := eval_storSeq.1 h
  obtain ⟨n, hi, rfl⟩ := eval_index.1 hn
  exact eval_storGet.2 ⟨s, hs, q, hq, n, hi, (find_elem a s q n w hw v).2 hg⟩

/-- … and an element read is the view's. -/
theorem array2seqOfGet (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) :
    TRule (Δ := Δ) dl{cterm tm(storGet a st r i)}
      dl{cterm array2seq[a](st, r)[toInt(tm(i))]} := by
  intro σ ρ v h
  obtain ⟨s, hs, q, hq, n, hn, t, ht, hv⟩ := eval_storGet.1 h
  cases hw : s.find q with
  | none =>
    simp only [Storage.atT, Storage.checkIndex, hw, Option.bind_eq_bind, Option.bind_none,
      reduceCtorEq] at ht
  | some w =>
    exact eval_get.2 ⟨_, eval_storSeq.2 ⟨s, hs, q, hq, w, hw, rfl⟩, n.1, eval_index.2 ⟨n, hn, rfl⟩,
      PrimTy.uint_nonneg n, (find_elem a s q n w hw v).1 ⟨t, ht, hv⟩⟩

/-- An element written. -/
theorem array2seqOfSave (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) (x : Tm C Γ (.val p)) :
    TRule (Δ := Δ) dl{cterm array2seq[a](storPut a st r i x, r)}
      dl{cterm array2seq[a](st, r)[toInt(tm(i)) := tm(x)]} := by
  intro σ ρ l h
  obtain ⟨s', hs', q, hq, w', hw', rfl⟩ := eval_storSeq.1 h
  change (st.eval σ).bind (fun s => ((st.eval σ).bind fun s => (r.eval σ).bind fun q =>
    (i.eval σ).bind fun n => s.atT (.arr a) q n).bind fun t =>
      ((x.eval σ).map SVal.prim).bind fun y => s.write t y) = some s' at hs'
  cases hs : st.eval σ with
  | none => rw [hs] at hs'; cases hs'
  | some s =>
    simp only [hs, hq, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
    obtain ⟨t, ⟨n, hn, ht⟩, _, ⟨y, hy, rfl⟩, hs'⟩ := hs'
    obtain ⟨v, v', hv, hv', hi, e⟩ := words_save ht hs'
    cases hw'.symm.trans hv'
    have := PrimTy.uint_nonneg n
    exact eval_upd.2 ⟨_, eval_storSeq.2 ⟨s, hs, q, hq, v, hv, rfl⟩, n.1, eval_index.2 ⟨n, hn, rfl⟩,
      y, hy, ⟨this, by omega⟩, e⟩

/-- A push appends. -/
theorem array2seqOfPush (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref (.array (.prim p)))))
    (x : Tm C Γ (.val p)) :
    TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app3 .push st r (.app1 .sval x), r)}
      dl{cterm array2seq[.dyn](st, r) ++ [tm(x)]} := by
  intro σ ρ l h
  obtain ⟨s', hs', q, hq, w', hw', rfl⟩ := eval_storSeq.1 h
  change (st.eval σ).bind (fun s => (r.eval σ).bind fun q =>
    s.push q fun _ => ((x.eval σ).map SVal.prim).map SVal.strip) = some s' at hs'
  cases hs : st.eval σ with
  | none => rw [hs] at hs'; cases hs'
  | some s =>
    rw [hs, hq, Option.bind_some, Option.bind_some] at hs'
    cases hx : x.eval σ with
    | none =>
      rw [hx] at hs'
      obtain ⟨_, _, _, _, _, _, _, hy, _⟩ := Storage.push_some hs'
      cases hy
    | some y =>
      have e : ((some y).map SVal.prim).map SVal.strip = some (.prim y) :=
        congrArg some (SVal.strip_prim y)
      rw [hx, e] at hs'
      obtain ⟨v, v', hv, hv', e⟩ := words_push hs'
      cases hw'.symm.trans hv'
      exact eval_concat.2 ⟨_, eval_storSeq.2 ⟨s, hs, q, hq, v, hv, rfl⟩, _,
        eval_singleton.2 ⟨y, hx, rfl⟩, e⟩

/-- A pop drops the last element. -/
theorem array2seqOfPop (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref (.array (.prim p))))) :
    TRule (Δ := Δ) dl{cterm array2seq[.dyn](.app2 .pop st r, r)}
      dl{cterm array2seq[.dyn](st, r)[0 .. |array2seq[.dyn](st, r)| - 1]} := by
  intro σ ρ l h
  obtain ⟨s', hs', q, hq, w', hw', rfl⟩ := eval_storSeq.1 h
  change (st.eval σ).bind (fun s => (r.eval σ).bind fun q => s.pop false q) = some s' at hs'
  cases hs : st.eval σ with
  | none => rw [hs] at hs'; cases hs'
  | some s =>
    rw [hs, hq, Option.bind_some, Option.bind_some] at hs'
    obtain ⟨v, v', hv, hv', hne, e⟩ := words_pop hs'
    cases hw'.symm.trans hv'
    have hv := eval_storSeq (a := .dyn) (ρ := ρ).2 ⟨s, hs, q, hq, v, hv, rfl⟩
    have := List.length_pos_iff.2 hne
    refine eval_slice.2 ⟨_, hv, 0, rfl, _, (eval_arith (eval_len.2 ⟨_, hv, rfl⟩) (m := 1) rfl).2 rfl,
      by omega, ?_⟩
    rw [e, List.dropLast_eq_take]
    show _ = List.take _ _
    congr 1; omega

/-- A save under another state variable leaves the view, … -/
theorem array2seqOfSaveFrame {T : Ty} (a : ArrTy R (.prim p)) (st : Tm C Γ .st)
    (q : Tm C Γ (.path T)) (x : Tm C Γ (.sv T)) (r : Tm C Γ (.path (.ref R)))
    (hne : ∀ (σ : State C Γ) (s : SRef C T) (t : SRef C (.ref R)),
      q.eval σ = some s → r.eval σ = some t → s.root ≠ t.root) :
    TRule (Δ := Δ) dl{cterm array2seq[a](.app3 .save st q x, r)} dl{cterm array2seq[a](st, r)} := by
  intro σ ρ l h
  obtain ⟨s', hs', t, ht, w, hw, rfl⟩ := eval_storSeq.1 h
  change (st.eval σ).bind (fun s => (q.eval σ).bind fun t => (x.eval σ).bind fun y =>
    s.write t y) = some s' at hs'
  obtain ⟨s, hs, hs'⟩ := Option.bind_eq_some_iff.1 hs'
  obtain ⟨u, hu, hs'⟩ := Option.bind_eq_some_iff.1 hs'
  obtain ⟨y, _, hs'⟩ := Option.bind_eq_some_iff.1 hs'
  refine eval_storSeq.2 ⟨s, hs, t, ht, w, Eq.trans (Eq.symm ?_) hw, rfl⟩
  unfold Storage.write at hs'
  split at hs'
  · exact find_save_root (hne σ u t hu ht) hs'
  · obtain ⟨_, _, hs'⟩ := Option.bind_eq_some_iff.1 hs'
    exact find_save_root (hne σ u t hu ht) hs'

/-- … and so does a push on another state variable. -/
theorem array2seqOfPushFrame {E : Ty} (a : ArrTy R (.prim p)) (st : Tm C Γ .st)
    (q : Tm C Γ (.path (.ref (.array E)))) (x : Tm C Γ (.sv E)) (r : Tm C Γ (.path (.ref R)))
    (hne : ∀ (σ : State C Γ) (s : SRef C (.ref (.array E))) (t : SRef C (.ref R)),
      q.eval σ = some s → r.eval σ = some t → s.root ≠ t.root) :
    TRule (Δ := Δ) dl{cterm array2seq[a](.app3 .push st q x, r)} dl{cterm array2seq[a](st, r)} := by
  intro σ ρ l h
  obtain ⟨s', hs', t, ht, w, hw, rfl⟩ := eval_storSeq.1 h
  change (st.eval σ).bind (fun s => (q.eval σ).bind fun t =>
    s.push t fun _ => (x.eval σ).map SVal.strip) = some s' at hs'
  obtain ⟨s, hs, hs'⟩ := Option.bind_eq_some_iff.1 hs'
  obtain ⟨u, hu, hs'⟩ := Option.bind_eq_some_iff.1 hs'
  obtain ⟨_, _, _, _, _, _, _, _, hs'⟩ := Storage.push_some hs'
  exact eval_storSeq.2 ⟨s, hs, t, ht, w, (find_save_root (hne σ u t hu ht) hs').symm.trans hw, rfl⟩

end Solidity.SpecCollections
