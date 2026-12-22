import Solidity.Calculus.SpecCollections.Definedness
import Solidity.Theory.Typed.Leaves
import Solidity.Theory.Typed.Mem

/-!
# Arrays as sequences

KeY's `array2seq` with its rules `lenOfArray2seq` and `getOfArray2seq`, for a
storage array at a path and a memory array at an identity, and what each write of
the program logic does to the view: an element written is `s[i := v]`, a push is
`s ++ [v]`, a pop is the prefix without the last element, and a write elsewhere
leaves it.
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
/-- `read(m, o[i])`. -/
abbrev memGet (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) : Tm C Γ (.val p) := .app2 .read m (.app2 (.mat a) o i)
/-- `write(m, o[i], v)`. -/
abbrev memPut (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) (v : Tm C Γ (.val p)) : Tm C Γ .mem :=
  .app3 .write m (.app2 (.mat a) o i) (.app1 .mval v)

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

/-- An element in range, read. -/
theorem find_elem (a : ArrTy R (.prim p)) (st : Storage C) (r : SRef C (.ref R))
    (i : PrimTy.uint.Denote) (v : SVal (.ref R)) (hv : st.find r = some v) (x : p.Denote) :
    (∃ q, st.atT (.arr a) r i = some q ∧ st.find q = some (.prim x)) ↔
      (words a v)[i.1.toNat]? = some x := by
  cases a with
  | dyn =>
    cases v with
    | array e sh hn =>
      rename_i n
      have hl : e.toList.length = n := SVec.length_toList e
      have hw : words (.dyn (E := .prim p)) (.array e sh hn) =
        e.toList.map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote) := rfl
      have hat : st.atT (.arr .dyn) r i =
          if i.1.toNat < n then some (r.append (.at i .nil)) else none := by
        simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
        show (if i.1.toNat < n then some () else none).bind _ = _
        split
        · rw [Option.bind_some, SRef.index, Path.index_dyn]
        · rfl
      rw [hat, hw, List.getElem?_map]
      by_cases hi : i.1.toNat < n
      · rw [if_pos hi]
        have hf : st.find (r.append (.at i .nil)) = e.toList[i.1.toNat]? := by
          rw [Storage.find_appendM, hv, Option.bind_some, SVal.findM_at_nil,
            List.getElem?_append_left (by omega)]
        constructor
        · rintro ⟨q, hq, h⟩
          cases hq
          rw [hf] at h
          rw [h]; rfl
        · intro h
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
          exact ⟨_, rfl, hf.trans (hy.trans (congrArg some (prim_view y)))⟩
      · rw [if_neg hi, List.getElem?_eq_none (by omega)]
        exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩
  | fixed =>
    cases v with
    | fixed e =>
      rename_i n
      have hl : e.toList.length = n := SVec.length_toList e
      have hw : words (.fixed (E := .prim p)) (.fixed e) =
        e.toList.map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote) := rfl
      have hat : st.atT (.arr .fixed) r i =
          if i.1.toNat < n then some (r.append (.atF i .nil)) else none := by
        simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
        show (if i.1.toNat < n then some () else none).bind _ = _
        split
        · rw [Option.bind_some, SRef.index, Path.index_fixed]
        · rfl
      rw [hat, hw, List.getElem?_map]
      by_cases hi : i.1.toNat < n
      · rw [if_pos hi]
        have hf : st.find (r.append (.atF i .nil)) = e.toList[i.1.toNat]? := by
          rw [Storage.find_appendM, hv, Option.bind_some, SVal.findM_atF']
          cases e.toList[i.1.toNat]? with
          | none => rfl
          | some y => exact SVal.findM_nil' y
        constructor
        · rintro ⟨q, hq, h⟩
          cases hq
          rw [hf] at h
          rw [h]; rfl
        · intro h
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
          exact ⟨_, rfl, hf.trans (hy.trans (congrArg some (prim_view y)))⟩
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
    refine ⟨v, ?_⟩
    cases a with
    | dyn =>
      cases v with
      | array e sh hn =>
        rename_i n
        have hl : e.toList.length = n := SVec.length_toList e
        simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some] at hq
        change (if i.1.toNat < n then some () else none).bind _ = _ at hq
        split at hq
        · rename_i hi
          rw [Option.bind_some, SRef.index, Path.index_dyn] at hq
          cases hq
          rw [Storage.save_append, hv, Option.bind_some, Option.bind_eq_some_iff] at h
          obtain ⟨v', hs, h⟩ := h
          refine ⟨v', rfl, Storage.find_save_same h, ?_, ?_⟩
          · show _ < (e.toList.map _).length
            rw [List.length_map]; omega
          · have hg : (e.toList ++ sh.toList)[i.1.toNat]? = some e.toList[i.1.toNat] := by
              rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            simp only [SVal.saveM, hg, Option.bind_eq_bind, Option.bind_some,
              Option.some.injEq] at hs
            subst hs
            show (SVec.toList (SVec.ofList _)).map _ = (e.toList.map _).set _ _
            rw [SVec.toList_ofList, List.set_append_left _ _ (by omega),
              List.take_append_of_le_length (by rw [List.length_set]; omega),
              List.take_of_length_le (by rw [List.length_set]; omega), List.map_set]
            rfl
        · cases hq
    | fixed =>
      cases v with
      | fixed e =>
        rename_i n
        have hl : e.toList.length = n := SVec.length_toList e
        simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some] at hq
        change (if i.1.toNat < n then some () else none).bind _ = _ at hq
        split at hq
        · rename_i hi
          rw [Option.bind_some, SRef.index, Path.index_fixed] at hq
          cases hq
          rw [Storage.save_append, hv, Option.bind_some, Option.bind_eq_some_iff] at h
          obtain ⟨v', hs, h⟩ := h
          refine ⟨v', rfl, Storage.find_save_same h, ?_, ?_⟩
          · show _ < (e.toList.map _).length
            rw [List.length_map]; omega
          · simp only [SVal.saveM, List.getElem?_eq_getElem (show i.1.toNat < e.toList.length by omega),
              Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hs
            subst hs
            show (SVec.toList (SVec.set e _ _)).map _ = (e.toList.map _).set _ _
            rw [SVec.toList_set, List.map_set]
            rfl
        · cases hq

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

/-- A save under one state variable leaves the others. -/
theorem find_save_root {T U : Ty} {st st' : Storage C} {q : SRef C T} {r : SRef C U} {x : SVal T}
    (hne : q.root ≠ r.root) (h : st.save q x = some st') : st'.find r = st.find r := by
  unfold Storage.save at h
  obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  unfold Storage.find
  exact congrArg (fun v => SVal.find v r.path) (SFields.get_set_ne st _ _ hne y)

/-- A save at one key of a mapping leaves the others. -/
theorem find_save_key {K : PrimTy} {V : Ty} {st st' : Storage C}
    {r : SRef C (.ref (.mapping K V))} {i j : K.Denote} {x : SVal V} (hne : i ≠ j)
    (h : st.save (r.index .map i) x = some st') :
    st'.find (r.index .map j) = st.find (r.index .map j) := by
  rw [SRef.index, Path.index_map] at h ⊢
  rw [Storage.save_append] at h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hs, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Storage.find_appendM, Storage.find_appendM, hv, Storage.find_save_same h, Option.bind_some,
    Option.bind_some]
  exact SVal.findM_saveM_diverges (.key _ _ hne) v x hs

/-! ### Memory -/

theorem memSeqV_eq {a : ArrTy R (.prim p)} {H : HTy} {hp : Heap H} {id : Nat}
    {l : List p.Denote} :
    memSeqV a hp id = some l ↔ ∃ o, HRef.ofId? H R id = some o ∧ MObj.elems a (hp.get o) = l :=
  Option.map_eq_some_iff

/-- An element in range, read. -/
theorem read_elem (a : ArrTy R (.prim p)) {H : HTy} (m : Grown H (fun _ => Unit)) (id : Nat)
    (i : PrimTy.uint.Denote) (x : p.Denote) :
    m.readT (.index id a i) = some x ↔
      ∃ l, memSeqV a m.heap id = some l ∧ l[i.1.toNat]? = some x := by
  unfold Grown.readT memSeqV
  rw [MAddrT.resolve_eq_resolveM, MAddrT.resolveM]
  cases HRef.ofId? m.H' R id with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some o => exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

/-- An element written: the view with it replaced. -/
theorem write_elem {a : ArrTy R (.prim p)} {H : HTy} {m m' : Grown H (fun _ => Unit)} {id : Nat}
    {i : PrimTy.uint.Denote} {x : p.Denote}
    (h : m.writeT (T := .prim p) (.index id a i) x = some m') :
    ∃ l : List p.Denote, memSeqV a m.heap id = some l ∧ i.1.toNat < l.length ∧
      memSeqV a m'.heap id = some (l.set i.1.toNat x) := by
  unfold Grown.writeT at h
  rw [MAddrT.resolve_eq_resolveM, MAddrT.resolveM] at h
  cases ho : HRef.ofId? m.H' R id with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h
    change (m.heap.setIndex o a i x).bind _ = _ at h
    obtain ⟨hp, hw, h⟩ := Option.bind_eq_some_iff.1 h
    unfold Heap.setIndex at hw
    split at hw
    · rename_i hi
      cases hw; cases h
      refine ⟨_, memSeqV_eq.2 ⟨o, ho, rfl⟩, hi, memSeqV_eq.2 ⟨o, ho, ?_⟩⟩
      rw [Heap.get_set_same, MObj.elems_setElem]
    · cases hw

/-- A write to another object leaves the view. -/
theorem write_frame {R' : RefTy} {q : PrimTy} {a : ArrTy R (.prim p)} {b : ArrTy R' (.prim q)}
    {H : HTy} {m m' : Grown H (fun _ => Unit)} {id id' : Nat} (hne : id ≠ id')
    {i : PrimTy.uint.Denote} {x : q.Denote}
    (h : m.writeT (T := .prim q) (.index id b i) x = some m') :
    memSeqV a m'.heap id' = memSeqV a m.heap id' := by
  unfold Grown.writeT at h
  rw [MAddrT.resolve_eq_resolveM, MAddrT.resolveM] at h
  cases ho : HRef.ofId? m.H' R' id with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h
    change (m.heap.setIndex o b i x).bind _ = _ at h
    obtain ⟨hp, hw, h⟩ := Option.bind_eq_some_iff.1 h
    unfold Heap.setIndex at hw
    split at hw
    · cases hw; cases h
      show memSeqV a (m.heap.set o _) id' = _
      unfold memSeqV
      cases ho' : HRef.ofId? m.H' R id' with
      | none => rfl
      | some o' =>
        refine congrArg some (congrArg _ (Heap.get_set_ne _ o o' ?_ _))
        rw [HRef.id_of_ofId? ho, HRef.id_of_ofId? ho']; exact hne
    · cases hw

/-! ## Rules -/

variable {σ : State C Γ} {ρ : CEnv Δ}

theorem eval_storSeq {a : ArrTy R (.prim p)} {st : Tm C Γ .st} {r : Tm C Γ (.path (.ref R))}
    {l : List p.Denote} : (CTm.storSeq a st r : CTm C Γ Δ _).eval ρ σ = some l ↔
      ∃ s, st.eval σ = some s ∧ ∃ q, r.eval σ = some q ∧ ∃ v, s.find q = some v ∧ words a v = l := by
  simp only [CTm.eval, Option.bind_eq_some_iff, storSeqV_eq]

theorem eval_memSeq {a : ArrTy R (.prim p)} {m : Tm C Γ .mem} {o : Tm C Γ (.ident R)}
    {l : List p.Denote} : (CTm.memSeq a m o : CTm C Γ Δ _).eval ρ σ = some l ↔
      ∃ g, m.eval σ = some g ∧ ∃ id : Nat, o.eval σ = some id ∧ memSeqV a g.heap id = some l := by
  simp only [CTm.eval, Option.bind_eq_some_iff]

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

/-- `lenOfArray2seq`, storage. -/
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

/-- `getOfArray2seq`, storage: the view at an index is the element there, … -/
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

/-- `lenOfArray2seq`, memory. -/
theorem lenOfMemory2seq (m : Tm C Γ .mem) (o : Tm C Γ (.ident (.array (.prim p)))) :
    TRule (Δ := Δ) dl{cterm |memory2seq[.dyn](m, o)|}
      dl{cterm toInt(tm(.app2 .mlen m o))} := by
  intro σ ρ v h
  obtain ⟨l, hl, rfl⟩ := eval_len.1 h
  obtain ⟨g, hg, id, hid, hl⟩ := eval_memSeq.1 hl
  obtain ⟨q, hq, rfl⟩ := memSeqV_eq.1 hl
  refine eval_index.2 ⟨g.heap.lenU q, ?_, rfl⟩
  show (m.eval σ).bind (fun g => (o.eval σ).bind fun id =>
    (HRef.ofId? g.H' (.array (.prim p)) id).bind fun q => some (g.heap.lenU q)) = _
  rw [hg, hid, Option.bind_some, Option.bind_some, hq]; rfl

theorem eval_memGet {a : ArrTy R (.prim p)} {m : Tm C Γ .mem} {o : Tm C Γ (.ident R)}
    {i : Tm C Γ (.val .uint)} {x : p.Denote} : (memGet a m o i).eval σ = some x ↔
      ∃ g, m.eval σ = some g ∧ ∃ id : Nat, o.eval σ = some id ∧ ∃ n, i.eval σ = some n ∧
        g.readT (T := .prim p) (.index id a n) = some x := by
  show (m.eval σ).bind (fun g => ((o.eval σ).bind fun id => (i.eval σ).bind fun n =>
    some (MAddrT.index id a n)).bind fun ad => g.readT ad) = some x ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨g, hg, _, ⟨id, hid, n, hn, rfl⟩, h⟩
    exact ⟨g, hg, id, hid, n, hn, h⟩
  · rintro ⟨g, hg, id, hid, n, hn, h⟩
    exact ⟨g, hg, _, ⟨id, hid, n, hn, rfl⟩, h⟩

/-- `getOfArray2seq`, memory, … -/
theorem getOfMemory2seq (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) :
    TRule (Δ := Δ) dl{cterm memory2seq[a](m, o)[toInt(tm(i))]}
      dl{cterm tm(memGet a m o i)} := by
  intro σ ρ v h
  obtain ⟨l, h, n, hn, _, hl⟩ := eval_get.1 h
  obtain ⟨g, hg, id, hid, h⟩ := eval_memSeq.1 h
  obtain ⟨n, hi, rfl⟩ := eval_index.1 hn
  exact eval_memGet.2 ⟨g, hg, id, hid, n, hi, (read_elem a g id n v).2 ⟨l, h, hl⟩⟩

/-- … and backwards. -/
theorem memory2seqOfGet (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) :
    TRule (Δ := Δ) dl{cterm tm(memGet a m o i)}
      dl{cterm memory2seq[a](m, o)[toInt(tm(i))]} := by
  intro σ ρ v h
  obtain ⟨g, hg, id, hid, n, hn, h⟩ := eval_memGet.1 h
  obtain ⟨l, h, hl⟩ := (read_elem a g id n v).1 h
  exact eval_get.2 ⟨l, eval_memSeq.2 ⟨g, hg, id, hid, h⟩, n.1, eval_index.2 ⟨n, hn, rfl⟩,
    PrimTy.uint_nonneg n, hl⟩

theorem eval_memPut {a : ArrTy R (.prim p)} {m : Tm C Γ .mem} {o : Tm C Γ (.ident R)}
    {i : Tm C Γ (.val .uint)} {x : Tm C Γ (.val p)} {g' : Grown σ.H (fun _ => Unit)} :
    (memPut a m o i x).eval σ = some g' ↔
      ∃ g, m.eval σ = some g ∧ ∃ id : Nat, o.eval σ = some id ∧ ∃ n, i.eval σ = some n ∧
        ∃ y : p.Denote, x.eval σ = some y ∧
          g.writeT (T := .prim p) (.index id a n) y = some g' := by
  show (m.eval σ).bind (fun g => ((o.eval σ).bind fun id => (i.eval σ).bind fun n =>
    some (MAddrT.index id a n)).bind fun ad => (x.eval σ).bind fun y => g.writeT ad y) = some g' ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨g, hg, _, ⟨id, hid, n, hn, rfl⟩, h⟩
    exact ⟨g, hg, id, hid, n, hn, h⟩
  · rintro ⟨g, hg, id, hid, n, hn, h⟩
    exact ⟨g, hg, _, ⟨id, hid, n, hn, rfl⟩, h⟩

/-- An element written. -/
theorem memory2seqOfWrite (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) (x : Tm C Γ (.val p)) :
    TRule (Δ := Δ) dl{cterm memory2seq[a](memPut a m o i x, o)}
      dl{cterm memory2seq[a](m, o)[toInt(tm(i)) := tm(x)]} := by
  intro σ ρ l h
  obtain ⟨g', hg', id, hid, h⟩ := eval_memSeq.1 h
  obtain ⟨g, hg, id', hid', n, hn, y, hy, hw⟩ := eval_memPut.1 hg'
  cases hid.symm.trans hid'
  obtain ⟨l₀, h₀, hi, h₁⟩ := write_elem hw
  cases h.symm.trans h₁
  have := PrimTy.uint_nonneg n
  exact eval_upd.2 ⟨l₀, eval_memSeq.2 ⟨g, hg, id, hid, h₀⟩, n.1, eval_index.2 ⟨n, hn, rfl⟩, y, hy,
    ⟨this, by omega⟩, rfl⟩

/-- A write to another array leaves the view. -/
theorem memory2seqOfWriteFrame {R' : RefTy} {q : PrimTy} (a : ArrTy R (.prim p))
    (b : ArrTy R' (.prim q)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R)) (o' : Tm C Γ (.ident R'))
    (i : Tm C Γ (.val .uint)) (x : Tm C Γ (.val q)) (s : CTm C Γ Δ (.seq p)) :
    ∀ (σ : State C Γ) (ρ : CEnv Δ), (o'.eval σ ≠ (o.eval σ : Option Nat)) →
      (dl{cfml memory2seq[a](memPut b m o' i x, o) == s}).sat σ ρ →
      (dl{cfml memory2seq[a](m, o) == s}).sat σ ρ := by
  intro σ ρ hne h
  obtain ⟨l, h, hs⟩ := sat_eq.1 h
  obtain ⟨g', hg', id, hid, h⟩ := eval_memSeq.1 h
  obtain ⟨g, hg, id', hid', n, hn, y, hy, hw⟩ := eval_memPut.1 hg'
  rw [write_frame (fun e => hne (hid'.trans ((congrArg some e).trans hid.symm))) hw] at h
  exact sat_eq.2 ⟨l, eval_memSeq.2 ⟨g, hg, id, hid, h⟩, hs⟩

end Solidity.SpecCollections
