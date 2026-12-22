import Solidity.Calculus.SpecCollections.Comprehensions
import Solidity.Calculus.SpecCollections.Views

/-!
# Collections and the formulas of the calculus

A formula of the calculus keeps its meaning under `base`, the equality of halting
terms included: `base(a = b)` compares total readings, `tm(a) == tm(b)` also asks
that both return.  Membership in a finite display and in a filter of literal values
is the calculus's own `Fml.finiteMember` and `Fml.filteredMember` with that
definedness beside it, so `sol_prove` takes what these rules leave.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ Γ' : Ctx} {Δ : List CSrt} {p : PrimTy} {σ : State C Γ} {ρ : CEnv Δ}

/-! ## Connectives -/

/-- A negation under `base`. -/
theorem baseNot (φ : Fml C Γ) : FRule (Δ := Δ) dl{cfml base(.not φ)} dl{cfml !base(φ)} :=
  fun _ _ => Iff.rfl
/-- A conjunction under `base`. -/
theorem baseAnd (φ ψ : Fml C Γ) :
    FRule (Δ := Δ) dl{cfml base(.and φ ψ)} dl{cfml base(φ) & base(ψ)} := fun _ _ => Iff.rfl
/-- An implication under `base`. -/
theorem baseImp (φ ψ : Fml C Γ) :
    FRule (Δ := Δ) dl{cfml base(.imp φ ψ)} dl{cfml base(φ) -> base(ψ)} := fun _ _ => Iff.rfl
/-- A universal quantifier under `base`. -/
theorem baseAll (x : Var) (φ : Fml C (.val p :: Γ)) :
    FRule (Δ := Δ) dl{cfml base(.all x p φ)} dl{cfml (∀ ‹x› : p; base(φ))} := fun _ _ => Iff.rfl
/-- A modality with no pending frame is the one of the collection formulas. -/
theorem baseModal {Γ' : Ctx} (m : Modality) (P : Prog C Γ Γ') (φ : Fml C Γ') :
    FRule (Δ := Δ) dl{cfml base(.modal m P .nil φ)} dl{cfml (⟨[P]⟩[m] base(φ))} := by
  intro σ _
  show m.afterRunTR (holds · φ) (Prog.runFrames σ P .nil) ↔
    m.afterRunTR (fun o => holds o.st φ) (Prog.run σ P)
  have e : Prog.runFrames σ P .nil = (Prog.run σ P).map (·.st) := by
    unfold Prog.runFrames
    cases Prog.run σ P <;> rfl
  rw [e]
  cases Prog.run σ P with
  | ok o => exact and_congr_right fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | error e =>
    exact and_congr_right fun _ =>
      not_congr ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-! ## Scalars -/

/-- A scalar term that returns is read alike by both. -/
theorem denote_of_eval {t : Tm C Γ (.val p)} {v : p.Denote} (h : t.eval σ = some v) :
    t.denote σ = some v := Tm.denote_eval σ t v h

/-- An equation of scalars: both return, and the calculus's equation holds. -/
theorem eqToBase (a b : Tm C Γ (.val p)) :
    FRule (Δ := Δ) dl{cfml tm(a) == tm(b)}
      dl{cfml wd(tm(a)) & wd(tm(b)) & base(.eq a b)} := by
  intro σ ρ
  refine sat_eq.trans ⟨?_, ?_⟩
  · rintro ⟨v, ha, hb⟩
    exact ⟨sat_wd.2 ⟨v, ha⟩, sat_wd.2 ⟨v, hb⟩,
      (denote_of_eval ha).trans (denote_of_eval hb).symm⟩
  · rintro ⟨ha, hb, h⟩
    obtain ⟨u, ha⟩ := sat_wd.1 ha
    obtain ⟨v, hb⟩ := sat_wd.1 hb
    cases (denote_of_eval ha).symm.trans (Eq.trans h (denote_of_eval hb))
    exact ⟨u, ha, hb⟩

/-- A scalar condition. -/
theorem condToBase (t : Tm C Γ (.val .bool)) :
    FRule (Δ := Δ) dl{cfml tm(t)}
      dl{cfml wd(tm(t)) & base(.eq t (.app0 (.lit (p := .bool) true)))} := by
  intro σ ρ
  constructor
  · intro h
    exact ⟨sat_wd.2 ⟨_, h⟩, denote_of_eval h⟩
  · rintro ⟨h, h'⟩
    obtain ⟨v, h⟩ := sat_wd.1 h
    cases (denote_of_eval h).symm.trans h'
    exact h

/-! ## Finite displays -/

/-- A display of scalars: every one of them returns. -/
theorem eval_seqLit {items : List (Tm C Γ (.val p))} {l : List p.Denote} :
    (CTm.seqLit (Δ := Δ) (items.map .tm)).eval ρ σ = some l ↔
      items.map (·.eval σ) = l.map some := by
  induction items generalizing l with
  | nil =>
    refine ⟨fun h => by cases h; rfl, fun h => ?_⟩
    cases l with
    | nil => rfl
    | cons _ _ => cases h
  | cons t ts ih =>
    refine eval_concat.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨_, h, l', h', rfl⟩
      obtain ⟨v, hv, rfl⟩ := eval_singleton.1 h
      exact congr (congrArg _ hv) (ih.1 h')
    · cases l with
      | nil => cases h
      | cons v l =>
        obtain ⟨hv, h⟩ := List.cons.inj h
        exact ⟨_, eval_singleton.2 ⟨v, hv, rfl⟩, l, ih.2 h, rfl⟩

theorem eval_setLit {items : List (Tm C Γ (.val p))} {S : FSet p.Denote} :
    (CTm.setLit (Δ := Δ) (items.map .tm)).eval ρ σ = some S ↔
      ∃ l, items.map (·.eval σ) = l.map some ∧ FSet.ofList l = S :=
  eval_app1.trans (exists_congr fun _ => and_congr_left fun _ => eval_seqLit)

/-- Membership in a display is the calculus's finite equality-membership, of
terms that return. -/
theorem memOfSetLit (key : Tm C Γ (.val p)) (items : List (Tm C Γ (.val p))) :
    FRule (Δ := Δ) dl{cfml tm(key) ∈ ‹.setLit (items.map .tm)›}
      dl{cfml wd(tm(key)) & wd(‹.setLit (items.map .tm)›) &
        base(Fml.finiteMember key items)} := by
  intro σ ρ
  refine sat_mem.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk, S, hS, h⟩
    refine ⟨sat_wd.2 ⟨k, hk⟩, sat_wd.2 ⟨S, hS⟩, (holds_finiteMember σ key items).2 ?_⟩
    obtain ⟨l, hl, rfl⟩ := eval_setLit.1 hS
    have h : some k ∈ items.map (·.eval σ) := hl ▸ List.mem_map_of_mem (FSet.mem_ofList.1 h)
    obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    exact ⟨t, ht, (denote_of_eval hk).trans (denote_of_eval e).symm⟩
  · rintro ⟨hk, hS, h⟩
    obtain ⟨k, hk⟩ := sat_wd.1 hk
    obtain ⟨S, hS⟩ := sat_wd.1 hS
    obtain ⟨t, ht, e⟩ := (holds_finiteMember σ key items).1 h
    refine ⟨k, hk, S, hS, ?_⟩
    obtain ⟨l, hl, rfl⟩ := eval_setLit.1 hS
    have h : t.eval σ ∈ l.map some := hl ▸ List.mem_map_of_mem ht
    obtain ⟨v, hv, h⟩ := List.mem_map.1 h
    cases (denote_of_eval hk).symm.trans (e.trans (denote_of_eval h.symm))
    exact FSet.mem_ofList.2 hv

/-- Membership in a filter of literal values is the calculus's filtered
membership, where the key and the condition return. -/
theorem memOfFilterLit (x : Var) (key : Tm C Γ (.val p)) (items : List p.Denote)
    (g : Tm C (.val p :: Γ) (.val .bool)) :
    FRule (Δ := Δ)
      dl{cfml tm(key) ∈ {‹x› ∈ ‹.setLit ((items.map fun v => .app0 (.lit v)).map .tm)› | tm(g)}}
      dl{cfml wd(tm(key)) &
        wd({‹x› ∈ ‹.setLit ((items.map fun v => .app0 (.lit v)).map .tm)› | tm(g)}) &
        base(Fml.filteredMember x key items (.eq g (.app0 (.lit (p := .bool) true))))} := by
  intro σ ρ
  have hlit : (CTm.setLit (Δ := Δ) ((items.map fun v => (.app0 (.lit v) : Tm C Γ _)).map .tm)).eval
      ρ σ = some (FSet.ofList items) := eval_setLit.2 ⟨items, by rw [List.map_map]; rfl, rfl⟩
  refine sat_mem.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk, S, hS, h⟩
    refine ⟨sat_wd.2 ⟨k, hk⟩, sat_wd.2 ⟨S, hS⟩, (holds_filteredMember σ x key items _).2 ?_⟩
    obtain ⟨_, ha, _, rfl⟩ := eval_filter.1 hS
    cases hlit.symm.trans ha
    obtain ⟨hm, hg⟩ := FSet.mem_filter.1 h
    exact ⟨k, FSet.mem_ofList.1 hm, denote_of_eval hk, denote_of_eval (isTrue_iff.1 hg)⟩
  · rintro ⟨hk, hS, h⟩
    obtain ⟨k, hk⟩ := sat_wd.1 hk
    obtain ⟨S, hS⟩ := sat_wd.1 hS
    obtain ⟨v, hv, e, hg⟩ := (holds_filteredMember σ x key items _).1 h
    cases (denote_of_eval hk).symm.trans e
    refine ⟨k, hk, S, hS, ?_⟩
    obtain ⟨_, ha, hd, rfl⟩ := eval_filter.1 hS
    cases hlit.symm.trans ha
    refine FSet.mem_filter.2 ⟨FSet.mem_ofList.2 hv, isTrue_iff.2 ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hd k (FSet.mem_ofList.2 hv))
    have hb : g.eval (σ.push (t := .val p) k) = some b := hb
    cases (denote_of_eval hb).symm.trans hg
    exact hb

/-! ## Membership in an array -/

theorem mem_iff_index {l : List p.Denote} (hl : l.length < 2 ^ 256) {v : p.Denote} :
    v ∈ l ↔ ∃ i : PrimTy.uint.Denote, l[i.1.toNat]? = some v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨n, h⟩
    have := (List.getElem?_eq_some_iff.1 h).1
    exact ⟨⟨n, by simp only [PrimTy.inRange, decide_eq_true_eq]; omega⟩, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, h⟩

/-- An element of a storage array: some index reads it. -/
theorem memOfArray2seq (x : Tm C Γ (.val p)) (st : Tm C Γ .st)
    (r : Tm C Γ (.path (.ref (.array (.prim p))))) :
    FRule (Δ := Δ) dl{cfml tm(x) ∈ array2seq[.dyn](st, r)}
      dl{cfml wd(array2seq[.dyn](st, r)) & (∃ i : .uint;
        tm(storGet .dyn (st.wk (.drop .refl)) (r.wk (.drop .refl)) (.pvV .here)) ==
          tm(x.wk (.drop .refl)))} := by
  intro σ ρ
  have key : ∀ {s q v}, st.eval σ = some s → r.eval σ = some q → s.find q = some v → ∀ y,
      (y ∈ words .dyn v ↔ ∃ i : PrimTy.uint.Denote,
        (storGet .dyn (st.wk (.drop .refl)) (r.wk (.drop .refl)) (.pvV .here)).eval
          (σ.push (t := .val .uint) i) = some y) := by
    intro s q v hs hq hv y
    have hl : (words .dyn v).length < 2 ^ 256 := by
      cases v with
      | array e sh hn =>
        show (e.toList.map _).length < _
        rwa [List.length_map, SVec.length_toList]
    refine (mem_iff_index hl).trans (exists_congr fun i => ?_)
    refine (find_elem .dyn s q i v hv y).symm.trans (Iff.trans ?_ eval_storGet.symm)
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨s, (Tm.eval_wk _ _ st).trans hs, q, (Tm.eval_wk _ _ r).trans hq, i, rfl, t, ht, h⟩
    · rintro ⟨s', hs', q', hq', i', hi, t, ht, h⟩
      cases hs.symm.trans ((Tm.eval_wk _ _ st).symm.trans hs')
      cases hq.symm.trans ((Tm.eval_wk _ _ r).symm.trans hq')
      cases hi
      exact ⟨t, ht, h⟩
  refine sat_mem.trans ⟨?_, ?_⟩
  · rintro ⟨y, hy, l, hl, h⟩
    refine ⟨sat_wd.2 ⟨l, hl⟩, sat_ex.2 ?_⟩
    obtain ⟨s, hs, q, hq, v, hv, rfl⟩ := eval_storSeq.1 hl
    obtain ⟨i, hi⟩ := (key hs hq hv y).1 h
    exact ⟨i, sat_eq.2 ⟨y, hi, (Tm.eval_wk _ _ x).trans hy⟩⟩
  · rintro ⟨hl, h⟩
    obtain ⟨l, hl⟩ := sat_wd.1 hl
    obtain ⟨i, h⟩ := sat_ex.1 h
    obtain ⟨y, hi, hy⟩ := sat_eq.1 h
    obtain ⟨s, hs, q, hq, v, hv, rfl⟩ := eval_storSeq.1 hl
    exact ⟨y, (Tm.eval_wk _ _ x).symm.trans hy, _, hl, (key hs hq hv y).2 ⟨i, hi⟩⟩

/-- An element of a memory array: some index reads it. -/
theorem memOfMemory2seq (x : Tm C Γ (.val p)) (m : Tm C Γ .mem)
    (o : Tm C Γ (.ident (.array (.prim p)))) :
    FRule (Δ := Δ) dl{cfml tm(x) ∈ memory2seq[.dyn](m, o)}
      dl{cfml wd(memory2seq[.dyn](m, o)) & (∃ i : .uint;
        tm(memGet .dyn (m.wk (.drop .refl)) (o.wk (.drop .refl)) (.pvV .here)) ==
          tm(x.wk (.drop .refl)))} := by
  intro σ ρ
  have key : ∀ {g : Grown σ.H (fun _ => Unit)} {id : Nat} {l : List p.Denote},
      m.eval σ = some g → o.eval σ = some id → memSeqV .dyn g.heap id = some l → ∀ y,
      (y ∈ l ↔ ∃ i : PrimTy.uint.Denote,
        (memGet .dyn (m.wk (.drop .refl)) (o.wk (.drop .refl)) (.pvV .here)).eval
          (σ.push (t := .val .uint) i) = some y) := by
    intro g id l hg ho hl y
    have hlt : l.length < 2 ^ 256 := by
      obtain ⟨q, _, rfl⟩ := memSeqV_eq.1 hl
      exact g.heap.len_dyn_lt q
    refine (mem_iff_index hlt).trans (exists_congr fun i => ?_)
    refine Iff.trans ?_ eval_memGet.symm
    constructor
    · intro h
      exact ⟨g, (Tm.eval_wk _ _ m).trans hg, id, (Tm.eval_wk _ _ o).trans ho, i, rfl,
        (read_elem .dyn g id i y).2 ⟨l, hl, h⟩⟩
    · rintro ⟨g', hg', id', ho', i', hi, h⟩
      cases hg.symm.trans ((Tm.eval_wk _ _ m).symm.trans hg')
      cases ho.symm.trans ((Tm.eval_wk _ _ o).symm.trans ho')
      cases hi
      obtain ⟨l', hl', h⟩ := (read_elem .dyn g id i y).1 h
      cases hl.symm.trans hl'
      exact h
  refine sat_mem.trans ⟨?_, ?_⟩
  · rintro ⟨y, hy, l, hl, h⟩
    refine ⟨sat_wd.2 ⟨l, hl⟩, sat_ex.2 ?_⟩
    obtain ⟨g, hg, id, ho, hv⟩ := eval_memSeq.1 hl
    obtain ⟨i, hi⟩ := (key hg ho hv y).1 h
    exact ⟨i, sat_eq.2 ⟨y, hi, (Tm.eval_wk _ _ x).trans hy⟩⟩
  · rintro ⟨hl, h⟩
    obtain ⟨l, hl⟩ := sat_wd.1 hl
    obtain ⟨i, h⟩ := sat_ex.1 h
    obtain ⟨y, hi, hy⟩ := sat_eq.1 h
    obtain ⟨g, hg, id, ho, hv⟩ := eval_memSeq.1 hl
    exact ⟨y, (Tm.eval_wk _ _ x).symm.trans hy, _, hl, (key hg ho hv y).2 ⟨i, hi⟩⟩

/-- Where a view is defined: the storage names an array at the path, … -/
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

/-- … and the memory holds an object of the array's type at the identity. -/
theorem wdMemory2seq {R : RefTy} (a : ArrTy R (.prim p)) (m : Tm C Γ .mem)
    (o : Tm C Γ (.ident R)) (σ : State C Γ) (ρ : CEnv Δ) :
    (dl{cfml wd(memory2seq[a](m, o))} : CFml C Γ Δ).sat σ ρ ↔
      ∃ g, ∃ id : Nat, m.eval σ = some g ∧ o.eval σ = some id ∧
        ∃ q, HRef.ofId? g.H' R id = some q := by
  refine sat_wd.trans ⟨?_, ?_⟩
  · rintro ⟨_, h⟩
    obtain ⟨g, hg, id, ho, hv⟩ := eval_memSeq.1 h
    obtain ⟨q, hq, _⟩ := memSeqV_eq.1 hv
    exact ⟨g, id, hg, ho, q, hq⟩
  · rintro ⟨g, id, hg, ho, q, hq⟩
    exact ⟨_, eval_memSeq.2 ⟨g, hg, id, ho, memSeqV_eq.2 ⟨q, hq, rfl⟩⟩⟩

end Solidity.SpecCollections
