import Solidity.Examples.Benchmark.DataStructures.EnumerableSet
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.RunAccel

/-!
# Total specifications of the enumerable set: `contains`, `add`

`_indexes` is the 1-based inverse of `_values` (`RepInv`; as a formula `rep![…]{…}`).  It holds of
the initial storage (`init_rep`) and is a hypothesis inside `ensures`, never a `requires`:
`contains` and `add` revert from no state (`contains_total`, `add_total`).

The proofs run the bodies directly, with the lemmas of `Run`: `TotalSpec.ofValid'` takes neither an
`if` nor a `push` (`Prog.revOnly`), and `sol_close` stops on the equivalence in `contains_total`.
-/

namespace Solidity.Examples.TotalSpecs.EnumerableSet

open scoped Scoped
open Decide (has_obs)
open Solidity.Examples.Benchmark.DataStructures.EnumerableSet
local instance : InContract := ⟨EnumerableSet⟩

/-! ## The two fields and what the storage operations do to them -/

abbrev U := PrimTy.uint.Denote
abbrev ES := EnumerableSet
abbrev Sto := Storage ES
abbrev uz : U := PrimTy.uint.ofLit 0 (by decide)
abbrev u1 : U := PrimTy.uint.ofLit 1 (by decide)

def valuesRef : SRef ES (.ref (.array (.prim .uint))) := SRef.ofRoot "_values" rfl
def idxR (w : U) : SRef ES (.prim .uint) := ⟨"_indexes", rfl, .key w .nil⟩
def valR (j : U) : SRef ES (.prim .uint) := ⟨"_values", rfl, .at j .nil⟩
/-- `_indexes[w]`, `_values[j]` and `_values.length` of a storage. -/
noncomputable def idx (st : Sto) (w : U) : U := st.obs.word (.ref (idxR w))

noncomputable def val (st : Sto) (j : U) : U := st.obs.word (.ref (valR j))
noncomputable def size (st : Sto) : Nat := st.obs.len (.ref valuesRef)
theorem ref_idx (h) (w : U) : (SRef.ofRoot (C := ES) "_indexes" h).index
    (IndexTy.map (k := .uint) (V := .prim .uint)) w = idxR w := by
  rw [SRef.index, SRef.append, Path.index_map]; exact congrArg (SRef.mk _ _) (Path.append_nil _)

theorem ref_val (h) (w : U) : (SRef.ofRoot (C := ES) "_values" h).index
    (IndexTy.arr (ArrTy.dyn (E := .prim .uint))) w = valR w := by
  rw [SRef.index, SRef.append, Path.index_dyn]; exact congrArg (SRef.mk _ _) (Path.append_nil _)

theorem valR_app (j : U) : SLoc.ref (valR j) = ObsLoc.app (SLoc.ref valuesRef) (.at j .nil) :=
  congrArg SLoc.ref (congrArg (SRef.mk _ _) (Path.append_nil _).symm)

theorem at_strip {k j : U} (h : k ≠ j) : ObsLoc.strip? (Path.at k .nil :
    Path (.ref (.array (.prim .uint))) _) (Path.at j .nil : Path _ (.prim .uint)) = none :=
  (if_neg h : (if k = j then Path.strip? Path.nil Path.nil else none) = none)

theorem find_size (st : Sto) : (st.obs.find (.ref valuesRef)).len .nil = size st := by
  rw [Obs.find_len, ObsLoc.app_nil]; rfl

theorem find_values (st : Sto) :
    ∃ e sh hn, st.find valuesRef = some (.array (n := size st) e sh hn) := by
  cases h : st.find valuesRef with
  | none => exact absurd h (Storage.find_ne_none_total st _ rfl)
  | some a =>
    cases a with
    | array e sh hn => cases Storage.obs_len_ref_some h; exact ⟨e, sh, hn, rfl⟩

theorem size_lt (st : Sto) : size st < 2 ^ 256 := Decide.obs_len_lt st valuesRef
theorem has_values (st : Sto) : st.obs.has (.ref valuesRef) = true := by
  obtain ⟨_, _, _, h⟩ := find_values st; rw [has_obs, h]; rfl

theorem find_word {st : Sto} {r : SRef ES (.prim .uint)} (h : st.find r ≠ none) :
    st.find r = some (.prim (st.obs.word (.ref r))) := by
  obtain ⟨x, h⟩ := Option.ne_none_iff_exists'.1 h
  rw [Storage.obs_word_ref_some h, h]; cases x; rfl

theorem find_idx (st : Sto) (w : U) : st.find (idxR w) = some (.prim (idx st w)) :=
  find_word (Storage.find_ne_none_total st _ rfl)

/-- `_indexes[w] = x;` -/
theorem save_idx (st : Sto) (w x : U) : ∃ st' : Sto, st.save (idxR w) (.prim x) = some st' ∧
    (∀ u, idx st' u = if u = w then x else idx st u) ∧ (∀ j, val st' j = val st j) ∧
    size st' = size st := by
  obtain ⟨st', h⟩ := Storage.save_of_find (find_idx st w) (.prim x)
  refine ⟨st', h, ?_⟩
  simp only [idx, val, size, Storage.obs_save h]
  refine ⟨fun u => ?_, fun j => Obs.save_word_frame _ _ rfl, Obs.save_len_frame _ _ rfl⟩
  split
  · subst_vars; exact Obs.save_word_same _ _ _
  · next e => exact Obs.save_word_frame _ _ (if_neg (Ne.symm e) :
      (if w = u then Path.strip? Path.nil Path.nil else none) = none)

/-- `_values.push(x);` below the maximal length. -/
theorem push_values (st : Sto) (x : U) (hs : size st + 1 < 2 ^ 256) :
    ∃ st' : Sto, st.push valuesRef (fun _ => some (.prim x)) = some st' ∧
    (∀ u, idx st' u = idx st u) ∧
    (∀ k : U, val st' k = if k.1 = size st then x else val st k) ∧ size st' = size st + 1 := by
  obtain ⟨st', h⟩ := Option.isSome_iff_exists.1 <|
    (Decide.Storage.push_isSome st valuesRef (fun _ => some (.prim x)) fun _ => rfl).trans <| by
      rw [has_values, Bool.true_and]; exact decide_eq_true hs
  have hsz : ((uintOfNat (size st)).1 : Int) = size st := uintOfNat_val (size_lt st)
  refine ⟨st', h, fun u => ?_, fun k => ?_, ?_⟩
  · simp only [idx, Storage.obs_push h]; exact Obs.findOnPushFrame _ _ rfl
  · simp only [val, valR_app, Storage.obs_push h, Obs.push, Obs.save_word_below, TVal.pushA,
      TVal.setLen, find_size]
    split
    · next hk =>
      obtain rfl : k = uintOfNat (size st) := Subtype.ext (hk.trans hsz.symm)
      exact Obs.save_word_same _ _ _
    · next hk => exact Obs.save_word_frame _ _ (at_strip fun e => hk (e ▸ hsz))
  · rw [← find_size, Storage.obs_push h, Obs.push, Obs.find_save_same, ← find_size]; rfl

/-! ## The bodies, statement by statement -/

def addCall : Fml EnumerableSet [] := dl!{ [ bool b = add(v); ] true }
def containsCall : Fml EnumerableSet [] := dl!{ [ bool b = contains(v); ] true }
abbrev addBody := call_part% 2 addCall
abbrev containsBody := call_part% 2 containsCall
theorem len_eq (st : Sto) (h) : st.len (E := .prim .uint) (SRef.ofRoot "_values" h) =
    some (lenU (size st) (size_lt st)) := by
  obtain ⟨e, sh, hn, hf⟩ := find_values st
  unfold Storage.len
  rw [show SRef.ofRoot "_values" h = valuesRef from rfl, hf]; rfl

theorem full_eq (st : Sto) (h) : st.full (E := .prim .uint) (SRef.ofRoot "_values" h) =
    !decide (size st + 1 < 2 ^ 256) := by
  obtain ⟨e, sh, hn, hf⟩ := find_values st
  unfold Storage.full
  rw [show SRef.ofRoot "_values" h = valuesRef from rfl, hf]; rfl

theorem pure_ok {α : Type} (a : α) : (pure a : TRes α) = .ok a := rfl
theorem sub_some (a b : U) (h) (hab : b.1 ≤ a.1) :
    ∃ c : U, BinOp.sub.evalT h a b = some c ∧ c.1 = a.1 - b.1 := by
  have := uint_bounds a; have := uint_bounds b
  exact Decide.uint_ofInt?_some (by omega) (by omega)

namespace Run
variable {Γ Γ₁ Γ₂ : Ctx} {σ : State ES Γ} {σ₁ : State ES Γ₁} {σ₂ : State ES Γ₂}
  {r : TRes (State ES Γ₂)} {t : THalt} {k e : Val ES Γ .uint} {w x : U} {s : Sto} {hr hr'}

theorem cons {s : Stmt ES Γ Γ₁} {P : Prog ES Γ₁ Γ₂} (hs : Stmt.runSt σ s = .ok σ₁)
    (hP : Prog.runSt σ₁ P = r) : Prog.runSt σ (.cons s P) = r := by
  rw [Prog.runSt_cons, hs]; exact hP

theorem stop {s : Stmt ES Γ Γ₁} {P : Prog ES Γ₁ Γ₂} (hs : Stmt.runSt σ s = .error t) :
    Prog.runSt σ (.cons s P) = .error t := by rw [Prog.runSt_cons, hs]; rfl

/-- A taken branch; `x` names the locals it drops. -/
theorem thn {c : Val ES Γ .bool} {T : Prog ES Γ Γ₁} {E : Prog ES Γ Γ₂} (x : Ext Γ Γ₁)
    (hc : c.evalT σ = .ok true) (h : Prog.runSt σ T = .ok σ₁) :
    Stmt.runSt σ (.ite c T E) = .ok (σ₁.drop x) := by
  rw [Stmt.runSt_ite, hc, Subsingleton.elim x T.ext]
  show (Prog.runSt σ T).map _ = _; rw [h]; rfl

theorem thnErr {c : Val ES Γ .bool} {T : Prog ES Γ Γ₁} {E : Prog ES Γ Γ₂}
    (hc : c.evalT σ = .ok true) (h : Prog.runSt σ T = .error t) :
    Stmt.runSt σ (.ite c T E) = .error t := by
  rw [Stmt.runSt_ite, hc]; show (Prog.runSt σ T).map _ = _; rw [h]; rfl

theorem els {c : Val ES Γ .bool} {T : Prog ES Γ Γ₁} {E : Prog ES Γ Γ₂} (x : Ext Γ Γ₂)
    (hc : c.evalT σ = .ok false) (h : Prog.runSt σ E = .ok σ₂) :
    Stmt.runSt σ (.ite c T E) = .ok (σ₂.drop x) := by
  rw [Stmt.runSt_ite, hc, Subsingleton.elim x E.ext]
  show (Prog.runSt σ E).map _ = _; rw [h]; rfl

theorem setLocal {p : PrimTy} {i : Idx Γ (.val p)} {e : Val ES Γ p} {v : p.Denote}
    (h : e.evalT σ = .ok v) : Stmt.runSt σ (.assignLocal i e) = .ok (σ.setLocal i v) := by
  rw [Stmt.runSt_assignLocal, h]; rfl

/-- `_indexes[k]` and `_values[k]` as locations. -/
abbrev IdxAt (hr : ES.rootType "_indexes" = some (.ref (.mapping .uint (.prim .uint))))
    (k : Val ES Γ .uint) : Loc ES Γ (.prim .uint) :=
  .index .map (.loc (.root (C := ES) "_indexes" hr)) k

theorem at_idx (hk : k.evalT σ = .ok w) : (IdxAt hr k).resolveT σ = .ok (idxR w) := by
  simp only [Loc.resolveT, SPath.resolveT, hk, ok_bind, CloseS.checkIndex_map_root, ref_idx]; rfl

theorem save {l : Loc ES Γ (.prim .uint)} {q : SRef ES (.prim .uint)} (hl : l.resolveT σ = .ok q)
    (he : e.evalT σ = .ok x) (h : σ.storage.save q (.prim x) = some s) :
    Stmt.runSt σ (.assign l (.val e)) = .ok (σ.withStorage s) := by
  show Except.map _ (TRun.assign l (.val e) σ) = _
  simp only [TRun.assign, Src.valueT, he, hl, pure_ok, ok_bind,
    show σ.storage.write q (.prim x) = some s by
      rw [Storage.write, SVal.isPrim]; exact (if_pos rfl).trans h]; rfl

theorem push {hp} (he : e.evalT σ = .ok x) (hs : size σ.storage + 1 < 2 ^ 256)
    (h : σ.storage.push valuesRef (fun _ => some (.prim x)) = some s) :
    Stmt.runSt σ (.push (E := .prim .uint) (.loc (.root (C := ES) "_values" hr'))
      (some (.val e)) hp) = .ok (σ.withStorage s) := by
  show Except.map _ (TRun.push (E := .prim .uint) _ (some (.val e)) σ) = _
  simp only [TRun.push, SPath.resolveT, Loc.resolveT, ok_bind, Src.valueT, he, full_eq,
    decide_eq_true hs, Bool.not_true, Bool.false_eq_true, if_false, Option.getD_some,
    pure_ok, SVal.strip_prim,
    show σ.storage.push (SRef.ofRoot "_values" hr') (fun _ => some (.prim x)) = some s from h]; rfl

theorem pushFull {hp} (he : e.evalT σ = .ok x) (hs : ¬ size σ.storage + 1 < 2 ^ 256) :
    Stmt.runSt σ (.push (E := .prim .uint) (.loc (.root (C := ES) "_values" hr'))
      (some (.val e)) hp) = .error .exhausted := by
  show Except.map _ (TRun.push (E := .prim .uint) _ (some (.val e)) σ) = _
  simp only [TRun.push, SPath.resolveT, Loc.resolveT, ok_bind, Src.valueT, he, full_eq,
    decide_eq_false hs, Bool.not_false, if_true]; rfl

theorem ev_idx (hk : k.evalT σ = .ok w) :
    (Val.read (IdxAt hr k)).evalT σ = .ok (idx σ.storage w) := by
  simp only [Val.evalT, at_idx hk, ok_bind, find_idx]; rfl

theorem ev_len {hp} : (Val.len (p := .uint) (E := .prim .uint)
    (.loc (.root (C := ES) "_values" hr')) hp).evalT σ =
      .ok (lenU (size σ.storage) (size_lt _)) := by
  simp only [Val.evalT, SPath.resolveT, Loc.resolveT, ok_bind, len_eq]; rfl

theorem ev_ne {h hq} {b : Bool} (hk : k.evalT σ = .ok w) (he : e.evalT σ = .ok x)
    (hb : (!decide (w.1 = x.1)) = b) : (Val.binop (q := .bool) .neB h hq k e).evalT σ = .ok b := by
  subst hb; simp only [Val.evalT, hk, he, ok_bind]; rfl

theorem ev_not {h hq} {c : Val ES Γ .bool} {b : Bool} (hc : c.evalT σ = .ok (!b)) :
    (Val.unop (q := .bool) .not h hq c).evalT σ = .ok b := by
  simp only [Val.evalT, hc, ok_bind]; cases b <;> rfl
end Run

section
open Run
variable (τ : State ES [.val .bool, .val .uint])

/-- The argument in the frame of a body: under the result. -/
abbrev arg : U := τ.env.2.1

/-- `contains` writes only its result. -/
theorem contains_run : Prog.runSt τ containsBody =
    .ok (τ.setLocal .here (!decide ((idx τ.storage (arg τ)).1 = 0))) :=
  cons (setLocal (ev_ne (ev_idx rfl) rfl rfl)) rfl

/-- `add` of a member writes only its result. -/
theorem add_old (h0 : (idx τ.storage (arg τ)).1 ≠ 0) :
    Prog.runSt τ addBody = .ok (τ.setLocal .here false) :=
  cons (els .refl (ev_not (ev_ne (ev_idx rfl) rfl (congrArg not (decide_eq_false h0))))
    (cons (setLocal rfl) rfl)) rfl

/-- `add` of a new element to a full array is out of gas. -/
theorem add_full (h0 : (idx τ.storage (arg τ)).1 = 0) (hs : ¬ size τ.storage + 1 < 2 ^ 256) :
    Prog.runSt τ addBody = .error .exhausted :=
  stop (thnErr (ev_not (ev_ne (ev_idx rfl) rfl (congrArg not (decide_eq_true h0))))
    (stop (pushFull rfl hs)))

/-- `add` of a new element appends it and stores the new length as its index. -/
theorem add_new (h0 : (idx τ.storage (arg τ)).1 = 0) (hs : size τ.storage + 1 < 2 ^ 256) :
    ∃ s : Sto, Prog.runSt τ addBody = .ok ((τ.withStorage s).setLocal .here true) ∧
    (∀ u, (idx s u).1 = if u = arg τ then (size τ.storage : Int) + 1 else (idx τ.storage u).1) ∧
    (∀ k : U, val s k = if k.1 = size τ.storage then arg τ else val τ.storage k) ∧
    size s = size τ.storage + 1 := by
  obtain ⟨s1, h1, i1, v1, z1⟩ := push_values τ.storage (arg τ) hs
  obtain ⟨s2, h2, i2, v2, z2⟩ := save_idx s1 (arg τ) (lenU (size s1) (size_lt s1))
  refine ⟨s2, cons (thn .refl (ev_not (ev_ne (ev_idx rfl) rfl (congrArg not (decide_eq_true h0))))
    (cons (push rfl hs h1) (cons (save (at_idx rfl) ev_len h2) (cons (setLocal rfl) rfl)))) rfl,
    fun u => ?_, fun k => (v2 k).trans (v1 k), z2.trans z1⟩
  rw [i2, ← i1]; split
  · show ((size s1 : Nat) : Int) = _; rw [z1]; rfl
  · rfl
end

/-! ## The representation invariant -/

set_option hygiene false in
/-- `∀ j < _values.length. _indexes[_values[j]] == j + 1` and `∀ w. _indexes[w] != 0 →
_indexes[w] <= _values.length && _values[_indexes[w] - 1] == w`, read in the storage `s` over the
locals `ls`: the invariant the port's `add` and `remove` declare. -/
local macro "rep![" ls:cdl_local,* "]{" s:dl_term "}" : term => `(cdlIn![$ls,*]{
  (∀ uint j; (j < find($s, _values.length) →
    find($s, _indexes[find($s, _values[j])]) = j + 1)) ∧
  (∀ uint w; (¬ find($s, _indexes[w]) = 0 →
    find($s, _indexes[w]) <= find($s, _values.length) ∧
      find($s, _values[find($s, _indexes[w]) - 1]) = w)) })

/-- What the invariant says of a storage: `_indexes` is the 1-based inverse of `_values`. -/
def RepInv (st : Sto) : Prop :=
  (∀ j : U, j.1 < size st → (idx st (val st j)).1 = j.1 + 1) ∧
  ∀ w : U, (idx st w).1 ≠ 0 →
    (idx st w).1 ≤ size st ∧ ∀ j : U, j.1 + 1 = (idx st w).1 → val st j = w

theorem word_idx (st : Sto) (h) (w : U) :
    st.obs.word (ObsLoc.app (.ref (SRef.ofRoot "_indexes" h)) (Path.index .map w)) = idx st w :=
  congrArg (st.obs.word <| SLoc.ref ·) (ref_idx h w)
theorem word_val (st : Sto) (h) (w : U) :
    st.obs.word (ObsLoc.app (.ref (SRef.ofRoot "_values" h)) (Path.index (.arr .dyn) w)) =
      val st w := congrArg (st.obs.word <| SLoc.ref ·) (ref_val h w)
theorem len_values (st : Sto) (h) :
    st.obs.len (E := .prim .uint) (.ref (SRef.ofRoot "_values" h)) = size st := rfl
theorem lenW_size (st : Sto) : lenW (size st) = some (lenU (size st) (size_lt st)) := dif_pos _
theorem glob_st {Γ : Ctx} (σ : State ES Γ) : σ.glob.storage = σ.storage := rfl

theorem lt_some (x y : U) (h) : binopT .lt h x (some y) = some (true : Bool) ↔ x.1 < y.1 :=
  (Option.some.injEq ..).to_iff.trans decide_eq_true_iff
theorem le_some (x y : U) (h) : binopT .le h x (some y) = some (true : Bool) ↔ x.1 ≤ y.1 :=
  (Option.some.injEq ..).to_iff.trans decide_eq_true_iff
theorem eq_zero (x : U) (h) : some x = some (PrimTy.uint.ofLit 0 h) ↔ x.1 = 0 :=
  (Option.some.injEq ..).to_iff.trans Subtype.ext_iff
theorem ofInt_iff (x : U) (n : Int) : some x = PrimTy.uint.ofInt? n ↔ x.1 = n := by
  refine ⟨fun h => ?_, fun h => h ▸ (Decide.uint_ofInt?_ival x).symm⟩
  have h : some x = if h : PrimTy.uint.inRange n = true then some ⟨n, h⟩ else none := h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · cases h
theorem eq_succ (x y : U) (h h') :
    some x = binopT .add h y (some (PrimTy.uint.ofLit 1 h')) ↔ x.1 = y.1 + 1 :=
  ofInt_iff x (y.1 + 1)
theorem at_pred (st : Sto) (y w : U) (h h') (hy : y.1 ≠ 0) :
    some (val st ((binopT .sub h y (some (PrimTy.uint.ofLit 1 h'))).getD PrimTy.uint.dflt)) =
      some w ↔ ∀ j : U, j.1 + 1 = y.1 → val st j = w := by
  have := uint_bounds y
  obtain ⟨c, hc, e⟩ := sub_some y u1 h (by show 1 ≤ _; omega)
  replace e : c.1 = y.1 - 1 := e
  rw [show binopT .sub h y (some (PrimTy.uint.ofLit 1 h')) = some c from hc, Option.getD_some,
    Option.some.injEq]
  exact ⟨fun a j hj => (Subtype.ext (by omega) : c = j) ▸ a, fun a => a c (by omega)⟩
theorem len_succ (a c : Sto) (h h') : lenW (size a) = (lenW (size c)).bind
    (fun x => binopT .add h x (some (PrimTy.uint.ofLit 1 h'))) ↔ size a = size c + 1 := by
  rw [lenW_size, lenW_size, Option.bind_some]
  exact (eq_succ ..).trans ⟨fun e => Int.ofNat.inj e, fun e => congrArg Int.ofNat e⟩

/-- Reads a formula over the two fields as a statement about `idx`, `val` and `size`. -/
local macro "eval_fml" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [holds, Tm.denote, Op2.denote, Op0.denote, State.push, TEnv.get, glob_st,
    Option.bind_some, Option.getD_some, word_idx, word_val, len_values, lenW_size, eq_zero,
    eq_succ, $ls,*])

theorem rep_iff (st : Sto) (h h' h1 h2) :
    ((∀ j : U, binopT .lt h1 j (some (lenU (size st) (size_lt st))) = some (true : Bool) →
      (idx st (val st j)).1 = j.1 + 1) ∧ ∀ w : U, ¬ (idx st w).1 = 0 →
        binopT .le h2 (idx st w) (some (lenU (size st) (size_lt st))) = some (true : Bool) ∧
      some (val st ((binopT .sub h (idx st w) (some (PrimTy.uint.ofLit 1 h'))).getD
        PrimTy.uint.dflt)) = some w) ↔ RepInv st :=
  and_congr (forall_congr' fun _ => imp_congr (lt_some ..) Iff.rfl)
    (forall_congr' fun w => forall_congr' fun hw =>
      and_congr (le_some ..) (at_pred st _ w h h' hw))

theorem holds_rep (σ : State ES []) : holds σ rep![]{storage} ↔ RepInv σ.storage := by
  eval_fml []; exact rep_iff ..

theorem init_size : size (Storage.init ES) = 0 := by
  rw [size, Storage.obs_len_ref, SVal.obs_len]
  rcases Decide.Storage.findM_init valuesRef with h | h <;> rw [h] <;> rfl
/-- **The initial storage** meets the invariant. -/
theorem init_rep (σ : State ES []) (h : σ.storage = Storage.init ES) :
    holds σ rep![]{storage} := by
  refine (holds_rep σ).2 (h ▸ ⟨fun j hj => ?_, fun w hw => absurd ?_ hw⟩)
  · have := uint_bounds j; have := init_size; omega
  · rw [idx, Storage.obs_word_ref, SVal.obs_word]
    rcases Decide.Storage.findM_init (idxR w) with h | h <;> rw [h] <;> rfl

/-! ## `contains` and `add` -/

/-- The locals of a postcondition: the result, the snapshots, the argument. -/
abbrev Post : Ctx := [.val .bool, .oldNet, .old, .val .uint]
/-- A state a body ends in, read as its postcondition reads it. -/
abbrev post (v : U) (n : Ledger) (s : Sto) (σ : State ES []) (t : Sto) (r : Bool) :
    State ES Post := { σ with storage := t, env := (r, n, s, v, ()) }

/-- The invariant before the call and after it. -/
def repOld : Fml ES Post := rep![uint se1, old, oldNet, bool r]{old}
def repNew : Fml ES Post := rep![uint se1, old, oldNet, bool r]{storage}

section
variable {s t : Sto} {σ : State ES []} {v : U} {n : Ledger} {b : Bool}
theorem holds_repOld : holds (post v n s σ t b) repOld ↔ RepInv s := by
  eval_fml [repOld]; exact rep_iff ..
theorem holds_repNew : holds (post v n s σ t b) repNew ↔ RepInv t := by
  eval_fml [repNew]; exact rep_iff ..

theorem after {ps Γf : Ctx} {P : Prog ES ps Γf} {τ : State ES ps} {σ₁ : State ES Γf} {ρ : Ctx}
    {m : Modality} {p : State ES ρ → Prop} {y : Ext ρ Γf} (x : Ext ρ Γf)
    (h : Prog.runSt τ P = .ok σ₁) (hp : p (σ₁.drop x)) :
    m.afterRunTR p ((Prog.run τ P).map fun o => o.st.drop y) := by
  obtain ⟨o, hr, rfl⟩ := tmap_ok_inv h
  rw [Subsingleton.elim y x, hr]; exact ⟨hp, nofun⟩
theorem halts {ps Γf : Ctx} {P : Prog ES ps Γf} {τ : State ES ps} {e : THalt}
    (h : Prog.runSt τ P = .error e) : Prog.run τ P = .error e := by
  unfold Prog.runSt at h
  cases hr : Prog.run τ P with
  | error e => rw [hr] at h; cases h; rfl
  | ok o => rw [hr] at h; cases h

/-- `ensures \result == (_indexes[value] != 0)`, the storage unchanged (so the
invariant is kept). -/
theorem contains_total : TotalSpec (call_part% 1 containsCall) containsBody
    cdlIn![uint se1]{ true }
    cdlIn![uint se1, old, oldNet, bool r]{
      (r = true ↔ ¬ find(storage, _indexes[se1]) = 0) ∧ (‹repOld› → ‹repNew›) }
    cdlIn![uint se1, old, oldNet, bool r]{
      find(storage, _values.length) = find(old, _values.length) ∧
      (∀ uint w; find(storage, _indexes[w]) = find(old, _indexes[w])) ∧
      (∀ uint j; find(storage, _values[j]) = find(old, _values[j])) } := by
  refine ⟨fun σ _ => after .refl (contains_run _) ?_, fun σ h => absurd trivial h⟩
  show holds (post σ.env.1 σ.net σ.storage (σ.withEnv ()) σ.storage
    (!decide ((idx σ.storage σ.env.1).1 = 0))) _
  refine ⟨⟨?_, fun h => holds_repNew.2 (holds_repOld.1 h)⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  eval_fml []
  by_cases h : (idx σ.storage σ.env.1).1 = 0
  · rw [decide_eq_true h]; exact ⟨fun e => (nomatch e), fun e => absurd h e⟩
  · rw [decide_eq_false h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- `ensures \result == (\old(_indexes[value]) == 0) && _indexes[value] != 0`, the length grown by
one exactly at `true`; under the invariant before the call, the invariant after it and
`_values[_indexes[value] - 1] == value`. -/
def addEns : Fml ES Post := cdlIn![uint se1, old, oldNet, bool r]{
  (r = true ↔ find(old, _indexes[se1]) = 0) ∧ ¬ find(storage, _indexes[se1]) = 0 ∧
  (r = true → find(storage, _values.length) = find(old, _values.length) + 1) ∧
  (r = false → find(storage, _values.length) = find(old, _values.length)) ∧
  (‹repOld› → ‹repNew› ∧ find(storage, _values[find(storage, _indexes[se1]) - 1]) = se1) }
/-- The other indices and the old elements stay. -/
def addFrame : Fml ES Post := cdlIn![uint se1, old, oldNet, bool r]{
  (∀ uint w; (¬ w = se1 → find(storage, _indexes[w]) = find(old, _indexes[w]))) ∧
  (∀ uint j; (j < find(old, _values.length) →
    find(storage, _values[j]) = find(old, _values[j]))) }

/-- What `add(v)` from `s` to `t` with the result `b` does. -/
structure AddRel (s t : Sto) (v : U) (b : Bool) : Prop where
  fresh : b = true ↔ (idx s v).1 = 0
  mem : (idx t v).1 ≠ 0
  grown : b = true → size t = size s + 1
  same : b = false → size t = size s
  rep : RepInv s → RepInv t ∧ ∀ j : U, j.1 + 1 = (idx t v).1 → val t j = v
  others : ∀ w, w ≠ v → idx t w = idx s w
  elems : ∀ j : U, j.1 < size s → val t j = val s j

theorem AddRel.holds (h : AddRel s t v b) : holds (post v n s σ t b) (.and addEns addFrame) := by
  refine ⟨⟨?_, ?_, fun e => (len_succ ..).2 (h.grown (Option.some.inj e)),
    fun e => congrArg lenW (h.same (Option.some.inj e)),
    fun hr => ⟨holds_repNew.2 (h.rep (holds_repOld.1 hr)).1, ?_⟩⟩, ?_, ?_⟩ <;> eval_fml []
  · exact ⟨fun e => h.fresh.1 (Option.some.inj e), fun e => congrArg some (h.fresh.2 e)⟩
  · exact h.mem
  · exact (at_pred _ _ _ _ _ h.mem).2 (h.rep (holds_repOld.1 hr)).2
  · exact fun w hw => congrArg some (h.others w fun e => hw (congrArg some e))
  · exact fun j hj => congrArg some (h.elems j ((lt_some ..).1 hj))

/-- A fresh `v` appended keeps the invariant. -/
theorem rep_add (h : RepInv s) (h0 : (idx s v).1 = 0)
    (hi : ∀ u, (idx t u).1 = if u = v then (size s : Int) + 1 else (idx s u).1)
    (hv : ∀ k : U, val t k = if k.1 = size s then v else val s k) (hz : size t = size s + 1) :
    RepInv t := by
  refine ⟨fun j hj => ?_, fun w hw => ?_⟩
  · rw [hv]
    split
    · next e => rw [hi, if_pos rfl, e]
    · next e =>
      have a := h.1 j (by omega)
      have := uint_bounds j
      rw [hi, if_neg (fun e => by rw [e] at a; omega), a]
  · rw [hi] at hw ⊢
    split at hw
    · next e => rw [if_pos e]; exact ⟨by omega, fun j hj => by rw [hv, if_pos (by omega), e]⟩
    · next e =>
      rw [if_neg e]
      have a := h.2 w hw
      exact ⟨by omega, fun j hj => by rw [hv, if_neg (by omega), a.2 j hj]⟩
end

/-- `add` returns, or is out of gas at `2^256 - 1` elements. -/
theorem add_ends (τ : State ES [.val .bool, .val .uint]) :
    (∃ t b, Prog.runSt τ addBody = .ok ((τ.withStorage t).setLocal .here b) ∧
      AddRel τ.storage t (arg τ) b) ∨ Prog.runSt τ addBody = .error .exhausted := by
  by_cases h0 : (idx τ.storage (arg τ)).1 = 0
  · by_cases hs : size τ.storage + 1 < 2 ^ 256
    · obtain ⟨t, hr, hi, hv, hz⟩ := add_new τ h0 hs
      have hiv : (idx t (arg τ)).1 = size τ.storage + 1 := (hi _).trans (if_pos rfl)
      exact .inl ⟨t, true, hr, ⟨fun _ => h0, fun _ => rfl⟩, by omega, fun _ => hz, nofun,
        fun h => ⟨rep_add h h0 hi hv hz, fun j hj => (hv j).trans (if_pos (by omega))⟩,
        fun w hw => Subtype.ext ((hi w).trans (if_neg hw)),
        fun j hj => (hv j).trans (if_neg (Int.ne_of_lt hj))⟩
    · exact .inr (add_full τ h0 hs)
  · exact .inl ⟨τ.storage, false, add_old τ h0, ⟨nofun, fun e => absurd e h0⟩, h0, nofun,
      fun _ => rfl, fun h => ⟨h, (h.2 _ h0).2⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **`add` never reverts**: `requires true`.  At `2^256 - 1` elements the push is out of gas, which
the diamond accepts (decision 15) and which is no revert. -/
theorem add_total :
    TotalSpec (call_part% 1 addCall) addBody cdlIn![uint se1]{ true } addEns addFrame := by
  refine ⟨fun σ _ => ?_, fun σ h => absurd trivial h⟩
  rcases add_ends ((call_part% 1 addCall).enterT σ).st with ⟨t, b, hr, h⟩ | hr
  · exact after .refl hr (h.holds (n := σ.net) (σ := σ.withEnv ()))
  · rw [halts hr]; exact ⟨rfl, nofun⟩

-- These specifications rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``init_rep, ``contains_total, ``add_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.EnumerableSet
