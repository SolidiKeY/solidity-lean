import Solidity.Calculus.TotalRecursion.Goal
import Solidity.Calculus.TotalRecursion.Frames
import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Recursive binary search over a storage array, measured by the interval
-/

namespace Solidity.Examples.TotalRecursion.BinarySearch

open Solidity.TotalRecursion
open scoped Scoped

def Search : Contract := contract!{
  uint[] xs;
  function find(uint key, uint lo, uint hi) returns (uint r) {
    if (lo == hi) { return xs.length; }
    uint mid = lo + (hi - lo) / 2;
    uint v = xs[mid];
    if (v == key) { return mid; }
    if (v < key) { return find(key, mid + 1, hi); }
    return find(key, lo, mid);
  }
}

local instance : InContract := ⟨Search⟩

def findCall := sol{ uint z = find(1, 0, 2); }

abbrev FindPs : Ctx := [.val .uint, .val .uint, .val .uint]

/-- `hi - lo`, over the parameters `key`, `lo`, `hi`. -/
def interval : Val Search FindPs .uint :=
  .binop .sub rfl rfl (.simple (.local .here)) (.simple (.local (.there .here)))

def Find : RecGroup Search Unit 1 where
  ps _ := FindPs
  rs _ := [.val .uint]
  body _ := rec_frame% findCall "find" ["find" ↦ ()]
  requires _ := cdlIn![uint key, uint lo, uint hi]{ (lo <= hi ∧ hi <= xs.length) ∧ hi <= 1000 }
  ensures _ := cdlIn![uint key, uint lo, uint hi, old, oldNet, uint r]{
    (r = xs.length ∨ ((lo <= r ∧ r < hi) ∧ xs[r] = key)) ∧
    ((∀ uint i; ∀ uint j; (i < j ∧ j < xs.length) → xs[i] <= xs[j]) → r = xs.length →
      (∀ uint j; (lo <= j ∧ j < hi) → ¬ (xs[j] = key))) }
  measure _ := .cons interval .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-! ## The array, read off the storage -/

abbrev Word : Type := PrimTy.uint.Denote

theorem xs_root : Search.rootType "xs" = some (.ref (.array (.prim .uint))) := rfl

def xsRef : SRef Search (.ref (.array (.prim .uint))) := .ofRoot "xs" xs_root

/-- `xs.length` and `xs[i]`, as a formula reads them. -/
def lenT (st : Storage Search) : Option Word := lenW (st.obs.len (.ref xsRef))
def item (st : Storage Search) (i : Word) : Word :=
  st.obs.word (ObsLoc.app (SLoc.ref xsRef) (Path.index (.arr .dyn) i))

theorem xs_view (st : Storage Search) : ∃ (n : Nat) (e : SVec (.prim .uint) n)
    (sh : SList (.prim .uint)) (h : n < 2 ^ 256), st.find xsRef = some (.array e sh h) := by
  cases h : st.get xs_root with
  | array e sh hn => exact ⟨_, e, sh, hn, congrArg some h⟩

/-- `xs.length`. -/
def size (st : Storage Search) : Word := (st.len xsRef).getD ⟨0, rfl⟩

theorem len_eq (st : Storage Search) : st.len xsRef = some (size st) := by
  obtain ⟨n, e, sh, h, hv⟩ := xs_view st
  simp only [size, Storage.len, hv]; rfl

theorem lenT_eq (st : Storage Search) : lenT st = some (size st) :=
  Tm.denote_eval ((State.init Search).withStorage st)
    (.app2 .len (.app0 .storage) (.app0 (.root "xs" xs_root))) _ (len_eq st)

/-- **A read in bounds returns**, the element. -/
theorem read_item {Γ : Ctx} (σ : State Search Γ) (t : Tm Search Γ (.val .uint)) {i : Word}
    (ht : t.eval σ = some i) (h : i.1 < (size σ.storage).1) :
    (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) (.app0 (.root "xs" xs_root)) t)).eval σ =
      some (item σ.storage i) := by
  have hi := PrimTy.uint_nonneg i
  have hd : t.denote σ = some i := Tm.denote_eval σ t _ ht
  obtain ⟨v, hv⟩ : ∃ v, (Tm.app2 .find (.app0 .storage)
      (.app2 (.at (.arr .dyn)) (.app0 (.root "xs" xs_root)) t)).eval σ = some v := by
    obtain ⟨n, e, sh, hn, he⟩ := xs_view σ.storage
    have hl : (n : Int) = (size σ.storage).1 := by
      have := len_eq σ.storage
      simp only [Storage.len, he] at this
      exact congrArg Subtype.val (Option.some.inj this)
    have hlt : i.1.toNat < n := by omega
    have hg : i.1.toNat < (e.toList ++ sh.toList).length := by
      rw [List.length_append, SVec.length_toList]; omega
    have hf : σ.storage.find (xsRef.index (.arr .dyn) i) =
        some (e.toList ++ sh.toList)[i.1.toNat] := by
      have he' : σ.storage.get xs_root = .array e sh hn := Option.some.inj he
      rw [SRef.index, Path.index_dyn]
      simp only [Storage.find, SRef.append, SVal.find_eq_findM, SVal.findM_append]
      show ((σ.storage.get xs_root).findM .nil).bind _ = _
      rw [he']
      simp only [SVal.findM, Option.bind_some, List.getElem?_eq_getElem hg]
    have hc : σ.storage.atT (.arr .dyn) xsRef i = some (xsRef.index (.arr .dyn) i) := by
      rw [CloseS.atT_bind, Storage.checkIndex, he]
      show Option.bind (if i.1.toNat < n then some () else none) _ = _
      rw [if_pos hlt]; rfl
    have ha : (Tm.app2 (.at (.arr .dyn)) (.app0 (.root "xs" xs_root)) t).eval σ =
        some (xsRef.index (.arr .dyn) i) := by
      rw [CloseS.eval_at, ht]; exact hc
    exact ⟨((e.toList ++ sh.toList)[i.1.toNat]).view, by
      rw [Tm.eval_app2, ha]
      show (σ.storage.find _).bind _ = _
      rw [hf]; rfl⟩
  have := Tm.denote_eval σ _ _ hv
  rw [hv]
  rw [CloseS.denote_find, CloseS.denote_at, hd] at this
  exact this.symm

/-! ## Updates, applied one at a time -/

section Peel

variable {Γ Δ : Ctx} {σ : State Search Γ} {m : Modality}

theorem upd_lands {U : Upd Search Γ Δ} {g : GlobT Search σ.H} {τ : State Search Δ} {φ : Fml Search Δ}
    (hl : U.Lands σ g τ) (h : holds τ φ) : holds σ (.upd m U φ) := by
  show U.afterT m σ _
  unfold Upd.afterT
  rw [hl.1]
  exact fun σ' hl' => (Upd.Lands.eq hl hl') ▸ h

theorem set_val {i : Idx Γ (.val .uint)} {t : Tm Search Γ (.val .uint)} {φ : Fml Search Γ} {v : Word}
    (hv : t.eval σ = some v) (h : holds (σ.setLocal i v) φ) :
    holds σ (.upd m (.snoc .nil (.local i (.val t))) φ) :=
  upd_lands (Upd.lands_snoc_local (Upd.lands_nil σ) i (r := .val t) (v := v) hv) h

theorem set_bool {i : Idx Γ (.val .bool)} {t : Tm Search Γ (.val .bool)} {φ : Fml Search Γ} {v : Bool}
    (hv : t.eval σ = some v) (h : holds (σ.setLocal i v) φ) :
    holds σ (.upd m (.snoc .nil (.local i (.val t))) φ) :=
  upd_lands (Upd.lands_snoc_local (Upd.lands_nil σ) i (r := .val t) (v := v) hv) h

theorem decl_val {x : Var} {t : Tm Search Γ (.val .uint)} {φ : Fml Search (.val .uint :: Γ)} {v : Word}
    (hv : t.eval σ = some v) (h : holds (σ.push (t := .val .uint) v) φ) :
    holds σ (.upd m (.decl .nil x (.val t)) φ) :=
  upd_lands (Upd.lands_decl (Upd.lands_nil σ) x (r := .val t) (v := v) hv) h

theorem pop_ {e : Ext Δ Γ} {φ : Fml Search Δ} (h : holds (σ.drop e) φ) :
    holds σ (.upd m (.pop .nil e) φ) :=
  upd_lands (Upd.lands_pop_nil e σ) h

theorem drop_ {e : Thin Δ Γ} {φ : Fml Search Δ} (h : holds (σ.thin e) φ) :
    holds σ (.upd m (.drop .nil e) φ) :=
  upd_lands (Upd.lands_drop_nil e σ) h

theorem snap_ {φ : Fml Search (Olds ++ Γ)} (h : holds σ.snap φ) : holds σ (.upd m snapOld φ) :=
  upd_lands (g := σ.globG) ⟨rfl, rfl, fun i => by
    cases i with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => rfl⟩ h

/-- The state written out, so that later reads stay cheap. -/
theorem at_ {τ : State Search Γ} {φ : Fml Search Γ} (e : σ = τ) (h : holds τ φ) : holds σ φ :=
  e ▸ h

end Peel

/-- The parameters and the snapshots, under everything a leaf declares. -/
abbrev entry (σ : State Search []) (key lo hi : Word) : State Search (Olds ++ FindPs) :=
  State.snap (((σ.push (t := .val .uint) key).push (t := .val .uint) lo).push (t := .val .uint) hi)

theorem uint_some {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 256) :
    ∃ v : Word, v.1 = n ∧ PrimTy.uint.ofInt? n = some v :=
  have h : PrimTy.uint.inRange n = true := by simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  ⟨⟨n, h⟩, rfl, by simp only [PrimTy.ofInt?, h, dite_true]⟩

/-- The midpoint of an interval that is not empty: computed without overflow,
and in the interval. -/
theorem mid_some (lo hi : Word) (h : lo.1 < hi.1) : ∃ w half mid next : Word,
    PrimTy.uint.ofInt? (hi.1 - lo.1) = some w ∧
    (BinOp.arithInt .div w.1 2).bind PrimTy.uint.ofInt? = some half ∧
    PrimTy.uint.ofInt? (lo.1 + half.1) = some mid ∧
    PrimTy.uint.ofInt? (mid.1 + 1) = some next ∧
    w.1 = hi.1 - lo.1 ∧ lo.1 ≤ mid.1 ∧ mid.1 < hi.1 ∧ next.1 = mid.1 + 1 := by
  have h0 := PrimTy.uint_nonneg lo
  have h1 := (uint_bounds hi).2
  obtain ⟨w, hw, ew⟩ := uint_some (n := hi.1 - lo.1) (by omega) (by omega)
  obtain ⟨half, hh, eh⟩ := uint_some (n := w.1 / 2) (by omega) (by omega)
  obtain ⟨mid, hm, em⟩ := uint_some (n := lo.1 + half.1) (by omega) (by omega)
  obtain ⟨next, hn, en⟩ := uint_some (n := mid.1 + 1) (by omega) (by omega)
  refine ⟨w, half, mid, next, ew, ?_, em, en, hw, by omega, by omega, hn⟩
  rw [← eh, ← Int.tdiv_eq_ediv_of_nonneg (by omega)]
  rfl

/-! ## The contract, as a proposition -/

theorem dec {p : Prop} [Decidable p] : some (decide p) = some true ↔ p := by
  rw [Option.some.injEq, decide_eq_true_iff]

/-- `requires`, as `holds` reads it. -/
def ReqT (st : Storage Search) (lo hi : Word) : Prop :=
  (some (decide (lo.1 ≤ hi.1)) = some true ∧ binopT .le rfl hi (lenT st) = some true) ∧
    some (decide (hi.1 ≤ 1000)) = some true

theorem req_iff {st : Storage Search} {lo hi : Word} :
    ReqT st lo hi ↔ (lo.1 ≤ hi.1 ∧ hi.1 ≤ (size st).1) ∧ hi.1 ≤ 1000 := by
  unfold ReqT
  rw [lenT_eq]
  exact and_congr (and_congr dec dec) dec

/-- The result `r` is `xs.length`, or an index of the interval that holds the key. -/
def Hit (st : Storage Search) (key lo hi r : Word) : Prop :=
  r = size st ∨ (lo.1 ≤ r.1 ∧ r.1 < hi.1) ∧ item st r = key

/-- The whole array is sorted. -/
def Sorted (st : Storage Search) : Prop :=
  ∀ i j : Word, i.1 < j.1 ∧ j.1 < (size st).1 → (item st i).1 ≤ (item st j).1

/-- The key is nowhere in the interval. -/
def Absent (st : Storage Search) (key lo hi : Word) : Prop :=
  ∀ j : Word, lo.1 ≤ j.1 ∧ j.1 < hi.1 → item st j ≠ key

/-- The two conjuncts of `ensures`, as `holds` reads them. -/
def HitT (st : Storage Search) (key lo hi r : Word) : Prop :=
  ¬ (¬ some r = lenT st ∧ ¬ ((some (decide (lo.1 ≤ r.1)) = some true ∧
    some (decide (r.1 < hi.1)) = some true) ∧ some (item st r) = some key))
def MissT (st : Storage Search) (key lo hi r : Word) : Prop :=
  (∀ i j : Word, some (decide (i.1 < j.1)) = some true ∧ binopT .lt rfl j (lenT st) = some true →
    some (decide ((item st i).1 ≤ (item st j).1)) = some true) → some r = lenT st →
  ∀ j : Word, some (decide (lo.1 ≤ j.1)) = some true ∧ some (decide (j.1 < hi.1)) = some true →
    ¬ some (item st j) = some key

theorem hit_iff {st : Storage Search} {key lo hi r : Word} :
    HitT st key lo hi r ↔ Hit st key lo hi r := by
  unfold HitT Hit
  rw [lenT_eq, dec, dec, Option.some.injEq, Option.some.injEq, ← not_or, Classical.not_not]

theorem miss_iff {st : Storage Search} {key lo hi r : Word} :
    MissT st key lo hi r ↔ (Sorted st → r = size st → Absent st key lo hi) := by
  unfold MissT Sorted Absent
  rw [lenT_eq]
  refine imp_congr (forall_congr' fun i => forall_congr' fun j =>
    imp_congr (and_congr dec dec) dec) (imp_congr (by rw [Option.some.injEq])
    (forall_congr' fun j => imp_congr (and_congr dec dec) (by rw [Option.some.injEq])))

/-- What the recursive call's `requires` and smaller measure ask, as `holds` reads them. -/
theorem pre_intro {st : Storage Search} {lo hi r : Word}
    (h : (lo.1 ≤ hi.1 ∧ hi.1 ≤ (size st).1) ∧ hi.1 ≤ 1000) (hm : hi.1 - lo.1 < r.1) :
    ReqT st lo hi ∧ ((PrimTy.uint.ofInt? (hi.1 - lo.1)).bind
      fun x => some (decide (x.1 < r.1))) = some true := by
  have h0 := PrimTy.uint_nonneg lo
  obtain ⟨w, hw, e⟩ := uint_some (n := hi.1 - lo.1) (by omega) (by omega)
  refine ⟨req_iff.2 h, ?_⟩
  rw [e]
  exact dec.2 (by omega)

section Halves

variable {st : Storage Search} {key lo hi mid next r : Word}

theorem hit_right (hl : lo.1 ≤ next.1) (h : Hit st key next hi r) : Hit st key lo hi r :=
  h.imp_right fun h => ⟨⟨Int.le_trans hl h.1.1, h.1.2⟩, h.2⟩

theorem hit_left (hm : mid.1 ≤ hi.1) (h : Hit st key lo mid r) : Hit st key lo hi r :=
  h.imp_right fun h => ⟨⟨h.1.1, Int.lt_of_lt_of_le h.1.2 hm⟩, h.2⟩

/-- Sorted, and smaller than the key at `mid`: the key is not up to `mid`. -/
theorem absent_right (hs : Sorted st) (hm : mid.1 < (size st).1) (hn : next.1 = mid.1 + 1)
    (hc : (item st mid).1 < key.1) (h : Absent st key next hi) : Absent st key lo hi := by
  intro j hj he
  by_cases hjn : next.1 ≤ j.1
  · exact h j ⟨hjn, hj.2⟩ he
  · rw [← he] at hc
    by_cases hjm : j.1 = mid.1
    · rw [Subtype.ext hjm] at hc; omega
    · have := hs j mid ⟨by omega, hm⟩; omega

/-- Sorted, and larger than the key at `mid`: the key is not from `mid` on. -/
theorem absent_left (hs : Sorted st) (hh : hi.1 ≤ (size st).1)
    (hc : key.1 < (item st mid).1) (h : Absent st key lo mid) : Absent st key lo hi := by
  intro j hj he
  by_cases hjn : j.1 < mid.1
  · exact h j ⟨hj.1, hjn⟩ he
  · rw [← he] at hc
    by_cases hjm : j.1 = mid.1
    · rw [Subtype.ext hjm] at hc; omega
    · have := hs mid j ⟨by omega, by omega⟩; omega

end Halves

/-! ## The frame -/

/-- The frame's symbolic execution, its eight leaves handed back. -/
def findLeaves (d : Unit → Nat) (t : (j : Unit) → Unit → Find.Body j) (r : LoopLex.UIntTuple 1)
    (ih : RecContract .view (t () ()) (.and (Find.requires ()) (below (Find.measure ()) r))
      (Find.ensures ()) .diamond) :
    (EmptyHit : Prop) ×' (EmptyMiss : Prop) ×' (KeyHit : Prop) ×' (KeyMiss : Prop) ×'
      (RightPre : Prop) ×' (RightPost : Prop) ×' (LeftPre : Prop) ×' (LeftPost : Prop) ×'
      (EmptyHit → EmptyMiss → KeyHit → KeyMiss → RightPre → RightPost → LeftPre → LeftPost →
    FunContract (Γ := []) (.val .uint (.user "r") none) (Find.body () d t)
      (.and (Find.requires ()) (equals (Find.measure ()) r)) (Find.ensures ()) .diamond) := by
  iterate 8 apply PSigma.mk
  intro emptyHit emptyMiss keyHit keyMiss rightPre rightPost leftPre leftPost
  dsimp only [Find, below, equals, interval, Val.lower] at ih ⊢
  apply FunContract.ofValidCtx [.user "hi", .user "lo", .user "key"]
  at_literals sol_symex_rec
  case h₁.h₁ => exact emptyHit
  case h₁.h₂ => exact emptyMiss
  case h₂.h₁.h₁ => exact keyHit
  case h₂.h₁.h₂ => exact keyMiss
  case h₂.h₂.h₁ =>
    rec_contract ih
    case pre => at_literals sol_symex; exact rightPre
    case post => at_literals sol_symex; exact rightPost
  case h₂.h₂.h₂ =>
    rec_contract ih
    case pre => at_literals sol_symex; exact leftPre
    case post => at_literals sol_symex; exact leftPost

variable (d : Unit → Nat) (t : (j : Unit) → Unit → Find.Body j) (r : LoopLex.UIntTuple 1)
    (ih : RecContract .view (t () ()) (.and (Find.requires ()) (below (Find.measure ()) r))
      (Find.ensures ()) .diamond)

set_option hygiene false in
/-- The empty interval's path: `return xs.length;`. -/
macro "empty_path" : tactic => `(tactic| (
  show Fml.Valid _
  intro σ key lo hi hreq
  refine snap_ (decl_val rfl ?_)
  intro b0
  refine set_bool rfl fun hb => ?_
  replace hb : lo.1 = hi.1 := dec.1 hb
  refine set_val (v := size σ.storage) (len_eq _) ?_
  iterate 4 refine pop_ ?_))

theorem find_emptyHit : (findLeaves d t r ih).1 := by
  empty_path
  exact hit_iff.2 (.inl rfl)

theorem find_emptyMiss : (findLeaves d t r ih).2.1 := by
  empty_path
  exact miss_iff.2 fun _ _ j hj => absurd hj (by omega)

set_option hygiene false in
/-- The path to the first comparison: the midpoint is in the interval, so in
bounds, and its element is read. -/
macro "mid_path" : tactic => `(tactic| (
  show Fml.Valid _
  intro σ key lo hi hreq
  obtain ⟨⟨hle, hlen⟩, hmax⟩ := (req_iff (st := σ.storage) (lo := lo) (hi := hi)).1 hreq.1
  refine snap_ (decl_val rfl ?_)
  intro b0
  refine set_bool rfl fun hb => ?_
  replace hb : ¬ lo.1 = hi.1 := of_decide_eq_false (Option.some.inj hb)
  obtain ⟨w, half, mid, next, ew, eh, em, en, hw, hlo, hhi, hn⟩ := mid_some lo hi (by omega)
  intro _ _ _
  refine set_val ew (set_val eh (pop_ (set_val em (pop_ ?_))))
  refine at_ (τ := (((entry σ key lo hi).push (t := .val .uint) ⟨0, rfl⟩).push (t := .val .bool)
    (decide (lo.1 = hi.1))).push (t := .val .uint) mid) rfl ?_
  intro _
  refine set_val (read_item _ _ (i := mid) rfl (Int.lt_of_lt_of_le hhi hlen)) ?_
  refine at_ (τ := ((((entry σ key lo hi).push (t := .val .uint) ⟨0, rfl⟩).push (t := .val .bool)
    (decide (lo.1 = hi.1))).push (t := .val .uint) mid).push (t := .val .uint)
    (item σ.storage mid)) rfl ?_
  intro _
  refine set_bool rfl fun hv => ?_))

set_option hygiene false in
/-- `return mid;`. -/
macro "key_path" : tactic => `(tactic| (
  mid_path
  replace hv : item σ.storage mid = key := Subtype.ext (dec.1 hv)
  refine set_val (v := mid) rfl ?_
  iterate 6 refine pop_ ?_
  refine at_ (τ := (entry σ key lo hi).push (t := .val .uint) mid) rfl ?_))

theorem find_keyHit : (findLeaves d t r ih).2.2.1 := by
  key_path
  exact hit_iff.2 (.inr ⟨⟨hlo, hhi⟩, hv⟩)

theorem find_keyMiss : (findLeaves d t r ih).2.2.2.1 := by
  key_path
  have h : MissT σ.storage key lo hi mid := miss_iff.2 fun _ he => absurd hlen (by
    rw [← he]; omega)
  exact h

set_option hygiene false in
/-- To the second comparison. -/
macro "call_path" : tactic => `(tactic| (
  mid_path
  have hr : PrimTy.uint.ofInt? (hi.1 - lo.1) = some r.1 := hreq.2.1
  obtain rfl : w = r.1 := Option.some.inj (ew.symm.trans hr)
  replace hv : ¬ (item σ.storage mid).1 = key.1 := of_decide_eq_false (Option.some.inj hv)
  refine at_ (τ := (((((entry σ key lo hi).push (t := .val .uint) ⟨0, rfl⟩).push (t := .val .bool)
    (decide (lo.1 = hi.1))).push (t := .val .uint) mid).push (t := .val .uint)
    (item σ.storage mid)).push (t := .val .bool) (decide ((item σ.storage mid).1 = key.1))) rfl ?_
  intro _
  refine set_bool rfl fun hc => ?_
  refine at_ (τ := ((((((entry σ key lo hi).push (t := .val .uint) ⟨0, rfl⟩).push (t := .val .bool)
    (decide (lo.1 = hi.1))).push (t := .val .uint) mid).push (t := .val .uint)
    (item σ.storage mid)).push (t := .val .bool) (decide ((item σ.storage mid).1 = key.1))).push
    (t := .val .bool) (decide ((item σ.storage mid).1 < key.1))) rfl ?_))

theorem find_rightPre : (findLeaves d t r ih).2.2.2.2.1 := by
  call_path
  intro _
  refine set_val en ?_
  iterate 3 (intro _; refine set_val rfl ?_)
  refine drop_ (at_ (τ := ((σ.push (t := .val .uint) key).push (t := .val .uint) next).push
    (t := .val .uint) hi) rfl ?_)
  have h := pre_intro (st := σ.storage) (lo := next) (hi := hi) (r := r.1)
    ⟨⟨by omega, hlen⟩, hmax⟩ (by omega)
  exact ⟨h.1, fun hn => hn.1 h.2⟩

theorem find_rightPost : (findLeaves d t r ih).2.2.2.2.2.1 := by
  call_path
  intro _
  refine set_val en ?_
  iterate 3 (intro _; refine set_val rfl ?_)
  refine snap_ ?_
  intro z hz
  refine set_val (v := z) rfl ?_
  repeat refine pop_ ?_
  refine at_ (τ := (entry σ key lo hi).push (t := .val .uint) z) rfl ?_
  replace hz : HitT σ.storage key next hi z ∧ MissT σ.storage key next hi z := hz
  have h : HitT σ.storage key lo hi z ∧ MissT σ.storage key lo hi z :=
    ⟨hit_iff.2 (hit_right (by omega) (hit_iff.1 hz.1)), miss_iff.2 fun hs he =>
      absent_right hs (by omega) hn (dec.1 hc) (miss_iff.1 hz.2 hs he)⟩
  exact h

theorem find_leftPre : (findLeaves d t r ih).2.2.2.2.2.2.1 := by
  call_path
  iterate 3 (intro _; refine set_val rfl ?_)
  refine drop_ (at_ (τ := ((σ.push (t := .val .uint) key).push (t := .val .uint) lo).push
    (t := .val .uint) mid) rfl ?_)
  have h := pre_intro (st := σ.storage) (lo := lo) (hi := mid) (r := r.1)
    ⟨⟨hlo, by omega⟩, by omega⟩ (by omega)
  exact ⟨h.1, fun hn => hn.1 h.2⟩

theorem find_leftPost : (findLeaves d t r ih).2.2.2.2.2.2.2.1 := by
  call_path
  have hc : ¬ (item σ.storage mid).1 < key.1 := of_decide_eq_false (Option.some.inj hc)
  iterate 3 (intro _; refine set_val rfl ?_)
  refine snap_ ?_
  intro z hz
  refine set_val (v := z) rfl ?_
  repeat refine pop_ ?_
  refine at_ (τ := (entry σ key lo hi).push (t := .val .uint) z) rfl ?_
  replace hz : HitT σ.storage key lo mid z ∧ MissT σ.storage key lo mid z := hz
  have h : HitT σ.storage key lo hi z ∧ MissT σ.storage key lo hi z :=
    ⟨hit_iff.2 (hit_left (by omega) (hit_iff.1 hz.1)), miss_iff.2 fun hs he =>
      absent_left hs hlen (by omega) (miss_iff.1 hz.2 hs he)⟩
  exact h

end Solidity.Examples.TotalRecursion.BinarySearch
