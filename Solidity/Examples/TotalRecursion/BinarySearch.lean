import Solidity.Calculus.TotalRecursion.Frames
import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Closer.Bytes
import Solidity.Calculus.ExactRun
import Solidity.Calculus.SpecCollections.Eval

/-!
# Recursive binary search over a storage array, measured by the interval

`find(key, lo, hi)` searches `xs` over the half-open interval `[lo, hi)`: it
returns an index that holds the key, or `xs.length`, not found. The measure is
`hi - lo` itself. `requires` is `lo <= hi <= xs.length` and `hi <= 1000`.

* `find_measured`: the frame's obligation of `Solidity.Goals.recursiveDecreases`.
* `mid_in_bounds`: the body's expressions `lo + (hi - lo) / 2` and `xs[mid]` return,
  `mid` in bounds. In the body, `find_measured` needs its one read not to revert.
* `find_runs`: over runs, a call that meets `requires` runs to `.ok`.
* `find_total`: at the diamond, the array is as it was, and the result is
  `xs.length` or an index of the interval that holds the key; for a sorted array,
  `xs.length` means that the key is nowhere in the interval. A diamond excludes a
  revert but accepts an exhausted run, which `find_runs` excludes.
* `unsorted_missed`: in `[1, 0]` the key `1` is present and not found.
-/

namespace Solidity.Examples.TotalRecursion.BinarySearch

open Solidity.TotalRecursion
open Solidity.Decide (uint_ofInt?_some)
open Solidity.SpecCollections (some_decide)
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
/-- `p`, as a formula's comparison reads it. -/
local notation "⟦" p "⟧" => some (decide p) = some true

def findCall := sol{ uint z = find(1, 0, 2); }
abbrev FindPs : Ctx := [.val .uint, .val .uint, .val .uint]

/-- `hi - lo`, over the parameters `key`, `lo`, `hi`. -/
def interval : Val Search FindPs .uint :=
  .binop .sub rfl rfl (.simple (.local .here)) (.simple (.local (.there .here)))

/-- `find`, `measured_by hi - lo`. That the array is sorted is a premise in
`ensures`, not in `requires`. -/
def Find : RecGroup Search Unit 1 where
  ps _ := FindPs
  rs _ := [.val .uint]
  body _ := rec_frame% findCall "find" ["find" ↦ ()]
  requires _ := cdlIn![uint key, uint lo, uint hi]{ (lo <= hi ∧ hi <= xs.length) ∧ hi <= 1000 }
  ensures _ := cdlIn![uint key, uint lo, uint hi, old, oldNet, uint r]{
    (r = xs.length ∧ ((∀ uint i; ∀ uint j; (i < j ∧ j < xs.length) → xs[i] <= xs[j]) →
      (∀ uint j; (lo <= j ∧ j < hi) → ¬ (xs[j] = key)))) ∨
    ((lo <= r ∧ r < hi) ∧ xs[r] = key) }
  measure _ := .cons interval .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-! ## The array, read off the storage -/

abbrev Word : Type := PrimTy.uint.Denote
theorem xs_root : Search.rootType "xs" = some (.ref (.array (.prim .uint))) := rfl
def xsRef : SRef Search (.ref (.array (.prim .uint))) := .ofRoot "xs" xs_root

/-- `xs.length` and `xs[i]`, as a formula reads them; `xs.length`, as a run does. -/
def lenT (st : Storage Search) : Option Word := lenW (st.obs.len (.ref xsRef))
def item (st : Storage Search) (i : Word) : Word :=
  st.obs.word (ObsLoc.app (SLoc.ref xsRef) (Path.index (.arr .dyn) i))
def size (st : Storage Search) : Word := (st.len xsRef).getD ⟨0, rfl⟩

theorem xs_view (st : Storage Search) : ∃ (n : Nat) (e : SVec (.prim .uint) n)
    (sh : SList (.prim .uint)) (h : n < 2 ^ 256), st.get xs_root = .array e sh h ∧
      st.find xsRef = some (.array e sh h) ∧ st.len xsRef = some (size st) ∧ n = (size st).1 := by
  cases h : st.get xs_root with
  | array e sh hn =>
    have hf : st.find xsRef = some (.array e sh hn) := congrArg some h
    exact ⟨_, e, sh, hn, rfl, hf, by simp only [size, Storage.len, hf]; exact ⟨rfl, rfl⟩⟩

theorem len_eq (st : Storage Search) : st.len xsRef = some (size st) :=
  let ⟨_, _, _, _, _, _, h, _⟩ := xs_view st; h

theorem lenT_eq (st : Storage Search) : lenT st = some (size st) :=
  Tm.denote_eval ((State.init Search).withStorage st)
    (.app2 .len (.app0 .storage) (.app0 (.root "xs" xs_root))) _ (len_eq st)

/-- **A read in bounds returns**, the element. -/
theorem read_item {Γ : Ctx} (σ : State Search Γ) (t : Tm Search Γ (.val .uint)) {i : Word}
    (ht : t.eval σ = some i) (h : i.1 < (size σ.storage).1) :
    (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) (.app0 (.root "xs" xs_root)) t)).eval σ =
      some (item σ.storage i) := by
  obtain ⟨n, e, sh, hn, hg, he, -, hl⟩ := xs_view σ.storage
  have h0 := PrimTy.uint_nonneg i
  have hs : (σ.storage.find (xsRef.index (.arr .dyn) i)).isSome = true := by
    rw [SRef.index, Path.index_dyn]
    simp only [Storage.find, SRef.append, SVal.find_eq_findM, SVal.findM_append]
    show (((σ.storage.get xs_root).findM .nil).bind _).isSome = _
    rw [hg]
    exact Decide.findM_at_isSome _ h0 (show i.1 < (n : Int) by omega)
  obtain ⟨v, hf⟩ := Option.isSome_iff_exists.1 hs
  have hv : (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) (.app0 (.root "xs" xs_root)) t)).eval σ
      = some v.view := by
    rw [Tm.eval_app2, CloseS.eval_at, ht]
    show (σ.storage.atT (.arr .dyn) xsRef i).bind (fun r => (σ.storage.find r).bind _) = _
    rw [CloseS.atT_bind, Storage.checkIndex, he]
    show (Option.bind (if i.1.toNat < n then some () else none) _).bind _ = _
    rw [if_pos (by omega)]
    show (σ.storage.find _).bind _ = _; rw [hf]; rfl
  have := Tm.denote_eval σ _ _ hv
  rw [CloseS.denote_find, CloseS.denote_at, Tm.denote_eval σ t _ ht] at this
  exact hv.trans this.symm

/-! ## Updates, applied one at a time -/

/-- A state with one more word, with three, and with the parameters and the snapshots. -/
abbrev pu {Γ : Ctx} (σ : State Search Γ) (v : Word) : State Search (.val .uint :: Γ) :=
  σ.push (t := .val .uint) v
abbrev params {Γ : Ctx} (σ : State Search Γ) (key lo hi : Word) : State Search (FindPs ++ Γ) :=
  pu (pu (pu σ key) lo) hi
abbrev entry (σ : State Search []) (key lo hi : Word) : State Search (Olds ++ FindPs) :=
  State.snap (params σ key lo hi)

section Peel
variable {Γ Δ : Ctx} {σ : State Search Γ} {m : Modality} {p q : PrimTy} {v x : p.Denote} {y : q.Denote}

theorem upd_lands {U : Upd Search Γ Δ} {g : GlobT Search σ.H} {τ : State Search Δ}
    {φ : Fml Search Δ} (hl : U.Lands σ g τ) (h : holds τ φ) : holds σ (.upd m U φ) :=
  (Upd.afterT_lands_iff hl m _).2 h

theorem set_val {i : Idx Γ (.val p)} {t : Tm Search Γ (.val p)} {φ : Fml Search Γ}
    (hv : t.eval σ = some v) (h : holds (σ.setLocal i v) φ) :
    holds σ (.upd m (.snoc .nil (.local i (.val t))) φ) :=
  upd_lands (Upd.lands_snoc_local (Upd.lands_nil σ) i (r := .val t) (v := v) hv) h

theorem pop_ {e : Ext Δ Γ} {φ : Fml Search Δ} (h : holds (σ.drop e) φ) :
    holds σ (.upd m (.pop .nil e) φ) :=
  upd_lands (Upd.lands_pop_nil e σ) h

/-- A bound local, set. -/
theorem set_new {t : Tm Search (.val p :: Γ) (.val p)} {φ : Fml Search (.val p :: Γ)}
    (hv : t.eval (σ.push (t := .val p) x) = some v) (h : holds (σ.push (t := .val p) v) φ) :
    holds (σ.push (t := .val p) x) (.upd m (.snoc .nil (.local .here (.val t))) φ) :=
  set_val hv h

/-- The local under the last one set, and the last one dropped. -/
theorem set_pop {t : Tm Search (.val q :: .val p :: Γ) (.val p)} {φ : Fml Search (.val p :: Γ)}
    (hv : t.eval ((σ.push (t := .val p) x).push (t := .val q) y) = some v)
    (h : holds (σ.push (t := .val p) v) φ) :
    holds ((σ.push (t := .val p) x).push (t := .val q) y) (.upd m (.snoc .nil (.local (.there .here)
      (.val t))) (.upd m (.pop .nil (.push .refl)) φ)) :=
  set_val hv (pop_ h)

theorem snap_ {φ : Fml Search (Olds ++ Γ)} (h : holds σ.snap φ) : holds σ (.upd m snapOld φ) :=
  upd_lands (g := σ.globG) ⟨rfl, rfl, fun i => by rcases i with _ | _ | _ <;> rfl⟩ h
end Peel

/-- A call's three arguments, set. -/
macro "set_args" key:term:max lo:term:max hi:term:max : tactic => `(tactic| (
  intro _; refine set_new (v := $key) rfl ?_; intro _; refine set_new (v := $lo) rfl ?_
  intro _; refine set_new (v := $hi) rfl ?_))

/-- Then the callee's parameters alone. -/
macro "to_callee" σ:term:max key:term:max lo:term:max hi:term:max : tactic => `(tactic| (
  set_args $key $lo $hi
  refine upd_lands (Upd.lands_drop_nil _ _) ?_; show holds (params $σ $key $lo $hi) _))

set_option hygiene false in
/-- Or back in the caller with `z`, `hz` the callee's `ensures`. -/
macro "to_caller" τ:term:max key:term:max lo:term:max hi:term:max : tactic => `(tactic| (
  set_args $key $lo $hi
  refine snap_ ?_; intro z hz; refine set_val (v := z) rfl ?_; repeat refine pop_ ?_
  replace hz : PostT σ.storage $key $lo $hi z := hz
  show holds $τ _))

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
  obtain ⟨w, ew, hw⟩ := uint_ofInt?_some (n := hi.1 - lo.1) (by omega) (by omega)
  obtain ⟨half, eh, hh⟩ := uint_ofInt?_some (n := w.1 / 2) (by omega) (by omega)
  obtain ⟨mid, em, hm⟩ := uint_ofInt?_some (n := lo.1 + half.1) (by omega) (by omega)
  obtain ⟨next, en, hn⟩ := uint_ofInt?_some (n := mid.1 + 1) (by omega) (by omega)
  refine ⟨w, half, mid, next, ew, ?_, em, en, hw, by omega, by omega, hn⟩
  rw [← eh, ← Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl

/-! ## The contract, as a proposition -/

variable {st : Storage Search} {key lo hi mid next r : Word}

/-- The whole array is sorted. -/
def Sorted (st : Storage Search) : Prop :=
  ∀ i j : Word, i.1 < j.1 ∧ j.1 < (size st).1 → (item st i).1 ≤ (item st j).1
/-- The key is nowhere in the interval. -/
def Absent (st : Storage Search) (key lo hi : Word) : Prop :=
  ∀ j : Word, lo.1 ≤ j.1 ∧ j.1 < hi.1 → item st j ≠ key
/-- `ensures`: not found, or an index of the interval that holds the key. -/
def Post (st : Storage Search) (key lo hi r : Word) : Prop :=
  (r = size st ∧ (Sorted st → Absent st key lo hi)) ∨ (lo.1 ≤ r.1 ∧ r.1 < hi.1) ∧ item st r = key

/-- `requires`, sortedness, absence and `ensures`, as `holds` reads them. -/
def ReqT (st : Storage Search) (lo hi : Word) : Prop :=
  (⟦lo.1 ≤ hi.1⟧ ∧ binopT .le rfl hi (lenT st) = some true) ∧ ⟦hi.1 ≤ 1000⟧
def SortedT (st : Storage Search) : Prop :=
  ∀ i j : Word, ⟦i.1 < j.1⟧ ∧ binopT .lt rfl j (lenT st) = some true → ⟦(item st i).1 ≤ (item st j).1⟧
def AbsentT (st : Storage Search) (key lo hi : Word) : Prop :=
  ∀ j : Word, ⟦lo.1 ≤ j.1⟧ ∧ ⟦j.1 < hi.1⟧ → ¬ some (item st j) = some key
def PostT (st : Storage Search) (key lo hi r : Word) : Prop :=
  ¬ (¬ (some r = lenT st ∧ (SortedT st → AbsentT st key lo hi)) ∧
    ¬ ((⟦lo.1 ≤ r.1⟧ ∧ ⟦r.1 < hi.1⟧) ∧ some (item st r) = some key))

theorem req_iff : ReqT st lo hi ↔ (lo.1 ≤ hi.1 ∧ hi.1 ≤ (size st).1) ∧ hi.1 ≤ 1000 := by
  rw [ReqT, lenT_eq]
  exact and_congr (and_congr some_decide some_decide) some_decide
theorem sorted_iff : SortedT st ↔ Sorted st := by
  rw [SortedT, lenT_eq]
  exact forall_congr' fun i => forall_congr' fun j => imp_congr (and_congr some_decide some_decide) some_decide
theorem absent_iff : AbsentT st key lo hi ↔ Absent st key lo hi :=
  forall_congr' fun j => imp_congr (and_congr some_decide some_decide) (by rw [Option.some.injEq])
theorem post_iff : PostT st key lo hi r ↔ Post st key lo hi r := by
  rw [PostT, Post, lenT_eq, sorted_iff, absent_iff, some_decide, some_decide, Option.some.injEq, Option.some.injEq,
    ← not_or, Classical.not_not]

/-- What the recursive call's `requires` and smaller measure ask. -/
theorem pre_intro (h : (lo.1 ≤ hi.1 ∧ hi.1 ≤ (size st).1) ∧ hi.1 ≤ 1000) (hm : hi.1 - lo.1 < r.1) :
    ReqT st lo hi ∧ ((PrimTy.uint.ofInt? (hi.1 - lo.1)).bind fun x => some (decide (x.1 < r.1))) =
      some true := by
  have h0 := PrimTy.uint_nonneg lo
  obtain ⟨w, e, hw⟩ := uint_ofInt?_some (n := hi.1 - lo.1) (by omega) (by omega)
  exact ⟨req_iff.2 h, by rw [e]; exact some_decide.2 (by omega)⟩

/-- A sorted array, at indices in order. -/
theorem Sorted.le (hs : Sorted st) (h : lo.1 ≤ hi.1) (hh : hi.1 < (size st).1) :
    (item st lo).1 ≤ (item st hi).1 := by
  rcases Int.lt_or_eq_of_le h with h | h
  · exact hs lo hi ⟨h, hh⟩
  · rw [Subtype.ext h]; exact Int.le_refl _

/-- From a smaller interval, outside of which a sorted array does not hold the key. -/
theorem post_step {lo' hi' : Word} (hl : lo.1 ≤ lo'.1) (hh : hi'.1 ≤ hi.1)
    (out : Sorted st → ∀ j : Word, lo.1 ≤ j.1 ∧ j.1 < hi.1 → j.1 < lo'.1 ∨ hi'.1 ≤ j.1 →
      (item st j).1 ≠ key.1) (h : Post st key lo' hi' r) : Post st key lo hi r := by
  refine h.imp (fun h => ⟨h.1, fun hs j hj he => ?_⟩) fun h => ⟨⟨by omega, by omega⟩, h.2⟩
  by_cases hi : lo'.1 ≤ j.1 ∧ j.1 < hi'.1
  · exact h.2 hs j hi he
  · exact out hs j hj (by omega) (congrArg Subtype.val he)

/-! ## The frame -/

variable (d : Unit → Nat) (t : (j : Unit) → Unit → Find.Body j) (r : LoopLex.UIntTuple 1)
    (ih : RecContract .view (t () ()) (.and (Find.requires ()) (below (Find.measure ()) r))
      (Find.ensures ()) .diamond)

/-- The frame's symbolic execution, its six leaves handed back. -/
def findLeaves : (Empty : Prop) ×' (Key : Prop) ×' (RightPre : Prop) ×' (RightPost : Prop) ×'
      (LeftPre : Prop) ×' (LeftPost : Prop) ×'
    (Empty → Key → RightPre → RightPost → LeftPre → LeftPost →
      FunContract (Γ := []) (.val .uint (.user "r") none) (Find.body () d t)
        (.and (Find.requires ()) (equals (Find.measure ()) r)) (Find.ensures ()) .diamond) := by
  iterate 6 apply PSigma.mk
  intro empty key rightPre rightPost leftPre leftPost
  dsimp only [Find, below, equals, interval, Val.lower] at ih ⊢
  apply FunContract.ofValidCtx [.user "hi", .user "lo", .user "key"]
  at_literals sol_symex_rec
  case h₁ => exact empty
  case h₂.h₁ => exact key
  case h₂.h₂.h₁ =>
    rec_contract ih
    case pre => at_literals sol_symex; exact rightPre
    case post => at_literals sol_symex; exact rightPost
  case h₂.h₂.h₂ =>
    rec_contract ih
    case pre => at_literals sol_symex; exact leftPre
    case post => at_literals sol_symex; exact leftPost

/-- The empty interval: `return xs.length;`. -/
theorem find_empty : (findLeaves d t r ih).1 := by
  show Fml.Valid _
  intro σ key lo hi hreq
  refine snap_ (upd_lands (Upd.lands_decl (Upd.lands_nil _) _ rfl) ?_)
  intro _; refine set_new (p := .bool) (v := decide (lo.1 = hi.1)) rfl fun hb => ?_
  replace hb : lo.1 = hi.1 := some_decide.1 hb
  refine set_val (v := size σ.storage) (len_eq _) ?_
  repeat refine pop_ ?_
  exact post_iff.2 (.inl ⟨rfl, fun _ j hj => absurd hj (by omega)⟩)

set_option hygiene false in
/-- To the first comparison: the midpoint is in bounds, and its element is read. -/
macro "mid_path" : tactic => `(tactic| (
  show Fml.Valid _
  intro σ key lo hi hreq
  obtain ⟨⟨hle, hlen⟩, hmax⟩ := (req_iff (st := σ.storage) (lo := lo) (hi := hi)).1 hreq.1
  refine snap_ (upd_lands (Upd.lands_decl (Upd.lands_nil _) _ rfl) ?_)
  intro _; refine set_new (p := .bool) (v := decide (lo.1 = hi.1)) rfl fun hb => ?_
  replace hb : ¬ lo.1 = hi.1 := of_decide_eq_false (Option.some.inj hb)
  obtain ⟨w, half, mid, next, ew, eh, em, en, hw, hlo, hhi, hn⟩ := mid_some lo hi (by omega)
  intro _ _ _
  refine set_new ew (set_pop eh (set_pop em ?_))
  intro _; refine set_new (read_item _ _ (i := mid) rfl (Int.lt_of_lt_of_le hhi hlen)) ?_
  intro _; refine set_new (p := .bool) (v := decide ((item σ.storage mid).1 = key.1)) rfl fun hv => ?_))

/-- `return mid;`. -/
theorem find_key : (findLeaves d t r ih).2.1 := by
  mid_path
  refine set_val (v := mid) rfl ?_; repeat refine pop_ ?_
  show holds (pu (entry σ key lo hi) mid) _
  exact (post_iff.2 (.inr ⟨⟨hlo, hhi⟩, Subtype.ext (some_decide.1 hv)⟩) : PostT σ.storage key lo hi mid)

set_option hygiene false in
/-- To the second comparison. -/
macro "call_path" : tactic => `(tactic| (
  mid_path
  have hr : PrimTy.uint.ofInt? (hi.1 - lo.1) = some r.1 := hreq.2.1
  obtain rfl : w = r.1 := Option.some.inj (ew.symm.trans hr)
  replace hv : ¬ (item σ.storage mid).1 = key.1 := of_decide_eq_false (Option.some.inj hv)
  intro _; refine set_new (p := .bool) (v := decide ((item σ.storage mid).1 < key.1)) rfl fun hc => ?_))

theorem find_rightPre : (findLeaves d t r ih).2.2.1 := by
  call_path
  intro _; refine set_new en ?_
  to_callee σ key next hi
  have h := pre_intro (r := r.1) ⟨⟨show next.1 ≤ hi.1 by omega, hlen⟩, hmax⟩ (by omega)
  exact ⟨h.1, fun hn => hn.1 h.2⟩

theorem find_rightPost : (findLeaves d t r ih).2.2.2.1 := by
  call_path
  intro _; refine set_new en ?_
  to_caller (pu (entry σ key lo hi) z) key next hi; replace hc := some_decide.1 hc
  exact (post_iff.2 (post_step (by omega) (by omega) (fun hs j _ _ => by
    have := hs.le (lo := j) (hi := mid) (by omega) (by omega); omega)
    (post_iff.1 hz)) : PostT σ.storage key lo hi z)

theorem find_leftPre : (findLeaves d t r ih).2.2.2.2.1 := by
  call_path
  to_callee σ key lo mid
  have h := pre_intro (r := r.1) ⟨⟨hlo, show mid.1 ≤ (size σ.storage).1 by omega⟩, by omega⟩ (by omega)
  exact ⟨h.1, fun hn => hn.1 h.2⟩

theorem find_leftPost : (findLeaves d t r ih).2.2.2.2.2.1 := by
  call_path
  have hc : ¬ (item σ.storage mid).1 < key.1 := of_decide_eq_false (Option.some.inj hc)
  to_caller (pu (entry σ key lo hi) z) key lo mid
  exact (post_iff.2 (post_step (by omega) (by omega) (fun hs j _ _ => by
    have := hs.le (lo := mid) (hi := j) (by omega) (by omega); omega)
    (post_iff.1 hz)) : PostT σ.storage key lo hi z)

/-! ## Its obligations, its runs, and its call at the diamond -/

/-- Where `requires` holds the measure is defined, and at most 1000. -/
theorem find_metric (σ : State Search FindPs) (h : holds σ (Find.requires ())) :
    ∃ n : Nat, n ≤ 1000 ∧ LoopMetrics.eval σ (.cons interval .nil) = .ok (n, ()) := by
  obtain ⟨⟨hle, _⟩, _⟩ := (req_iff (st := σ.storage) (lo := σ.env.2.1) (hi := σ.env.1)).1 h
  have h0 := PrimTy.uint_nonneg σ.env.2.1
  obtain ⟨w, e, hw⟩ := uint_ofInt?_some (n := σ.env.1.1 - σ.env.2.1.1) (by omega) (by omega)
  refine ⟨w.1.toNat, by omega, ?_⟩
  show (TRes.ofOpt (PrimTy.uint.ofInt? (σ.env.1.1 - σ.env.2.1.1)) >>= _) = _
  rw [e]; rfl

/-- **The frame obligation**: every call is at a smaller interval, meets
`requires`, and gives the frame its `ensures`; the read is in bounds. -/
theorem find_measured : Find.Measured fun _ => .view where
  defined _ σ h := by
    obtain ⟨_, _, he⟩ := find_metric σ h
    exact ⟨_, he, inBox_words σ _ he⟩
  frame _ d t r ih := by
    replace ih := ih ()
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · exact (findLeaves d t r ih).2.2.2.2.2.2 (find_empty d t r ih) (find_key d t r ih)
        (find_rightPre d t r ih) (find_rightPost d t r ih) (find_leftPre d t r ih)
        (find_leftPost d t r ih)
    · dsimp only [Find] at ih ⊢
      simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Find] at h ⊢
    unbounded h

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem find_callBody (D : Nat) : Find.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Find.body () (fun _ => n) (fun _ => t)) D := rfl

/-- The source's call is a statement of `find_runs`. -/
example : ∃ args x, findCall = .cons (.declLocal .uint (.user "z") none) (.cons (.callRec "find"
    recDepth args (.val .uint x (some .here)) (Find.callBody recDepth ())) .nil) :=
  ⟨_, _, by rw [find_callBody]; rfl⟩

/-- The interval has at most 1000 elements: `recDepth`, 1024, is enough. -/
theorem find_weight (σ : State Search FindPs) (h : holds σ (Find.requires ())) :
    holds σ (Find.requires ()) ∧ weight Find.bound (Find.rank () σ) < recDepth := by
  obtain ⟨n, hn, he⟩ := find_metric σ h; refine ⟨h, ?_⟩
  rw [show Find.rank () σ = _ from LoopMetrics.rank_of_eval _ _ he]
  show n * 1 + 0 < 1024; omega

/-- **Over runs**, by `Solidity.Goals.recursiveDecreases`: a call that meets
`requires` runs to `.ok`, so it is not exhausted. -/
theorem find_runs {Γ : Ctx} (σ : State Search Γ) (args : Args Search Γ FindPs) (key lo hi : Word)
    (ha : args.evalT σ = .ok (hi, lo, key, ())) (x : Var) (i : Idx Γ (.val .uint))
    (h : (lo.1 ≤ hi.1 ∧ hi.1 ≤ (size σ.storage).1) ∧ hi.1 ≤ 1000) :
    ∃ o, Stmt.run σ (.callRec "find" recDepth args (.val .uint x (some i))
      (Find.callBody recDepth ())) = .ok o := by
  have hr : holds (σ.withEnv (show TEnv Search σ.H FindPs from (hi, lo, key, ())))
      (Find.requires ()) := req_iff.2 h
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Find).1 (.inr ⟨_, find_measured⟩) ()
    recDepth _ _ "find" args (.val .uint x (some i)) σ _ ha hr (find_weight _ hr).2
  exact ⟨_, h⟩

/-- **The read is in bounds**: when the interval is not empty, the body's expressions
for the midpoint and its read return, `mid` in the interval and below `xs.length`. -/
theorem mid_in_bounds : ⊨ᶠ dl!{ ∀ uint lo; ∀ uint hi; ∀ uint mid; ∀ uint v;
    ((lo <= hi ∧ hi <= xs.length) ∧ hi <= 1000) → lo < hi →
    ⟨ mid = lo + (hi - lo) / 2; v = xs[mid]; ⟩ ((lo <= mid ∧ mid < hi) ∧ mid < xs.length) } := by
  at_literals sol_symex
  intro σ lo hi m v hreq hlt
  obtain ⟨⟨-, hlen⟩, -⟩ := (req_iff (st := σ.storage) (lo := lo) (hi := hi)).1 hreq
  obtain ⟨w, half, mid, _, ew, eh, em, -, -, hlo, hhi, -⟩ := mid_some lo hi (some_decide.1 hlt)
  have hin := Int.lt_of_lt_of_le hhi hlen; intro _ _; refine set_val ew (set_val eh (pop_ (set_val em (pop_ ?_))))
  refine set_val (read_item _ _ (i := mid) rfl hin) ?_
  have h : binopT .lt rfl mid (lenT σ.storage) = some true := by rw [lenT_eq]; exact some_decide.2 hin
  exact ⟨⟨some_decide.2 hlo, some_decide.2 hhi⟩, h⟩

/-- **At the diamond** (`find_runs`: the run is `.ok`): the array's length and any
element are as they were; the result is `xs.length` or an index of the interval that
holds the key; and in a sorted array (as it was, so before the call too) `xs.length`
means that the interval has no such index. -/
theorem find_total : ⊨ᶠ dl!{ ∀ uint key; ∀ uint lo; ∀ uint hi; ∀ uint n; ∀ uint j; ∀ uint v;
    ((lo <= hi ∧ hi <= xs.length) ∧ hi <= 1000) → n = xs.length → v = xs[j] →
    ⟨ z = find(key, lo, hi); ⟩ (((n = xs.length ∧ v = xs[j]) ∧
      (z = xs.length ∨ ((lo <= z ∧ z < hi) ∧ xs[z] = key))) ∧
      ((∀ uint i; ∀ uint j; (i < j ∧ j < xs.length) → xs[i] <= xs[j]) → z = xs.length →
        (∀ uint j; (lo <= j ∧ j < hi) → ¬ (xs[j] = key)))) } := by
  have h := find_measured.contract () recDepth find_weight
  rw [find_callBody] at h
  rec_contract h
  case pre =>
    at_literals sol_symex
    intro σ z₀ key lo hi n j v hreq hn hv
    to_callee σ key lo hi
    exact (hreq : ReqT σ.storage lo hi)
  case post =>
    at_literals sol_symex
    intro σ z₀ key lo hi n j v hreq hn hv
    to_caller (params (params (pu σ z) key lo hi) n j v) key lo hi
    have hlen := (req_iff (st := σ.storage) (lo := lo) (hi := hi)).1 hreq
    replace hn : some n = lenT σ.storage := hn
    replace hv : some v = some (item σ.storage j) := hv
    have ha : SortedT σ.storage → some z = lenT σ.storage → AbsentT σ.storage key lo hi := by
      intro hs he
      cases Option.some.inj (he.trans (lenT_eq _))
      rcases post_iff.1 hz with h | ⟨h, _⟩
      · exact absent_iff.2 (h.2 (sorted_iff.1 hs))
      · omega
    exact ⟨⟨⟨hn, hv⟩, fun hn => hz ⟨fun h => hn.1 h.1, hn.2⟩⟩, ha⟩

/-- `[a, b]`. -/
def two (a b : Word) : Storage Search :=
  .cons (.array (.cons (.prim a) (.cons (.prim b) .nil)) .nil (by decide)) .nil
/-- What `z = find(1, 0, 2);` leaves in `z`, run from the storage `st`. -/
def findOne (st : Storage Search) : Option Word :=
  (Prog.run (State.ofStorage st) findCall).toOption.map (TEnv.get .here ·.st.env)

/-- **Control**: in `[1, 0]`, which is not sorted, the key `1` is at `0`, in the
interval, and `find(1, 0, 2)` returns `xs.length`, not found. -/
theorem unsorted_missed : let st := two ⟨1, rfl⟩ ⟨0, rfl⟩
    ¬ Sorted st ∧ item st ⟨0, rfl⟩ = ⟨1, rfl⟩ ∧ ¬ Absent st ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨2, rfl⟩ ∧
      findOne st = some (size st) := by
  refine ⟨fun h => absurd (h ⟨0, rfl⟩ ⟨1, rfl⟩ (by decide +kernel)) (by decide +kernel),
    by decide +kernel, fun h => h ⟨0, rfl⟩ (by decide) (by decide +kernel), by decide +kernel⟩

/-- info: 'Solidity.Examples.TotalRecursion.BinarySearch.mid_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mid_in_bounds
/-- info: 'Solidity.Examples.TotalRecursion.BinarySearch.find_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms find_runs
/-- info: 'Solidity.Examples.TotalRecursion.BinarySearch.find_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms find_total
/-- info: 'Solidity.Examples.TotalRecursion.BinarySearch.unsorted_missed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unsorted_missed

end Solidity.Examples.TotalRecursion.BinarySearch
