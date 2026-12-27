import Solidity.Calculus.LoopFrames.Run
import Solidity.Examples.Benchmark.Algorithms.Reverse
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun
import Solidity.Typing.Constructibility

/-!
# In-place reversal of a storage array is total and an involution

`reverse()` of `Examples/Benchmark/Algorithms/Reverse.lean`, for every typed state.  Its
loop invariant cannot name the entry storage (no `\old`), so the loop is run here, the storage
read as the lists `L` of its live slots and `S` of those past the length (`store`).

* `swap_effect`: one turn exchanges the slots `i` and `n - 1 - i`; the others and the length are kept.
* `loop_from`, by induction on `n / 2 - i`, and `relation`: at turn `i` the slots below `i` and
  from `n - i` are the entry storage's mirrored, the middle is unchanged.
* `mirror_eval`, `slot_resolves`: `n - 1 - i` and the indices do not revert; `reverse_returns`:
  the body returns from every state.
* `reverse_total`: `requires true`, the port's two `ensures`, and the frame; `only_values`.
* `correctnessTarget_valid`: the target the port records as unknown is valid (`⊨ᶠ`, not a derivation).
* `two_calls`: `reverse(); reverse();` ends in the state it started from.
* `three`: the control, an array of length 3 whose middle element stays.

**Exhaustion.** The diamond accepts an exhausted run (a push at the length bound).  Nothing is
pushed here and every run is shown to be `.ok`, so no statement below relies on that.
-/

namespace Solidity.Examples.TotalSpecs.Reverse

open Solidity.Examples.Benchmark.Algorithms.Reverse
open Solidity.Taclets.LoopRun
open Build (arrOf idxU)
open scoped Scoped
local instance : InContract := ⟨Reverse⟩
attribute [local semireducible] Path.append Path.index

/-! ## The storage as two lists -/
abbrev Cell := SVal (.prim .uint)

/-- The storage whose `values` has the live slots `L` and the slots `S` past its length. -/
def store (L S : List Cell) (h : L.length < 2 ^ 256) : Storage Reverse := .cons (arrOf L S h) .nil
/-- Every storage of the contract is one: `values` is its only state variable. -/
theorem store_eta (s : Storage Reverse) : ∃ L S h, s = store L S h := by
  match s with | .cons (.array e sh h) .nil => exact ⟨e.toList, sh.toList, by rw [SVec.length_toList]; exact h,
    congrArg (SFields.cons · .nil) (SVal.array_ext _ _ _ _ _ _ (SVec.toList_ofList _).symm
      (SList.toList_ofList _).symm)⟩

/-! ## The lists: a swap, and the array after `i` swaps -/
/-- `L` with the slots below `i` and from `n - i` mirrored. -/
def part (L : List Cell) (i : Nat) : List Cell :=
  L.mapIdx fun k x => if k < i ∨ L.length - i ≤ k then L.getD (L.length - 1 - k) x else x
theorem part_length (L i) : (part L i).length = L.length := List.length_mapIdx
theorem part_slot (L : List Cell) (i k : Nat) :
    (part L i)[k]? = if k < i ∨ L.length - i ≤ k then
      (if k < L.length then L[L.length - 1 - k]? else none) else L[k]? := by
  unfold part; rw [List.getElem?_mapIdx]
  by_cases hk : k < L.length
  · simp [hk]; split <;> simp [List.getElem?_eq_getElem (show L.length - 1 - k < L.length by omega)]
  · simp [hk]
theorem part_zero (L : List Cell) : part L 0 = L := by
  apply List.ext_getElem?; intro k; rw [part_slot]
  split <;> first | rfl | rw [if_neg (by omega), List.getElem?_eq_none (by omega)]
theorem part_half (L : List Cell) : part L (L.length / 2) = L.reverse := by
  apply List.ext_getElem?; intro k; rw [part_slot]
  by_cases hk : k < L.length
  · rw [List.getElem?_reverse hk, if_pos hk]
    split <;> first | rfl | rw [show L.length - 1 - k = k by omega]
  · rw [if_pos (by omega), if_neg hk, List.getElem?_eq_none (by simpa using hk)]
/-- `L` with the slots `i` and `j` exchanged. -/
def swap (L : List Cell) (i j : Nat) (hi : i < L.length) (hj : j < L.length) : List Cell :=
  (L.set i L[j]).set j L[i]
/-- The two slots exchange; the others and the length are kept. -/
theorem swap_slots (L : List Cell) (i j hi hj) :
    (swap L i j hi hj).length = L.length ∧ (swap L i j hi hj)[i]? = L[j]? ∧
      (swap L i j hi hj)[j]? = L[i]? ∧
      ∀ k, k ≠ i → k ≠ j → (swap L i j hi hj)[k]? = L[k]? := by
  unfold swap
  refine ⟨by simp, ?_, by simp [hi, hj], fun k h1 h2 => by simp [Ne.symm h1, Ne.symm h2]⟩
  by_cases h : j = i <;> simp [h, hi, hj]
/-- The swap of turn `i`. -/
theorem swap_part (L : List Cell) (i : Nat) (hi : i < L.length / 2) :
    swap (part L i) i (L.length - 1 - i) (by rw [part_length]; omega) (by rw [part_length]; omega)
      = part L (i + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := swap_slots (part L i) i (L.length - 1 - i)
    (by rw [part_length]; omega) (by rw [part_length]; omega)
  apply List.ext_getElem?; intro k
  by_cases e1 : k = i
  · subst e1
    rw [h1, part_slot, part_slot, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  · by_cases e2 : k = L.length - 1 - i
    · subst e2
      rw [h2, part_slot, part_slot, if_neg (by omega), if_pos (by omega), if_pos (by omega),
        show L.length - 1 - (L.length - 1 - i) = i by omega]
    · rw [h3 k e1 e2, part_slot, part_slot]
      have : (k < i ∨ L.length - i ≤ k) ↔ (k < i + 1 ∨ L.length - (i + 1) ≤ k) := by omega
      simp only [this]

/-! ## Reads, writes and indices -/
def reverseCall : Fml Reverse [] := dl!{ [ reverse(); ] true }
/-- `uint i; uint n;`, the last first. -/
abbrev Locals : Ctx := [.val .uint, .val .uint]
variable {Γ : Ctx} {L S : List Cell} {h : L.length < 2 ^ 256}
abbrev values : SPath Reverse Γ (.ref (.array (.prim .uint))) := .loc (.root "values" rfl)
/-- `values[e]` -/
abbrev slot (e : Val Reverse Γ .uint) : Loc Reverse Γ (.prim .uint) := .index (.arr .dyn) values e
abbrev var (i : Idx Γ (.val .uint)) : Val Reverse Γ .uint := .simple (.local i)
/-- `n - 1 - i` -/
abbrev mirror (n i : Idx Γ (.val .uint)) : Val Reverse Γ .uint :=
  .binop .sub rfl rfl (.binop .sub rfl rfl (var n) (.simple (.lit 1 rfl))) (var i)
/-- The word `k`. -/
abbrev w (k : Nat) : PrimTy.uint.Denote := uintOfNat k
theorem w_eq {k : Nat} (hk : k < 2 ^ 256) : w k = idxU k hk := uintOfNat_eq_lenU hk
theorem ofInt_w {k : Nat} (hk : k < 2 ^ 256) : PrimTy.ofInt? .uint (k : Int) = some (w k) := by
  rw [w_eq hk]; simp only [PrimTy.ofInt?, lenU_inRange hk, dite_true]; rfl
/-- The array, as a reference. -/
abbrev arr : SRef Reverse (.ref (.array (.prim .uint))) := .ofRoot "values" rfl
/-- `values[k]`, as a reference. -/
abbrev cell (k : Nat) : SRef Reverse (.prim .uint) := ⟨"values", rfl, .at (w k) .nil⟩
/-- An index below the length does not revert. -/
theorem slot_resolves {σ : State Reverse Γ} (hs : σ.storage = store L S h) {e : Val Reverse Γ .uint}
    {k : Nat} (hk : k < L.length) (he : e.evalT σ = .ok (w k)) :
    (slot e).resolveT σ = .ok (cell k) := by
  have hb := Nat.lt_trans hk h
  have hc := Build.checkIndex_dyn (st := σ.storage) (ref := .ofRoot "values" rfl) (hL := h)
    (by rw [hs]; rfl) hk hb
  rw [← w_eq hb] at hc
  show (do
    let k ← e.evalT σ
    TRes.ofOpt (σ.storage.checkIndex (SRef.ofRoot "values" rfl) (.arr .dyn) k)
    pure ((SRef.ofRoot "values" rfl : SRef Reverse _).index (.arr .dyn) k) : TRes _) = _
  rw [he, ok_bind, hc]; rfl
theorem find_slot {k : Nat} (hk : k < 2 ^ 256) : (store L S h).find (cell k) = (L ++ S)[k]? := by
  show (SVal.array (SVec.ofList L) (SList.ofList S) h).find (.at (w k) .nil) = _
  rw [SVal.find_at, uintOfNat_val hk, SVec.toList_ofList, SList.toList_ofList, Int.toNat_natCast]
  cases (L ++ S)[k]? <;> first | rfl | exact SVal.find_nil _
theorem read_slot {σ : State Reverse Γ} (hs : σ.storage = store L S h) {e : Val Reverse Γ .uint}
    {k : Nat} (hk : k < L.length) (he : e.evalT σ = .ok (w k)) :
    (Val.read (slot e)).evalT σ = .ok L[k].view := by
  show (do
    let r ← (slot e).resolveT σ
    let v ← TRes.ofOpt (σ.storage.find r)
    pure v.view : TRes _) = _
  rw [slot_resolves hs hk he, ok_bind, hs, find_slot (Nat.lt_trans hk h),
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]; rfl
theorem write_slot {σ : State Reverse Γ} (hs : σ.storage = store L S h)
    {e v : Val Reverse Γ .uint} {x : PrimTy.uint.Denote}
    {k : Nat} (hk : k < L.length) (he : e.evalT σ = .ok (w k)) (hv : v.evalT σ = .ok x) :
    Stmt.run σ (.assign (slot e) (.val v)) = .ok ⟨σ.withStorage (store (L.set k (.prim x)) S
      (by rw [List.length_set]; exact h)), List.prefix_refl _⟩ := by
  have hw : (store L S h).write (cell k) (.prim x) =
      some (store (L.set k (.prim x)) S (by rw [List.length_set]; exact h)) := by
    show Storage.save _ _ _ = _
    rw [Build.Storage.save_eq, show cell k = ⟨"values", rfl, .at (idxU k (Nat.lt_trans hk h)) .nil⟩ by
      rw [← w_eq]]
    exact congrArg (Option.map _) (Build.arrOf_saveM_live h hk (.prim x))
  show (do
    let sv ← (do pure (.prim (← v.evalT σ)) : TRes Cell)
    let r ← (slot e).resolveT σ
    let st ← TRes.ofOpt (σ.storage.write r sv)
    pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out Reverse σ.H Γ) : TRes _) = _
  simp only [hv, slot_resolves hs hk he, hs, bind, Except.bind, pure, Except.pure, hw, TRes.ofOpt]
/-- A checked subtraction that does not go below zero. -/
theorem sub_w {a b : Nat} (ha : a < 2 ^ 256) (hb : b ≤ a) :
    PrimTy.ofInt? .uint ((a : Int) - (b : Int)) = some (w (a - b)) := by
  rw [← Int.ofNat_sub hb]; exact ofInt_w (by omega)
/-- Neither subtraction of `n - 1 - i` reverts where `i < n`. -/
theorem mirror_eval {σ : State Reverse Γ} {n i : Idx Γ (.val .uint)} {m k : Nat} (hm : m < 2 ^ 256)
    (hn : TEnv.get n σ.env = w m) (hk : k < m) (hi : TEnv.get i σ.env = w k) :
    (mirror n i).evalT σ = .ok (w (m - 1 - k)) := by
  show (do
    let x ← TRes.ofOpt (PrimTy.ofInt? .uint ((TEnv.get n σ.env).val - ((1 : Nat) : Int)))
    TRes.ofOpt (PrimTy.ofInt? .uint (x.val - (TEnv.get i σ.env).val)) : TRes _) = _
  rw [hn, hi, uintOfNat_val hm, uintOfNat_val (by omega), sub_w hm (by omega)]
  show TRes.ofOpt (PrimTy.ofInt? .uint ((w (m - 1)).val - (k : Int))) = _
  rw [uintOfNat_val (by omega), sub_w (by omega) (by omega)]; rfl

/-! ## One turn -/
/-- `i < n / 2` -/
abbrev guard : Val Reverse Locals .bool :=
  .binop .lt rfl rfl (var (.there .here)) (.binop .div rfl rfl (var .here) (.simple (.lit 2 rfl)))
/-- The loop's body. -/
abbrev turn : Prog Reverse Locals (.val .uint :: Locals) :=
  .cons (.declLocal .uint (.fresh "se" 3) (some (.read (slot (var (.there .here))))))
  (.cons (.assign (slot (var (.there (.there .here))))
    (.val (.read (slot (mirror (.there .here) (.there (.there .here)))))))
  (.cons (.assign (slot (mirror (.there .here) (.there (.there .here)))) (.val (var .here)))
  (.cons (.incDec .postInc rfl (.local (.there (.there .here)))) .nil)))
/-- The state at the loop's head. -/
def head (σ : State Reverse []) (n i : Nat) (s : Storage Reverse) : State Reverse Locals :=
  { σ with storage := s, env := (w n, w i, ()) }
theorem guard_eval (σ : State Reverse []) (n i : Nat) (hn : n < 2 ^ 256) (hi : i < 2 ^ 256) (s) :
    guard.evalT (head σ n i s) = .ok (decide (i < n / 2)) := by
  show (do
    let y ← TRes.ofOpt (PrimTy.uint.ofInt? ((w n).val.tdiv ((2 : Nat) : Int)))
    .ok (decide ((w i).val < y.val)) : TRes Bool) = _
  rw [uintOfNat_val hn, Int.tdiv_eq_ediv_of_nonneg (by omega), ← Int.natCast_ediv, ofInt_w (by omega)]
  show (.ok (decide ((w i).val < (w (n / 2)).val)) : TRes Bool) = _
  simp only [uintOfNat_val hi, uintOfNat_val (show n / 2 < 2 ^ 256 by omega), Int.ofNat_lt]
theorem prim_view (x : Cell) : SVal.prim (p := .uint) x.view = x := by cases x; rfl
/-- A turn swaps `i` and `n - 1 - i`, then `i++`. -/
theorem turn_run (σ : State Reverse []) {n : Nat} (hn : L.length = n) (i : Nat) (hi : i < n / 2) :
    ∃ o, Prog.run (head σ n i (store L S h)) turn = .ok o ∧ o.st.drop turn.ext =
      head σ n (i + 1) (store (swap L i (n - 1 - i) (by omega) (by omega)) S
        (by rw [(swap_slots ..).1]; exact h)) := by
  subst hn
  have hj : L.length - 1 - i < L.length := by omega
  let τ₁ := (head σ L.length i (store L S h)).push (t := .val .uint) (L[i]'(by omega)).view
  have e1 : Stmt.run (head σ L.length i (store L S h))
      (.declLocal .uint (.fresh "se" 3) (some (.read (slot (var (.there .here)))))) =
      .ok ⟨τ₁, List.prefix_refl _⟩ := by
    show (do
      let v ← (Val.read (slot (var (.there .here)))).evalT (head σ L.length i (store L S h))
      pure (⟨(head σ L.length i (store L S h)).push (t := .val .uint) v, List.prefix_refl _⟩ :
        Out Reverse σ.H (.val .uint :: Locals)) : TRes _) = _
    rw [read_slot (h := h) rfl (e := var (.there .here)) (k := i) (by omega) rfl]; rfl
  have e2 := write_slot (σ := τ₁) (h := h) rfl (e := var (.there (.there .here))) (k := i) (by omega) rfl
    (read_slot (h := h) rfl hj (mirror_eval (n := .there .here) (i := .there (.there .here)) h rfl
      (show i < L.length by omega) rfl))
  have hl : (L.set i (.prim L[L.length - 1 - i].view)).length = L.length := List.length_set
  have e3 := write_slot (σ := τ₁.withStorage (store _ S (by rw [hl]; exact h)))
    (h := by rw [hl]; exact h) rfl
    (e := mirror (.there .here) (.there (.there .here))) (v := var .here)
    (k := L.length - 1 - i) (by rw [hl]; exact hj)
    (mirror_eval h rfl (show i < L.length by omega) rfl) rfl
  have e4 (s : Storage Reverse) :
      Stmt.run (τ₁.withStorage s) (.incDec .postInc rfl (.local (.there (.there .here)))) =
        .ok ⟨(τ₁.withStorage s).setLocal (.there (.there .here)) (w (i + 1)), List.prefix_refl _⟩ := by
    show (do
      let p ← (do
        let x ← TRes.ofOpt (PrimTy.ofInt? .uint ((w i).val + ((1 : Nat) : Int)))
        pure (⟨(τ₁.withStorage s).setLocal (.there (.there .here)) x, List.prefix_refl _⟩, w i) :
          TRes (Out Reverse σ.H (.val .uint :: Locals) × PrimTy.uint.Denote))
      pure p.1 : TRes _) = _
    rw [uintOfNat_val (by omega), ← Int.natCast_add, ofInt_w (by omega)]; rfl
  refine ⟨_, (Prog.run_cons_ok e1).trans (congrArg _ ((Prog.run_cons_ok e2).trans (congrArg _
    ((Prog.run_cons_ok e3).trans (congrArg _ (Prog.run_cons_ok (e4 _))))))), ?_⟩
  show head σ L.length (i + 1) (store _ S _) = _
  congr 2; simp only [swap, prim_view]; exact congrArg (List.set _ _) (prim_view L[i])

/-- **One swap**, at the storage: from `n == values.length` and `i < n / 2` a turn returns, the
slots `i` and `n - 1 - i` exchanged, every other slot and the length kept. -/
theorem swap_effect (σ : State Reverse Locals) {n i : Nat} (hn : n < 2 ^ 256)
    (hl : σ.storage.len arr = some (w n)) (he : σ.env = (w n, w i, ())) (hi : i < n / 2) :
    ∃ o, Prog.run σ turn = .ok o ∧ o.st.storage.len arr = σ.storage.len arr ∧
      o.st.storage.find (cell i) = σ.storage.find (cell (n - 1 - i)) ∧
      o.st.storage.find (cell (n - 1 - i)) = σ.storage.find (cell i) ∧
      ∀ k, k < 2 ^ 256 → k ≠ i → k ≠ n - 1 - i →
        o.st.storage.find (cell k) = σ.storage.find (cell k) := by
  obtain ⟨st, H, hp, env, nt, sb, tx⟩ := σ
  change env = _ at he; subst he
  obtain ⟨L, S, h, rfl⟩ := store_eta st
  have hL : L.length = n := by
    have e : (lenU L.length h).1 = (w n).1 := congrArg Subtype.val (Option.some.inj hl)
    rw [uintOfNat_val hn] at e; exact Int.ofNat.inj e
  obtain ⟨o, ho, hs⟩ := turn_run (S := S) (h := h) ⟨store L S h, H, hp, (), nt, sb, tx⟩ hL i hi
  have hs := congrArg State.storage hs; change o.st.storage = store _ _ _ at hs; subst hL
  obtain ⟨h0, h1, h2, h3⟩ := swap_slots L i (L.length - 1 - i) (by omega) (by omega)
  refine ⟨o, ho, ?_⟩; rw [hs]; refine ⟨?_, ?_, ?_, fun k hk k1 k2 => ?_⟩
  · exact congrArg some (Subtype.ext (congrArg Int.ofNat h0))
  all_goals
    show (store _ S _).find _ = (store L S h).find _; rw [find_slot (by omega), find_slot (by omega)]
  iterate 2 rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; assumption
  · rw [List.getElem?_append, List.getElem?_append, h0, h3 k k1 k2]

/-! ## The loop -/
/-- The loop's body and guard as `Stmt.run_loop` runs them. -/
abbrev loopBody (H : HTy) (o : Out Reverse H Locals) : TRes (Out Reverse H Locals) :=
  (Prog.run o.st turn).map fun o' => ⟨o'.st.drop turn.ext, o.ext.trans o'.ext⟩
abbrev loopGuard (H : HTy) (o : Out Reverse H Locals) : TRes Bool := guard.evalT o.st
/-- The loop's state after `i` turns from `i = 0; n = values.length;`. -/
def after (σ : State Reverse []) (L S : List Cell) (h : L.length < 2 ^ 256) (i : Nat) :
    Out Reverse σ.H Locals :=
  ⟨head σ L.length i (store (part L i) S (by rw [part_length]; exact h)), List.prefix_refl _⟩
theorem step_turn (σ : State Reverse []) (i : Nat) (hi : i < L.length / 2) :
    TLoop.step (loopBody σ.H) (loopGuard σ.H) (after σ L S h i) = .inl (after σ L S h (i + 1)) := by
  refine step_of ((guard_eval σ _ i h (by omega) _).trans (by rw [decide_eq_true hi])) ?_
  obtain ⟨o, ho, hs⟩ := turn_run (S := S) (h := by rw [part_length]; exact h) σ (part_length L i) i hi
  show (Prog.run (head σ L.length i (store (part L i) S _)) turn).map _ = _
  have : o.st.drop turn.ext = (after σ L S h (i + 1)).st := by
    rw [hs]; simp only [after, swap_part L i hi]
  rw [ho]; show Except.ok (Out.mk (o.st.drop turn.ext) _) = Except.ok (after σ L S h (i + 1))
  exact congrArg Except.ok (Out.eq_of_st this)
theorem step_done (σ : State Reverse []) :
    TLoop.step (loopBody σ.H) (loopGuard σ.H) (after σ L S h (L.length / 2)) =
      .inr (.ok (after σ L S h (L.length / 2))) := by
  have := guard_eval σ L.length (L.length / 2) h (by omega)
    (store (part L (L.length / 2)) S (by rw [part_length]; exact h))
  rw [decide_eq_false (Nat.lt_irrefl _)] at this
  unfold TLoop.step; rw [show loopGuard σ.H (after σ L S h (L.length / 2)) = _ from this]
/-- `i` turns lead from the entry to `after … i`. -/
theorem turns (σ : State Reverse []) : (i : Nat) → i ≤ L.length / 2 →
    ∀ m, TLoop.iterN (loopBody σ.H) (loopGuard σ.H) (i + m) (after σ L S h 0) =
      TLoop.iterN (loopBody σ.H) (loopGuard σ.H) m (after σ L S h i)
  | 0, _, m => by rw [Nat.zero_add]
  | i + 1, hi, m => by
    rw [show i + 1 + m = i + (m + 1) by omega, turns σ i (by omega), TLoop.iterN,
      step_turn σ i (by omega)]

/-- **The loop from turn `i`** ends, returning, at turn `n / 2`: by induction on `n / 2 - i`
(`TLoop.iterN_of_steps`). -/
theorem loop_from (σ : State Reverse []) (m : Nat) : ∀ i, i ≤ L.length / 2 → L.length / 2 - i = m →
    TLoop.run (loopBody σ.H) (loopGuard σ.H) (after σ L S h i) =
      .ok (after σ L S h (L.length / 2)) :=
  fun i h1 h2 => TLoop.run_of_iterN
    (TLoop.iterN_of_steps (after σ L S h) _ (step_turn σ) (step_done σ) m i (by omega))

/-- **The relation to the entry storage** after `i` turns: the slots below `i` and from `n - i`
(`n` the length) are the entry's mirrored, all others are the entry's; the length is kept. -/
theorem relation (σ : State Reverse []) (hs : σ.storage = store L S h) (i : Nat)
    (hi : i ≤ L.length / 2) :
    ∃ o, TLoop.iterN (loopBody σ.H) (loopGuard σ.H) i (after σ L S h 0) = .inl o ∧
      o.st.storage.len arr = σ.storage.len arr ∧ ∀ k, k < 2 ^ 256 → o.st.storage.find (cell k) =
        if k < i ∨ L.length - i ≤ k ∧ k < L.length then σ.storage.find (cell (L.length - 1 - k))
        else σ.storage.find (cell k) := by
  refine ⟨_, turns σ i hi 0, ?_, fun k hk => ?_⟩
  · rw [hs]; exact congrArg some (Subtype.ext (congrArg Int.ofNat (part_length L i)))
  show (store (part L i) S _).find _ = _
  rw [hs, find_slot hk, find_slot hk, find_slot (by omega), List.getElem?_append, part_length,
    part_slot]
  by_cases h1 : k < L.length
  · simp only [h1, if_true, and_true, List.getElem?_append_left h1,
      List.getElem?_append_left (show L.length - 1 - k < L.length by omega)]
  · rw [if_neg h1, if_neg (by omega), List.getElem?_append_right (by omega)]

/-! ## The body -/
/-- The body of `reverse()`. -/
abbrev body : Prog Reverse [] Locals := call_part% 2 reverseCall

/-- The body returns, `values` reversed and nothing else changed. -/
theorem reverse_run (σ : State Reverse []) (hs : σ.storage = store L S h) :
    ∃ o, Prog.run σ body = .ok o ∧ o.st.drop body.ext =
      σ.withStorage (store L.reverse S (by rw [List.length_reverse]; exact h)) := by
  have e2 : Stmt.run (σ.push (t := .val .uint) (w 0)) (.declLocal .uint (.fresh "se" 2)
      (some (.len values rfl))) = .ok ⟨(after σ L S h 0).st, List.prefix_refl _⟩ := by
    show (do
      let v ← (do let m ← TRes.ofOpt (σ.storage.len (.ofRoot "values" rfl)); pure m : TRes _)
      pure (⟨(σ.push (t := .val .uint) (w 0)).push (t := .val .uint) v, List.prefix_refl _⟩ :
        Out Reverse σ.H Locals) : TRes _) = _
    rw [show σ.storage.len (.ofRoot "values" rfl) = some (w L.length) by rw [hs, w_eq h]; rfl]
    show Except.ok (Out.mk _ _) = _
    congr 2; unfold after head; simp only [part_zero, ← hs]; rfl
  have e1 : Stmt.run σ (.declLocal .uint (.fresh "se" 1) (some (.simple (.lit 0 rfl)))) =
      .ok ⟨σ.push (t := .val .uint) (w 0), List.prefix_refl _⟩ := by
    rw [w_eq (Nat.two_pow_pos _)]; rfl
  refine ⟨_, (Prog.run_cons_ok e1).trans (congrArg _ ((Prog.run_cons_ok e2).trans (congrArg _
      (Prog.run_cons_ok ((Stmt.run_loop ..).trans
        (loop_from (h := h) σ _ 0 (Nat.zero_le _) rfl)))))), ?_⟩
  show σ.withStorage (store (part L (L.length / 2)) S _) = _; simp only [part_half]

/-- **`reverse` always returns**: no index, subtraction or increment reverts. -/
theorem reverse_returns (σ : State Reverse []) : ∃ o, Prog.run σ body = .ok o := by
  obtain ⟨L, S, h, hs⟩ := store_eta σ.storage
  exact (reverse_run σ hs).imp fun _ => And.left

/-- **`values` is the only root written**, at its elements only: the two assignments of a turn.
Every other place and the rest of the state but the body's locals are kept. -/
theorem only_values {σ : State Reverse []} {o : Out Reverse σ.H Locals}
    (h : Prog.run σ body = .ok o) :
    LoopFrames.Keeps σ { store := [⟨_, .index (.arr .dyn) (.root "values" rfl) .any⟩,
      ⟨_, .index (.arr .dyn) (.root "values" rfl) .any⟩] } σ o.st :=
  (Prog.run_foot body rfl (LoopFrames.Rep.start σ) (.refl σ) h).1

/-! ## The specification -/
/-- The port's two `ensures`. -/
abbrev ens : Fml Reverse Olds := cdlIn![old, oldNet]{
  find(storage, values.length) = find(old, values.length) ∧
    (∀ uint j; (j < find(storage, values.length) →
      find(storage, values[j]) = find(old, values[find(old, values.length) - 1 - j]))) }
/-- The frame: the contract has no other root to name (`store_eta`, `only_values`), so it says that
the slots past the length and the ledger are kept. -/
abbrev frame : Fml Reverse Olds := cdlIn![old, oldNet]{
  (∀ uint k; (find(old, values.length) <= k → find(storage, values[k]) = find(old, values[k]))) ∧
  (∀ uint a; net(a) = net(oldNet, a)) }
theorem obs_length : (store L S h).obs.len (.ref arr) = L.length := rfl
theorem obs_cell {k : Nat} (hk : k < 2 ^ 256) :
    (store L S h).obs.word (.ref (cell k)) = SVal.wordOf (L ++ S)[k]? := by
  rw [Decide.obs_word_ref_find, find_slot hk]
theorem word_eq (j : PrimTy.uint.Denote) : ∃ k, k < 2 ^ 256 ∧ j = w k := by
  have := of_decide_eq_true j.2
  refine ⟨j.1.toNat, by omega, Subtype.ext ?_⟩
  rw [uintOfNat_val (by omega)]; omega
theorem lenW_w {n : Nat} (hn : n < 2 ^ 256) : lenW n = some (w n) := by
  rw [w_eq hn]; exact dif_pos hn
/-- Both hold where `values` is the snapshot's reversed. -/
theorem ens_holds (τ : State Reverse Olds) (hs : τ.storage = store L.reverse S (by simpa using h))
    (ho : TEnv.get (.there .here) τ.env = store L S h) (hn : TEnv.get .here τ.env = τ.net) :
    holds τ (.and ens frame) := by
  obtain ⟨st, H, hp, ⟨nt, old, ⟨⟩⟩, net, sb, tx⟩ := τ
  change st = _ at hs; change old = _ at ho; change nt = net at hn
  subst hs ho hn
  refine ⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_, fun a => ?_⟩
  · exact congrArg lenW List.length_reverse
  · obtain ⟨k, hk, rfl⟩ := word_eq j
    have hj : (lenW ((store L.reverse S (by simpa using h)).obs.len (.ref arr))).bind
      (fun b => some (decide ((w k).val < b.val))) = some true := hj
    rw [obs_length, List.length_reverse, lenW_w h, Option.bind_some, Option.some.injEq,
      decide_eq_true_eq, uintOfNat_val hk, uintOfNat_val h, Int.ofNat_lt] at hj
    show some ((store L.reverse S _).obs.word (.ref (cell k))) = some ((store L S h).obs.word
      (.ref ⟨"values", rfl, .at ((((lenW ((store L S h).obs.len (.ref arr))).bind fun a =>
        PrimTy.ofInt? .uint (a.val - ((1 : Nat) : Int))).bind fun a =>
          PrimTy.ofInt? .uint (a.val - (w k).val)).getD (PrimTy.dflt .uint)) .nil⟩))
    rw [obs_length, lenW_w h, Option.bind_some, uintOfNat_val h, sub_w h (by omega),
      Option.bind_some, uintOfNat_val (by omega), uintOfNat_val hk, sub_w (by omega) (by omega),
      Option.getD_some, obs_cell hk, obs_cell (by omega), List.getElem?_append_left (by simpa using hj),
      List.getElem?_append_left (by omega), List.getElem?_reverse hj]
  · obtain ⟨k, hk, rfl⟩ := word_eq j
    have hj : (lenW ((store L S h).obs.len (.ref arr))).bind
      (fun b => some (decide (b.val ≤ (w k).val))) = some true := hj
    rw [obs_length, lenW_w h, Option.bind_some, Option.some.injEq,
      decide_eq_true_eq, uintOfNat_val hk, uintOfNat_val h, Int.ofNat_le] at hj
    show some ((store L.reverse S _).obs.word (.ref (cell k))) =
      some ((store L S h).obs.word (.ref (cell k)))
    rw [obs_cell hk, obs_cell hk, List.getElem?_append_right (by simpa using hj),
      List.getElem?_append_right hj, List.length_reverse]
  · exact congrArg some (decide_eq_true rfl)

/-- `requires true; ensures values.length == \old(values.length); ensures \forall uint j;
j < values.length -> values[j] == \old(values[values.length - 1 - j]); assignable values;` of
`reverse()`, for a call in any context `Γ`. -/
theorem reverse_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) body cdlIn![]{ true } ens frame := by
  refine ⟨fun σ _ => ?_, fun _ h => absurd trivial h⟩
  obtain ⟨L, S, h, hs⟩ := store_eta σ.storage
  obtain ⟨o, ho, hd⟩ := reverse_run σ hs
  show Modality.afterRunTR _ _ ((Prog.run σ body).map _)
  rw [ho]; refine ⟨?_, nofun⟩
  show holds (State.withOlds [] σ.net σ.storage (o.st.drop body.ext)) _
  rw [hd]; exact ens_holds (h := h) _ rfl hs rfl

/-- **The port's target holds**: validity (`⊨ᶠ`), not the derivation `⊢ spec!{ reverse }` a census
row reads. -/
theorem correctnessTarget_valid : ⊨ᶠ correctnessTarget := by
  unfold correctnessTarget
  have h {Γ : Ctx} : TotalSpec (CallRet.rets (Γ := Γ) .nil) (call_part% 2 reverseCall)
      cdlIn![]{ true } ens frame := ⟨(reverse_total (Γ := Γ)).normal, (reverse_total (Γ := Γ)).revert⟩
  total_contract .nonpayable h
  · sol_symex; sol_close
  · sol_symex; intro σ _
    refine Iff.mpr (Upd.afterT_lands_iff (g := σ.globG)
      (τ := σ.withEnv (Δ := [.old]) (σ.storage, σ.env)) ?_ _ _) ?_
    · exact ⟨rfl, rfl, fun | .here => rfl | .there j => rfl⟩
    refine Iff.mpr (Upd.afterT_lands_iff (g := State.globG _)
      (τ := State.snap (σ.withEnv (Δ := [.old]) (σ.storage, σ.env))) ?_ _ _) ?_
    · exact ⟨rfl, rfl, fun | .here => rfl | .there .here => rfl | .there (.there j) => rfl⟩
    intro st nt sb h
    refine Iff.mpr (Upd.afterT_lands_iff (g := State.globG _)
      (τ := State.withEnv (Δ := [.old]) (State.havoc _ st nt sb) (σ.storage, σ.env)) ?_ _ _) ?_
    · exact ⟨rfl, rfl, fun | .here => rfl | .there j => rfl⟩
    exact ⟨h.1.1, fun j hj => h.1.2 j hj⟩

/-! ## Two calls, and the control -/
/-- `reverse();` as a statement. -/
abbrev call {Γ : Ctx} : Stmt Reverse Γ Γ := .call "reverse" .nil .none body

/-- The call returns to its caller, `values` reversed. -/
theorem call_run {Γ : Ctx} (σ : State Reverse Γ) (hs : σ.storage = store L S h) :
    Stmt.run σ call = .ok ⟨σ.withStorage (store L.reverse S (by rw [List.length_reverse]; exact h)),
      List.prefix_refl _⟩ := by
  obtain ⟨o, ho, hd⟩ := reverse_run (σ.withEnv (Δ := []) ()) hs
  obtain ⟨⟨st, H, hp, env, nt, sb, tx⟩, ext⟩ := o
  simp only [State.drop, State.withStorage, State.withEnv, State.mk.injEq] at hd
  obtain ⟨rfl, rfl, hp', -, rfl, rfl, rfl⟩ := hd
  cases hp'; show ((Prog.run (σ.withEnv (Δ := []) ()) body).bind fun o => _) = _
  rw [ho]
  show Except.ok (Out.mk (State.withEnv _ (TEnv.wk _ Γ σ.env)) _) = _; congr 2; rw [TEnv.wk_self]; rfl

/-- **An involution**: `reverse(); reverse();` returns in the state it started from. -/
theorem two_calls {Γ : Ctx} (σ : State Reverse Γ) :
    Prog.run σ (.cons call (.cons call .nil)) = .ok ⟨σ, List.prefix_refl _⟩ := by
  obtain ⟨L, S, h, hs⟩ := store_eta σ.storage
  have h' : L.reverse.length < 2 ^ 256 := by rw [List.length_reverse]; exact h
  refine (run_two (call_run σ hs) (call_run (L := L.reverse) (S := S) (h := h') _ rfl)).trans ?_
  congr 2; simp only [List.reverse_reverse]; show σ.withStorage (store L S _) = σ
  rw [← hs]; rfl

/-- **Control**: `reverse()` on `[1, 2, 3]` leaves `[3, 2, 1]`: the ends are exchanged, the middle
element stays. -/
theorem three (σ : State Reverse [])
    (hs : σ.storage = store [.prim (w 1), .prim (w 2), .prim (w 3)] [] (by decide)) :
    ∃ o, Stmt.run σ call = .ok o ∧ o.st.storage.len arr = some (w 3) ∧
      o.st.storage.find (cell 0) = some (.prim (w 3)) ∧
      o.st.storage.find (cell 1) = σ.storage.find (cell 1) ∧
      o.st.storage.find (cell 2) = some (.prim (w 1)) := by
  refine ⟨_, call_run σ hs, ?_⟩; rw [hs]
  have p (k : Nat) (hk : k < 3) : k < 2 ^ 256 := by omega
  refine ⟨by rw [w_eq (show 3 < 2 ^ 256 by omega)]; rfl, (find_slot (p 0 (by decide))).trans rfl, ?_,
    (find_slot (p 2 (by decide))).trans rfl⟩
  show (store _ _ _).find _ = _; rw [find_slot (p 1 (by decide)), find_slot (p 1 (by decide))]; rfl

-- Every statement rests on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``swap_effect, ``mirror_eval, ``slot_resolves, ``loop_from, ``relation,
      ``reverse_returns, ``only_values, ``reverse_total, ``correctnessTarget_valid, ``two_calls, ``three] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.Reverse
