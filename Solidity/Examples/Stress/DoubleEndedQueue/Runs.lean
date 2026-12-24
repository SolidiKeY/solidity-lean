import Solidity.Examples.Stress.DoubleEndedQueue.ListModel
import Solidity.Examples.Stress.DoubleEndedQueue.Push
import Solidity.Examples.Stress.DoubleEndedQueue.Pop
import Solidity.Examples.Stress.DoubleEndedQueue.Rest

/-!
# DoubleEndedQueue: what a committed call does to the list of items

`contents st` reads the queue's items, front first, out of a storage.  Each
theorem takes a run of a call that commits, from indices in the `int128`
range, and says how the list changed.  They follow from the proved
obligations (`spec_pushBack` and its kin) through the soundness of `⊢`
(`Proves.fmlValid`); no body is read again.  `Prog.run_frame` supplies that a
call leaves the caller's locals alone.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

abbrev Store := Storage DoubleEndedQueue

/-- `_begin`. -/
def front (st : Store) : Int :=
  (st.obs.word (.ref (SRef.ofRoot "_begin" rfl)) : PrimTy.int.Denote).val
/-- `_end`. -/
def back (st : Store) : Int :=
  (st.obs.word (.ref (SRef.ofRoot "_end" rfl)) : PrimTy.int.Denote).val
/-- `_data[k]`. -/
def slot (st : Store) (k : Int) : Int :=
  (st.obs.word (ObsLoc.app (.ref (SRef.ofRoot "_data" rfl))
    (Path.key (CloseS.intOf k) .nil)) : PrimTy.uint.Denote).val
/-- The items of the queue, front first. -/
def contents (st : Store) : List Int := items (front st) (back st) (slot st)
/-- The contract's invariant: both indices are `int128`s. -/
def Ok (st : Store) : Prop := In128 (front st) ∧ In128 (back st)

/-- The program an obligation is about. -/
def callOf {C : Contract} : {Γ : Ctx} → Fml C Γ → Option ((Γ : Ctx) × (Δ : Ctx) × Prog C Γ Δ)
  | _, .modal _ P _ _ => some ⟨_, _, P⟩
  | _, .imp _ φ | _, .all _ _ φ | _, .bind _ _ _ φ | _, .upd _ _ φ => callOf φ
  | _, _ => none

/-- A call with a `bytes32` argument, held by the local it is read from; the
other local is the obligation's snapshot `old`. -/
abbrev Call1 := Prog DoubleEndedQueue [.old, .val .uint] [.old, .val .uint]
/-- A call with a `bytes32` result, bound to the second local. -/
abbrev CallR := Prog DoubleEndedQueue [.old] [.val .uint, .val .uint, .old]

/-- `pushBack(value);` -/
def pushBackCall : Call1 := ((callOf spec!{ pushBack }).get rfl).2.2
/-- `pushFront(value);` -/
def pushFrontCall : Call1 := ((callOf spec!{ pushFront }).get rfl).2.2
/-- `result = popBack();` -/
def popBackCall : CallR := ((callOf spec!{ popBack }).get rfl).2.2
/-- `result = popFront();` -/
def popFrontCall : CallR := ((callOf spec!{ popFront }).get rfl).2.2
/-- `transferOwnership(newOwner);` -/
def transferCall : Call1 := ((callOf spec!{ transferOwnership }).get rfl).2.2
/-- `clear();` -/
def clearCall : Prog DoubleEndedQueue [.old] [.old] := ((callOf spec!{ clear }).get rfl).2.2

/-- An obligation with the snapshot `old`, read at a run that commits. -/
theorem read_spec {Γ Δ : Ctx} {σ : State DoubleEndedQueue Γ} {pre : Fml DoubleEndedQueue Γ}
    {P : Prog DoubleEndedQueue (.old :: Γ) Δ} {Q : Fml DoubleEndedQueue Δ} {o}
    (h : holds σ (.imp pre (.upd .box (Upd.nil.decl (.user "old") (.store (.app0 .storage)))
      (.modal .box P .nil Q))))
    (hr : Prog.run (σ.push (t := .old) σ.storage) P = .ok o) (hp : holds σ pre) : holds o.st Q := by
  have H : Modality.box.afterRunTR (holds · Q) (Prog.runFrames (σ.push (t := .old) σ.storage) P .nil) :=
    Upd.afterT.of_lands (h hp) (Upd.lands_decl (Upd.lands_nil σ) (.user "old")
      (r := .store (.app0 .storage)) (v := σ.storage) rfl)
  unfold Prog.runFrames at H
  rw [hr] at H
  exact H.1

/-- A call that writes no local of its caller leaves them all. -/
theorem local_kept {Γ Δ : Ctx} {σ : State DoubleEndedQueue Γ} {P : Prog DoubleEndedQueue Γ Δ} {o}
    (hr : Prog.run σ P = .ok o) (hw : Prog.within .nonpayable P = true)
    (h0 : Prog.writesAt 0 P = []) {t : LTy} (i : Idx Γ t) :
    HEq (TEnv.get i (TEnv.drop P.ext o.st.env)) (TEnv.get i σ.env) := by
  refine (Prog.run_frame P hw 0 hr).2 t i (Nat.zero_le _) ?_
  rw [h0]; exact fun h => nomatch h

/-- The clauses' checked `y + 1`, and its wrapped case, are one `wrap`. -/
theorem advanced {x : PrimTy.int.Denote} {y : Int} (hy : In128 y)
    (h : decide (y < 170141183460469231731687303715884105727) = true → some x =
      if -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ y + 1 ∧
        y + 1 < 57896044618658097711785492504343953926634992332820282019728792003956564819968
      then some (CloseS.intOf (y + 1)) else none)
    (hw : y = 170141183460469231731687303715884105727 →
      x.val = -170141183460469231731687303715884105728) : x.val = wrap (y + 1) := by
  unfold In128 at hy; unfold wrap
  by_cases c : y < 170141183460469231731687303715884105727
  · have h := h (decide_eq_true c)
    rw [if_pos (by omega)] at h
    rw [Option.some.inj h, CloseS.intOf_val (by simp only [Semantics.intBound]; omega)]; omega
  · rw [hw (by omega)]; omega

/-- The same of `y - 1`. -/
theorem retreated {x : PrimTy.int.Denote} {y : Int} (hy : In128 y)
    (h : decide (-170141183460469231731687303715884105728 < y) = true → some x =
      if -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ y - 1 ∧
        y - 1 < 57896044618658097711785492504343953926634992332820282019728792003956564819968
      then some (CloseS.intOf (y - 1)) else none)
    (hw : y = -170141183460469231731687303715884105728 →
      x.val = 170141183460469231731687303715884105727) : x.val = wrap (y - 1) := by
  unfold In128 at hy; unfold wrap
  by_cases c : -170141183460469231731687303715884105728 < y
  · have h := h (decide_eq_true c)
    rw [if_pos (by omega)] at h
    rw [Option.some.inj h, CloseS.intOf_val (by simp only [Semantics.intBound]; omega)]; omega
  · rw [hw (by omega)]; omega

/-- The invariant after a call, from its four clauses. -/
theorem ok_of {b e : Int} (h₁ : decide (-170141183460469231731687303715884105728 ≤ b) = true)
    (h₂ : decide (b ≤ 170141183460469231731687303715884105727) = true)
    (h₃ : decide (-170141183460469231731687303715884105728 ≤ e) = true)
    (h₄ : decide (e ≤ 170141183460469231731687303715884105727) = true) : In128 b ∧ In128 e := by
  have := of_decide_eq_true h₁; have := of_decide_eq_true h₂
  have := of_decide_eq_true h₃; have := of_decide_eq_true h₄
  unfold In128; omega

theorem slot_at (st : Store) (x : PrimTy.int.Denote) :
    (st.obs.word (ObsLoc.app (.ref (SRef.ofRoot "_data" rfl)) (Path.key x .nil)) :
      PrimTy.uint.Denote).val = slot st x.val := by
  unfold slot
  rw [show CloseS.intOf x.val = x from Subtype.ext (CloseS.intOf_val (CloseS.intRange x))]

theorem uint_le (x : PrimTy.uint.Denote) : x.val ≤
    115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
  have := CloseS.uintRange x; omega

theorem front_def (st : Store) :
    (st.obs.word (.ref (SRef.ofRoot "_begin" rfl)) : PrimTy.int.Denote).val = front st := rfl
theorem back_def (st : Store) :
    (st.obs.word (.ref (SRef.ofRoot "_end" rfl)) : PrimTy.int.Denote).val = back st := rfl

/-- What `old` and an argument hold after the call: what they held before. -/
theorem old_kept {Γ Δ : Ctx} {σ : State DoubleEndedQueue Γ} {τ : State DoubleEndedQueue Δ}
    {i : Idx Δ .old} (h : HEq (TEnv.get i τ.env) σ.storage) :
    Tm.denote τ (Tm.pvS i) = σ.storage.obs := congrArg Storage.obs (eq_of_heq h)

/-- Reads the formula in `h` as facts on integers. -/
macro "deque_read" "at " h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [holds, close_rw_s, CloseS.denote_find, CloseS.denote_storage,
      CloseS.denote_root, CloseS.denote_at, decide_eq_true_eq, slot_at, front_def, back_def, $ts,*] at $h:ident)

/-- The premises of an obligation: every value has its declared type, no
funds are sent, and the invariant. -/
macro "deque_entry" : tactic => `(tactic| (
  simp only [holds, close_rw_s, CloseS.denote_find, CloseS.denote_storage,
    CloseS.denote_root, CloseS.denote_at, decide_eq_true_eq, slot_at, front_def, back_def]
  repeat' (first | intro _ | apply And.intro)
  all_goals first
    | assumption
    | (refine decide_eq_true ?_
       first
         | (unfold In128 at *; omega)
         | exact (CloseS.uintRange _).1
         | exact uint_le _)))

/-- A `pushBack(value);` that commits puts `value` at the back of the list. -/
theorem run_pushBack {σ : State DoubleEndedQueue []} {v : PrimTy.uint.Denote} {o}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage)
    (hr : Prog.run ((σ.push (t := .val .uint) v).push (t := .old) σ.storage) pushBackCall = .ok o) :
    contents o.st.storage = contents σ.storage ++ [v.val] ∧ Ok o.st.storage := by
  obtain ⟨hb, he⟩ := hσ
  have H := read_spec (spec_pushBack.fmlValid σ v) hr (by deque_entry)
  have k0 := old_kept (σ := σ) (local_kept hr (by decide +kernel) (by decide +kernel) .here)
  have k1 : ∀ n : PrimTy.int.Denote, Tm.denote (o.st.push (t := .val .int) n) (Tm.pvS (.there .here)) =
    σ.storage.obs := fun _ => k0
  have kv : o.st.locV (.val .uint) (.there .here) = v :=
    eq_of_heq (local_kept hr (by decide +kernel) (by decide +kernel) (.there .here))
  deque_read at H [k0, k1, kv]
  obtain ⟨h₁, h₂, h₃, h₄, -, hv, hne, hup, hwr, -, hf, hs⟩ := H
  refine ⟨?_, ok_of h₁ h₂ h₃ h₄⟩
  have hw : back o.st.storage = _ := advanced he hup hwr
  rw [contents, hf, items_back hb he hw (hf ▸ hne) (fun k hk =>
    hs k (by unfold In128 at hk; omega) (by unfold In128 at hk; omega)), hv]
  rfl

/-- A `pushFront(value);` that commits puts `value` at the front of the list. -/
theorem run_pushFront {σ : State DoubleEndedQueue []} {v : PrimTy.uint.Denote} {o}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage)
    (hr : Prog.run ((σ.push (t := .val .uint) v).push (t := .old) σ.storage) pushFrontCall = .ok o) :
    contents o.st.storage = v.val :: contents σ.storage ∧ Ok o.st.storage := by
  obtain ⟨hb, he⟩ := hσ
  have H := read_spec (spec_pushFront.fmlValid σ v) hr (by deque_entry)
  have k0 := old_kept (σ := σ) (local_kept hr (by decide +kernel) (by decide +kernel) .here)
  have k1 : ∀ n : PrimTy.int.Denote, Tm.denote (o.st.push (t := .val .int) n) (Tm.pvS (.there .here)) =
    σ.storage.obs := fun _ => k0
  have kv : o.st.locV (.val .uint) (.there .here) = v :=
    eq_of_heq (local_kept hr (by decide +kernel) (by decide +kernel) (.there .here))
  deque_read at H [k0, k1, kv]
  obtain ⟨h₁, h₂, h₃, h₄, -, hv, hne, hdn, hwr, hs, hf, -⟩ := H
  refine ⟨?_, ok_of h₁ h₂ h₃ h₄⟩
  have hw : front o.st.storage = _ := retreated hb hdn hwr
  rw [contents, hf, items_front he hw (hf ▸ hne) (fun k hk =>
    hs k (by unfold In128 at hk; omega) (by unfold In128 at hk; omega)), hv]
  rfl

/-- A `result = popBack();` that commits takes `result` from the back of the list. -/
theorem run_popBack {σ : State DoubleEndedQueue []} {o}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage)
    (hr : Prog.run (σ.push (t := .old) σ.storage) popBackCall = .ok o) :
    contents σ.storage = contents o.st.storage ++ [(o.st.locV (.val .uint) (.there .here)).val] ∧
      Ok o.st.storage := by
  obtain ⟨hb, he⟩ := hσ
  have H := read_spec (spec_popBack.fmlValid σ) hr (by deque_entry)
  have k0 := old_kept (σ := σ) (i := .there (.there .here))
    (local_kept hr (by decide +kernel) (by decide +kernel) .here)
  have k1 : ∀ n : PrimTy.int.Denote, Tm.denote (o.st.push (t := .val .int) n)
    (Tm.pvS (.there (.there (.there .here)))) = σ.storage.obs := fun _ => k0
  deque_read at H [k0, k1]
  obtain ⟨h₁, h₂, h₃, h₄, -, hne, hdn, hwr, -, hk, hf, -⟩ := H
  have hOk := ok_of h₁ h₂ h₃ h₄
  refine ⟨?_, hOk⟩
  have hw := retreated he (fun c => (hdn c).1) (fun c => (hwr c).1)
  have hr : (o.st.locV (.val .uint) (.there .here)).val = slot σ.storage (back o.st.storage) := by
    by_cases c : -170141183460469231731687303715884105728 < back σ.storage
    · have hd := hdn (decide_eq_true c)
      rw [hd.2]
      unfold In128 at he
      rw [if_pos (by omega)] at hd ⊢
      rw [← Option.some.inj hd.1]; rfl
    · have hd := hwr (by unfold In128 at he; omega)
      rw [hd.2, hd.1]
  rw [hr, contents, contents, hf]
  exact items_back hb hOk.2 (by rw [show back o.st.storage = _ from hw]; unfold wrap In128 at *; omega) (Ne.symm hne)
    (fun k hk' hn => (hk k (by unfold In128 at hk'; omega) (by unfold In128 at hk'; omega) hn).symm)

/-- A `result = popFront();` that commits takes `result` from the front of the list. -/
theorem run_popFront {σ : State DoubleEndedQueue []} {o}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage)
    (hr : Prog.run (σ.push (t := .old) σ.storage) popFrontCall = .ok o) :
    contents σ.storage = (o.st.locV (.val .uint) (.there .here)).val :: contents o.st.storage ∧
      Ok o.st.storage := by
  obtain ⟨hb, he⟩ := hσ
  have H := read_spec (spec_popFront.fmlValid σ) hr (by deque_entry)
  have k0 := old_kept (σ := σ) (i := .there (.there .here))
    (local_kept hr (by decide +kernel) (by decide +kernel) .here)
  have k1 : ∀ n : PrimTy.int.Denote, Tm.denote (o.st.push (t := .val .int) n)
    (Tm.pvS (.there (.there (.there .here)))) = σ.storage.obs := fun _ => k0
  deque_read at H [k0, k1]
  obtain ⟨h₁, h₂, h₃, h₄, -, hne, hr, -, hup, hwr, -, hf, hk⟩ := H
  have hOk := ok_of h₁ h₂ h₃ h₄
  refine ⟨?_, hOk⟩
  have hw := advanced hb hup hwr
  rw [hr, contents, contents, hf]
  exact items_front he (by rw [show front o.st.storage = _ from hw]; unfold wrap In128 at *; omega) hne
    (fun k hk' hn => (hk k (by unfold In128 at hk'; omega) (by unfold In128 at hk'; omega) hn).symm)

/-- A `clear();` that commits leaves the empty list. -/
theorem run_clear {σ : State DoubleEndedQueue []} {o}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage)
    (hr : Prog.run (σ.push (t := .old) σ.storage) clearCall = .ok o) :
    contents o.st.storage = [] ∧ Ok o.st.storage := by
  obtain ⟨hb, he⟩ := hσ
  have H := read_spec (spec_clear.fmlValid σ) hr (by deque_entry)
  have k0 := old_kept (σ := σ) (i := .here)
    (local_kept hr (by decide +kernel) (by decide +kernel) .here)
  have k1 : ∀ n : PrimTy.int.Denote, Tm.denote (o.st.push (t := .val .int) n)
    (Tm.pvS (.there .here)) = σ.storage.obs := fun _ => k0
  deque_read at H [k0, k1]
  obtain ⟨h₁, h₂, h₃, h₄, -, hf, he, -⟩ := H
  exact ⟨items_empty _ (hf.trans he.symm), ok_of h₁ h₂ h₃ h₄⟩

/-- A `transferOwnership(newOwner);` that commits keeps the list. -/
theorem run_transferOwnership {σ : State DoubleEndedQueue []} {v : PrimTy.uint.Denote} {o}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage)
    (hr : Prog.run ((σ.push (t := .val .uint) v).push (t := .old) σ.storage) transferCall = .ok o) :
    contents o.st.storage = contents σ.storage ∧ Ok o.st.storage := by
  obtain ⟨hb, he⟩ := hσ
  have H := read_spec (spec_transferOwnership.fmlValid σ v) hr (by deque_entry)
  have k0 := old_kept (σ := σ) (local_kept hr (by decide +kernel) (by decide +kernel) .here)
  have k1 : ∀ n : PrimTy.int.Denote, Tm.denote (o.st.push (t := .val .int) n) (Tm.pvS (.there .here)) =
    σ.storage.obs := fun _ => k0
  have kv : o.st.locV (.val .uint) (.there .here) = v :=
    eq_of_heq (local_kept hr (by decide +kernel) (by decide +kernel) (.there .here))
  deque_read at H [k0, k1, kv]
  obtain ⟨h₁, h₂, h₃, h₄, -, -, -, hf, he, hs⟩ := H
  refine ⟨?_, ok_of h₁ h₂ h₃ h₄⟩
  rw [contents, contents, hf, he]
  exact List.map_congr_left fun i _ => hs _ (by unfold wrap; omega) (by unfold wrap; omega)

end Solidity.Examples.Stress.DoubleEndedQueue
