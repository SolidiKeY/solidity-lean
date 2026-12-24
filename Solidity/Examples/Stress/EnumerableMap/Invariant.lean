import Solidity.Examples.Stress.EnumerableMap
import Solidity.Examples.Stress.EnumerableMap.Model
import Solidity.Examples.Stress.EnumerableMap.Steps
import Solidity.Examples.SumInvariants.Operations

/-!
# The contract-wide property of the enumerable map

`*_run`: each committed external call does to the keys, the index and the values what the operation of
`Model.lean` does, `clear` with its loop included; the other calls leave these three alone. `Reach` is the storages those
calls reach from the constructor, `reach` that each is linked and holds the map the calls describe.
Hence `keys_distinct`, `index_inverts` and `get_last`.

A step starts from any state with the storage the last one left, so sender, arguments and balances are
free. `keys` and the getter of `owner`, which write nothing, are not steps: `sumCall` takes the program from the
specification, which the front end refuses for a function that returns a reference (`Blockers.lean`). The proofs go through the runs, since the closer does not
instantiate a quantified invariant at an array read (`Blockers.lean`).
-/
namespace Solidity.Examples.Stress.EnumerableMap.Invariant
open MappingSum SumInvariants
open SumInvariants.ERC721Ownership (read_key read_root assign erase)
open SumInvariants.ERC721Ownership renaming declare → keepLocal
open SumInvariants.PaymentSplitter (called read_ok assignLocal assignValue weaken)
attribute [local semireducible] Path.append Path.index

/-- What the storage holds. -/
abbrev ix : MapSlot EnumerableMap := ⟨"_index", rfl⟩
abbrev vals : MapSlot EnumerableMap := ⟨"_values", rfl⟩
abbrev arr : SRef EnumerableMap (.array (.prim .uint)) := .ofRoot "_keys" rfl
def model (s : Storage EnumerableMap) : Model :=
  ⟨elems s arr, fun a => readWord s (ix.cell a), fun a => readWord s (vals.cell a)⟩
section Writes
variable {s t : Storage EnumerableMap} {k v : Word}
theorem model_index (h : s.save (ix.cell k) (.prim v) = some t) :
    model t = { model s with index := upd (model s).index k v.val } := by
  unfold model upd; congr 1
  · exact elems_frame (r := arr) (show "_index" ≠ "_keys" by decide) h
  · funext a; dsimp only; split
    · subst_vars; exact read_save h
    · exact read_key (Ne.symm ‹_›) h
  · funext a; exact read_root (show "_index" ≠ "_values" by decide) h
theorem model_value (h : s.save (vals.cell k) (.prim v) = some t) : model t = (model s).put k v.val := by
  unfold model Model.put upd; congr 1
  · exact elems_frame (r := arr) (show "_values" ≠ "_keys" by decide) h
  · funext a; exact read_root (show "_values" ≠ "_index" by decide) h
  · funext a; dsimp only; split
    · subst_vars; exact read_save h
    · exact read_key (Ne.symm ‹_›) h
theorem model_keys {T : Ty} {r : SRef EnumerableMap T} {x : SVal T} (hr : r.root = "_keys")
    (h : s.save r x = some t) : model t = { model s with keys := elems t arr } := by
  unfold model; congr 1
  · funext a; exact read_root (by rw [hr]; exact (show "_keys" ≠ "_index" by decide)) h
  · funext a; exact read_root (by rw [hr]; exact (show "_keys" ≠ "_values" by decide)) h
theorem model_push (h : (s.push arr fun _ => some (.prim v)) = some t) :
    model t = { model s with keys := (model s).keys ++ [v] } := by
  obtain ⟨⟨y, hy⟩, e⟩ := elems_push h; rw [model_keys rfl hy, e]; rfl
theorem model_pop (h : s.pop false arr = some t) : model t = { model s with keys := (model s).keys.dropLast } := by
  obtain ⟨⟨y, hy⟩, e⟩ := elems_pop h; rw [model_keys rfl hy, e]; rfl
theorem model_delete (h : s.delete arr = some t) : model t = { model s with keys := [] } := by
  obtain ⟨⟨y, hy⟩, e⟩ := elems_delete h; rw [model_keys rfl hy, e]
theorem model_owner {r : SRef EnumerableMap (.prim .uint)} (hr : r.root = "owner") (h : s.save r (.prim v) = some t) :
    model t = model s := by
  unfold model; congr 1
  · exact elems_frame (r := arr) (by rw [hr]; exact (show "owner" ≠ "_keys" by decide)) h
  · funext a; exact read_root (by rw [hr]; exact (show "owner" ≠ "_index" by decide)) h
  · funext a; exact read_root (by rw [hr]; exact (show "owner" ≠ "_values" by decide)) h
end Writes

theorem set_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ set } = .ok o) :
    model o.st.storage = (model σ.storage).set σ.env.2.2.1 σ.env.2.1.val := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; apply called; intro a ha; cases ha
  apply seq; apply only; intro _
  apply seq; apply assignLocal; intro b hb
  obtain ⟨x, y, hx, hy, rfl⟩ := compare hb; cases hy
  have ex : x.val = (model σ.storage).index σ.env.2.2.1 := by
    have := read_ok (r := ix.cell σ.env.2.2.1) (h := hx) rfl; exact this
  apply seq; apply cond
  · intro hc
    have hc : (model σ.storage).index σ.env.2.2.1 = 0 := by rw [← ex]; exact of_decide_eq_true (Except.ok.inj hc)
    apply seq; refine pushWord (r := arr) rfl ?_; intro v t hv h1; cases hv
    apply seq; refine assignValue (r := ix.cell σ.env.2.2.1) rfl ?_; intro n u hn h2
    have en := len_ok (r := arr) rfl hn
    apply MappingSum.done
    apply seq; refine assignValue (r := vals.cell σ.env.2.2.1) rfl ?_; intro w z hw h3; cases hw
    apply MappingSum.done; intro _; apply seq; apply assignLocal; intro _ _; apply MappingSum.done
    have e1 : model t = { model σ.storage with keys := (model σ.storage).keys ++ [σ.env.2.2.1] } := model_push h1
    have e2 : model u = { model t with index := upd (model t).index σ.env.2.2.1 n.val } := model_index h2
    have e3 : model z = (model u).put σ.env.2.2.1 σ.env.2.1.val := model_value h3
    have en : n.val = (model t).keys.length := en
    show model z = _
    rw [e3, e2, en, e1]; unfold Model.set; rw [if_pos hc]; simp [Model.put]
  · intro hc
    have hc : (model σ.storage).index σ.env.2.2.1 ≠ 0 := by rw [← ex]; exact of_decide_eq_false (Except.ok.inj hc)
    apply MappingSum.done
    apply seq; refine assignValue (r := vals.cell σ.env.2.2.1) rfl ?_; intro w z hw h3; cases hw
    apply MappingSum.done; intro _; apply seq; apply assignLocal; intro _ _; apply MappingSum.done
    show model z = _
    rw [model_value h3]; unfold Model.set; rw [if_neg hc]; rfl

theorem remove_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ remove } = .ok o) :
    model o.st.storage = (model σ.storage).remove σ.env.2.1 := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; apply called; intro a ha; cases ha
  apply seq; apply only; intro _
  apply seq; apply keepLocal; intro p hp
  have ep : p.val = (model σ.storage).index σ.env.2.1 := by
    have := read_ok (r := ix.cell σ.env.2.1) (h := hp) rfl; exact this
  apply seq; apply cond
  · intro hc
    apply seq; apply assignLocal; intro _ _; apply MappingSum.done
    apply MappingSum.done; intro _; apply seq; apply assignLocal; intro _ _; apply MappingSum.done
    have hc : (model σ.storage).index σ.env.2.1 = 0 := by rw [← ep]; exact of_decide_eq_true (Except.ok.inj hc)
    show model σ.storage = _
    unfold Model.remove; rw [if_pos hc]
  · intro hc
    have hc : (model σ.storage).index σ.env.2.1 ≠ 0 := by rw [← ep]; exact of_decide_eq_false (Except.ok.inj hc)
    apply seq; apply keepLocal; intro _ _; apply seq; apply keepLocal; intro n hn
    have en := len_ok (r := arr) rfl hn
    have en : n.val = (model σ.storage).keys.length := en
    have pos : 0 < p.val := by have := (word_bounds p).1; omega
    apply seq
    refine weaken (Q := fun t => model t.storage =
      (if p.val = n.val then model σ.storage else (model σ.storage).swap p.val) ∧
      Simple.evalT t (.local (.there (.there (.there (.there .here))))) = σ.env.2.1) ?_ ?_
    · apply cond
      · intro hd
        apply seq; apply keepLocal; intro l hl
        obtain ⟨k, hk, hl⟩ := read_at (r := arr) rfl hl
        have hl : (model σ.storage).keys[k.val.toNat]? = some l := hl
        have ln := (List.getElem?_eq_some_iff.1 hl).1
        have hk := pred_ok hk (n := n) rfl (by omega)
        apply seq; refine assignAt (r := arr) rfl ?_; intro j v t hj hv h1 e1; cases hv
        have hj := pred_ok hj (n := p) rfl pos
        apply seq; refine assignValue (r := ix.cell l) rfl ?_; intro w u hw h2; cases hw
        apply MappingSum.done
        refine ⟨?_, rfl⟩
        have hd : p.val ≠ n.val := by
          obtain ⟨x, y, hx, hy, e⟩ := unequal hd; cases hx; cases hy; exact e.1 rfl
        have e1 : elems t arr = (model σ.storage).keys.set j.val.toNat l := e1
        have m1 : model t = { model σ.storage with keys := elems t arr } := model_keys rfl h1
        have m2 : model u = { model t with index := upd (model t).index l p.val } := model_index h2
        show model u = _
        rw [if_neg hd, m2, m1, e1, hj]; unfold Model.swap
        rw [List.getLast?_eq_getElem?, show (model σ.storage).keys.length - 1 = k.val.toNat by omega, hl]
      · intro hd
        have hd : p.val = n.val := by
          obtain ⟨x, y, hx, hy, e⟩ := unequal hd; cases hx; cases hy
          exact Classical.not_not.1 fun h => nomatch e.2 h
        apply MappingSum.done; exact ⟨by rw [if_pos hd]; rfl, rfl⟩
    · intro t ⟨em, ek⟩
      apply seq; refine popWord (r := arr) rfl ?_; intro u h1
      apply seq; refine eraseWord (r := ix.cell σ.env.2.1) (by rw [← ek]; rfl) ?_; intro v h2
      apply seq; refine eraseWord (r := vals.cell σ.env.2.1) (by rw [← ek]; rfl) ?_; intro w h3
      apply seq; apply assignLocal; intro _ _; apply MappingSum.done
      apply MappingSum.done; intro _; apply seq; apply assignLocal; intro _ _; apply MappingSum.done
      have m1 := model_pop h1; have m2 := model_index h2; have m3 := model_value h3
      show model w = _
      have m3 : model w = (model v).put σ.env.2.1 0 := m3
      have m2 : model v = { model u with index := upd (model u).index σ.env.2.1 0 } := m2
      have m1 : model u = { model t.storage with keys := (model t.storage).keys.dropLast } := m1
      rw [m3, m2, m1, em]; unfold Model.remove; rw [if_neg hc, ← ep, en]
      split <;> rfl

theorem wipe_succ {m : Model} {n : Nat} {k : Word} (h : m.keys[n]? = some k) :
    m.wipe (n + 1) = ⟨m.keys, upd (m.wipe n).index k 0, upd (m.wipe n).value k 0⟩ := by
  unfold Model.wipe upd; rw [List.take_add_one, h]; congr 1 <;> funext a <;> by_cases e : a = k <;> simp [e]
/-- The loop of `clear` in its `i`-th round, `n` keys in all. -/
def Wiped (m : Model) (n : Word) {Δ : Ctx} (t : State EnumerableMap (.val .uint :: .val .uint :: Δ)) : Prop :=
  t.env.2.1 = n ∧ 0 ≤ t.env.1.val ∧ t.env.1.val ≤ n.val ∧ model t.storage = m.wipe t.env.1.val.toNat
theorem clear_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ clear } = .ok o) :
    model o.st.storage = (model σ.storage).clear := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply called; intro a ha; cases ha
  apply seq; apply only; intro _
  apply seq; apply keepLocal; intro n hn
  have en := len_ok (r := arr) rfl hn
  have en : n.val = (model σ.storage).keys.length := en
  apply seq; apply keepLocal; intro z hz; cases hz
  apply seq
  refine weaken (loops (R := Wiped (model σ.storage) n) ⟨rfl, Int.le_refl _, (word_bounds n).1, ?_⟩ ?_) ?_
  · show model σ.storage = (model σ.storage).wipe 0
    unfold Model.wipe; simp
  · intro t ⟨h1, h2, h3, h4⟩ hc
    have hc : t.env.1.val < n.val := h1 ▸ (less hc).1 rfl
    apply seq; apply keepLocal; intro k hk
    obtain ⟨j, hj, hk⟩ := read_at (r := arr) rfl hk; cases hj
    have hk : (model t.storage).keys[t.env.1.val.toNat]? = some k := hk
    rw [h4] at hk
    apply seq; refine eraseWord (r := ix.cell k) rfl ?_; intro u hu
    apply seq; refine eraseWord (r := vals.cell k) rfl ?_; intro v hv
    apply seq; apply assignLocal; intro i hi; apply MappingSum.done
    have hi := succ_ok hi (n := t.env.1) rfl hc
    have m1 : model u = { model t.storage with index := upd (model t.storage).index k 0 } := model_index hu
    have m2 : model v = (model u).put k 0 := model_value hv
    refine ⟨h1, show 0 ≤ i.val by omega, show i.val ≤ n.val by omega,
      show model v = (model σ.storage).wipe i.val.toNat from ?_⟩
    rw [m2, m1, h4, show i.val.toNat = t.env.1.val.toNat + 1 by omega, wipe_succ (m := model σ.storage) hk]; rfl
  · intro t ⟨⟨h1, h2, h3, h4⟩, hc⟩
    have hc : ¬ t.env.1.val < n.val := fun h =>
      nomatch (less hc).2 (show t.env.1.val < t.env.2.1.val by rw [h1]; exact h)
    apply seq; refine eraseAt (r := arr) rfl ?_; intro u hu
    apply MappingSum.done; intro _; apply MappingSum.done
    have m1 : model u = { model t.storage with keys := [] } := model_delete hu
    show model u = _
    rw [m1, h4, show t.env.1.val.toNat = (model σ.storage).keys.length by omega]; rfl


theorem increase_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ increase } = .ok o) :
    (model σ.storage).index σ.env.2.2.1 ≠ 0 ∧ model o.st.storage =
      (model σ.storage).put σ.env.2.2.1 ((model σ.storage).value σ.env.2.2.1 + σ.env.2.1.val) := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => _ ∧ model t.storage = _)
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; apply called; intro a ha; cases ha
  apply seq; apply only; intro _
  apply seq; apply only; intro hc
  obtain ⟨x, y, hx, hy, e⟩ := compare hc; cases hy
  have ex : x.val = (model σ.storage).index σ.env.2.2.1 := by
    have := read_ok (r := ix.cell σ.env.2.2.1) (h := hx) rfl; exact this
  apply seq; refine Operations.mapOp (name := "_values") (hm := rfl) ?_; intro n t en ht
  apply seq; apply assignLocal; intro _ _; apply MappingSum.done
  intro _; apply seq; apply assignLocal; intro _ _; apply MappingSum.done
  refine ⟨by rw [← ex]; exact of_decide_eq_false e.symm, ?_⟩
  have m1 : model t = (model σ.storage).put σ.env.2.2.1 n.val := model_value ht
  have en : n.val = (model σ.storage).value σ.env.2.2.1 + σ.env.2.1.val := Accounting.checked en
  show model t = _; rw [m1, en]
theorem get_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ get } = .ok o) :
    (model σ.storage).lookup σ.env.2.1 = some o.st.env.1.val ∧ model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun (t : State _ (.val .uint :: _)) =>
    (model σ.storage).lookup σ.env.2.1 = some t.env.1.val ∧ model t.storage = _)
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; apply called; intro a ha; cases ha
  apply seq; apply only; intro hc
  obtain ⟨x, y, hx, hy, e⟩ := compare hc; cases hy
  have ex : x.val = (model σ.storage).index σ.env.2.1 := by
    have := read_ok (r := ix.cell σ.env.2.1) (h := hx) rfl; exact this
  apply seq; apply assignLocal; intro v hv; apply MappingSum.done
  intro _; apply seq; apply assignLocal; intro w hw; apply MappingSum.done
  have ev : v.val = (model σ.storage).value σ.env.2.1 := by
    have := read_ok (r := vals.cell σ.env.2.1) (h := hv) rfl; exact this
  cases hw; refine ⟨?_, rfl⟩
  show _ = some v.val
  have hn : x.val ≠ 0 := of_decide_eq_false e.symm
  unfold Model.lookup; rw [← ex, ev, if_neg hn]

/-- Walk a run that leaves the keys, the index and the values alone. -/
local macro "walk" : tactic => `(tactic| repeat' first
  | exact rfl | (intro o h; cases h; done) | (apply seq) | (apply decl; intro _) | (apply assignLocal; intro _ _)
  | (refine assignValue rfl ?_; intro _ _ _ h; have h := model_owner rfl h) | (apply called; intro a ha; cases ha)
  | (apply cond <;> intro _) | (apply MappingSum.done) | (intro (_ : _ <+: _)) | exact h)
theorem transfer_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ transferOwnership } = .ok o) :
    model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk
theorem tryGet_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ tryGet } = .ok o) :
    model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk
theorem getOr_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ getOr } = .ok o) :
    model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk
theorem contains_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ contains } = .ok o) :
    model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk
theorem length_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ length } = .ok o) :
    model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk
theorem at_run (σ) (o) (h : Prog.run σ sumCall[EnumerableMap]{ «at» } = .ok o) :
    model o.st.storage = model σ.storage := by
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk
theorem model_init : model (Storage.init EnumerableMap) = ⟨[], fun _ => 0, fun _ => 0⟩ := by
  unfold model; congr 1
  · unfold elems Storage.find Storage.init; dsimp only [arr, SRef.ofRoot]
    rw [SFields.dflt_get (rfl : EnumerableMap.rootType "_keys" = some (.array (.prim .uint))), SVal.dflt_array, SVal.find_nil]
    simp only [SVec.toList, List.map_nil]
  · funext a; exact SumInvariants.ERC721Ownership.read_init ix a
  · funext a; exact SumInvariants.ERC721Ownership.read_init vals a
theorem init_run (σ : State EnumerableMap [.val .uint]) (o) (h0 : σ.storage = Storage.init EnumerableMap)
    (h : Prog.run σ sumCall[EnumerableMap]{ constructor } = .ok o) :
    model o.st.storage = ⟨[], fun _ => 0, fun _ => 0⟩ := by
  rw [← model_init, ← h0]
  unfold Prog.run at h; rw [Prog.runR_eq] at h; revert o
  show After σ _ (fun t => model t.storage = _)
  simp only [Prog.runC, Stmt.runC]; walk

/-! ## The property -/
/-- One entry of a mathematical map replaced. -/
def bind (g : Word → Option Int) (k : Word) (x : Option Int) : Word → Option Int :=
  fun a => if a = k then x else g a
/-- The storages the contract can reach by committed external calls, each with the mathematical map the calls
so far describe: `set` and `increase` bind their key to the new value, `remove` and `clear` unbind. -/
inductive Reach : Storage EnumerableMap → (Word → Option Int) → Prop
  | deploy {σ o} : σ.storage = Storage.init EnumerableMap →
      Prog.run σ sumCall[EnumerableMap]{ constructor } = .ok o →
      Reach o.st.storage fun _ => none
  | set {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ set } = .ok o →
      Reach o.st.storage (bind g σ.env.2.2.1 (some σ.env.2.1.val))
  | increase {σ g o x} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ increase } = .ok o →
      g σ.env.2.2.1 = some x → Reach o.st.storage (bind g σ.env.2.2.1 (some (x + σ.env.2.1.val)))
  | remove {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ remove } = .ok o →
      Reach o.st.storage (bind g σ.env.2.1 none)
  | clear {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ clear } = .ok o →
      Reach o.st.storage fun _ => none
  | transferOwnership {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ transferOwnership } = .ok o →
      Reach o.st.storage g
  | get {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ get } = .ok o →
      Reach o.st.storage g
  | tryGet {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ tryGet } = .ok o →
      Reach o.st.storage g
  | getOr {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ getOr } = .ok o →
      Reach o.st.storage g
  | contains {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ contains } = .ok o →
      Reach o.st.storage g
  | length {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ length } = .ok o →
      Reach o.st.storage g
  | «at» {σ g o} : Reach σ.storage g → Prog.run σ sumCall[EnumerableMap]{ «at» } = .ok o →
      Reach o.st.storage g
/-- Every reachable storage is linked and holds the mathematical map. -/
theorem reach {s : Storage EnumerableMap} {g : Word → Option Int} (h : Reach s g) :
    (model s).Linked ∧ ∀ a, (model s).lookup a = g a := by
  induction h with
  | deploy h0 h => rw [init_run _ _ h0 h]; exact ⟨.empty, fun _ => rfl⟩
  | set _ h ih => rw [set_run _ _ h]; exact ⟨ih.1.set _ _, fun a => by rw [Model.lookup_set, ih.2]; rfl⟩
  | increase _ h hg ih =>
    obtain ⟨hk, h⟩ := increase_run _ _ h
    rw [h]; refine ⟨ih.1.put hk _, fun a => ?_⟩
    rw [← ih.2, Model.lookup, if_neg hk] at hg; cases hg
    rw [Model.lookup_put hk, ih.2]; rfl
  | remove _ h ih => rw [remove_run _ _ h]; exact ⟨ih.1.remove _, fun a => by
    rw [Model.lookup_remove ih.1, ih.2]; rfl⟩
  | clear _ h ih =>
    rw [clear_run _ _ h]; exact ⟨by rw [ih.1.clear_eq]; exact .empty, Model.lookup_clear ih.1⟩
  | get _ h ih => rw [(get_run _ _ h).2]; exact ih
  | transferOwnership _ h ih => rw [transfer_run _ _ h]; exact ih
  | tryGet _ h ih => rw [tryGet_run _ _ h]; exact ih
  | getOr _ h ih => rw [getOr_run _ _ h]; exact ih
  | contains _ h ih => rw [contains_run _ _ h]; exact ih
  | length _ h ih => rw [length_run _ _ h]; exact ih
  | «at» _ h ih => rw [at_run _ _ h]; exact ih
/-- `increase` commits only for a bound key, so its step in `Reach` loses no run. -/
theorem increase_bound {σ g o} (h : Reach σ.storage g)
    (hr : Prog.run σ sumCall[EnumerableMap]{ increase } = .ok o) : ∃ x, g σ.env.2.2.1 = some x :=
  ⟨_, by rw [← (reach h).2, Model.lookup, if_neg (increase_run _ _ hr).1]⟩
/-- `Reach` has a member: a deployment with owner 7 commits. -/
theorem deploys : ∃ s, Reach s fun _ => none := by
  let σ : State EnumerableMap [.val .uint] := { State.init EnumerableMap with env := (⟨7, by decide⟩, ()) }
  have h : (Prog.run σ sumCall[EnumerableMap]{ constructor }).isOk = true := by decide +kernel
  cases e : Prog.run σ sumCall[EnumerableMap]{ constructor } with
  | ok o => exact ⟨_, .deploy rfl e⟩
  | error => rw [e] at h; cases h
/-- The keys are distinct. -/
theorem keys_distinct {s g} (h : Reach s g) : (elems s arr).Nodup := (reach h).1.nodup
/-- The index inverts the key array: `_index[a] = n + 1` exactly when `_keys[n] = a`. -/
theorem index_inverts {s g} (h : Reach s g) (n : Nat) (a : Word) :
    (elems s arr)[n]? = some a ↔ readWord s (ix.cell a) = n + 1 := by
  have l := (reach h).1; refine ⟨l.index n a, fun e => ?_⟩
  obtain ⟨j, hj⟩ := l.key a (show readWord s (ix.cell a) ≠ 0 by omega)
  have : readWord s (ix.cell a) = j + 1 := l.index j a hj
  rw [show n = j by omega]; exact hj
/-- `get` returns the value last set, and commits only for a bound key. -/
theorem get_last {σ g o} (h : Reach σ.storage g) (hr : Prog.run σ sumCall[EnumerableMap]{ get } = .ok o) :
    g σ.env.2.1 = some o.st.env.1.val := by rw [← (reach h).2]; exact (get_run _ _ hr).1

/-- info: 'Solidity.Examples.Stress.EnumerableMap.Invariant.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach
/-- info: 'Solidity.Examples.Stress.EnumerableMap.Invariant.get_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_last
end Solidity.Examples.Stress.EnumerableMap.Invariant
