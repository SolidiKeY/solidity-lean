import Solidity.Examples.SumInvariants.ERC721Ownership
import Solidity.Examples.SumInvariants.PaymentSplitter
import Solidity.Examples.SumInvariants.Accounting

/-!
# Word arrays and continuation rules for the enumerable map

The live elements of a word array under `push`, `pop`, `delete` and an element write, and the rules that
step through a run and keep what a condition, a comparison or an unchecked `± 1` evaluated to.
They serve proofs about every storage the contract reaches.
-/
namespace Solidity.Examples.Stress.EnumerableMap.Invariant
open MappingSum SumInvariants
open SumInvariants.ERC721Ownership (read_key read_root assign erase)
open SumInvariants.ERC721Ownership renaming declare → keepLocal
open SumInvariants.PaymentSplitter (called read_ok assignLocal assignValue weaken)
attribute [local semireducible] Path.append Path.index

/-! ## The elements of a word array -/
section Arrays
variable {C : Contract} {s t : Storage C} {r : SRef C (.array (.prim .uint))}
/-- The live elements. -/
def elems (s : Storage C) (r : SRef C (.array (.prim .uint))) : List Word :=
  match s.find r with
  | some (.array e _ _) => e.toList.map SVal.view
  | none => []
theorem elems_frame {T : Ty} {q : SRef C T} {x : SVal T} (ne : q.root ≠ r.root) (h : s.save q x = some t) :
    elems t r = elems s r := by
  unfold elems; rw [Storage.find_save_frame _ h]
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
theorem elems_len {n : Word} (h : s.len r = some n) : n.val = (elems s r).length := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  cases h; unfold elems; rw [hv]; simp only [List.length_map, SVec.length_toList]; rfl
theorem elems_push {x : Word} (h : (s.push r fun _ => some (.prim x)) = some t) :
    (∃ y, s.save r y = some t) ∧ elems t r = elems s r ++ [x] := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h; cases hy
  split at h
  · refine ⟨⟨_, h⟩, ?_⟩; unfold elems; rw [Storage.find_save_same h, hv]
    simp only [SVec.toList_ofList, List.map_append, SVal.view_array]; rfl
  · cases h
theorem elems_pop {keep : Bool} (h : s.pop keep r = some t) :
    (∃ y, s.save r y = some t) ∧ elems t r = (elems s r).dropLast := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  dsimp only at h; split at h
  · cases h
  · refine ⟨⟨_, h⟩, ?_⟩; unfold elems; rw [Storage.find_save_same h, hv]
    simp only [SVec.toList_ofList, SVal.view_array, List.map_dropLast]
theorem elems_delete (h : s.delete r = some t) : (∃ y, s.save r y = some t) ∧ elems t r = [] := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  rw [SVal.defaultOf_array] at h; refine ⟨⟨_, h⟩, ?_⟩; unfold elems; rw [Storage.find_save_same h]
  simp only [SVec.toList, List.map_nil]
/-- A read in bounds. -/
theorem elems_read {i x : Word} (hc : s.checkIndex r (.arr .dyn) i = some ())
    (h : s.find (r.index (.arr .dyn) i) = some (.prim x)) : (elems s r)[i.val.toNat]? = some x := by
  obtain ⟨v, hv, hc⟩ := Storage.checkIndex_some hc
  cases v with | @array _ n e sh hn =>
  have hl : i.val.toNat < n := by
    by_cases hl : i.val.toNat < n
    · exact hl
    · cases (if_neg hl : (if i.val.toNat < n then some () else none) = none).symm.trans hc
  have he : i.val.toNat < e.toList.length := by rw [SVec.length_toList]; exact hl
  have h : (s.find r).bind (·.find (.at i .nil)) = some (.prim x) := (Storage.find_append ..).symm.trans h
  rw [hv] at h; change (SVal.array e sh hn).find (.at i .nil) = _ at h
  rw [SVal.find_at, List.getElem?_append_left he, List.getElem?_eq_getElem he] at h
  unfold elems; rw [hv]; simp only [List.getElem?_map, List.getElem?_eq_getElem he, Option.map_some]
  exact congrArg (Option.map SVal.view) h
/-- A write in bounds. -/
theorem elems_write {i x : Word} (hc : s.checkIndex r (.arr .dyn) i = some ())
    (h : s.save (r.index (.arr .dyn) i) (.prim x) = some t) :
    i.val.toNat < (elems s r).length ∧ elems t r = (elems s r).set i.val.toNat x := by
  obtain ⟨v, hv, hc⟩ := Storage.checkIndex_some hc
  cases v with | @array _ n e sh hn =>
  have hl : i.val.toNat < n := by
    by_cases hl : i.val.toNat < n
    · exact hl
    · cases (if_neg hl : (if i.val.toNat < n then some () else none) = none).symm.trans hc
  have he : i.val.toNat < e.toList.length := by rw [SVec.length_toList]; exact hl
  obtain ⟨x', hs, rfl⟩ := Storage.save_some h
  rw [SVal.save_eq_saveM] at hs
  obtain ⟨y, y', hy, hy', hx⟩ := SVal.saveM_append _ r.path (.at i .nil) _ hs
  have e1 : s.find r = some y := by rw [← hy, ← SVal.find_eq_findM]; rfl
  have e2 : Storage.find (s.set r.hroot x') r = some y' := by
    unfold Storage.find; rw [SFields.get_set_same, SVal.find_eq_findM]; exact SVal.findM_saveM _ _ _ hx
  rw [hv] at e1; cases e1
  simp only [SVal.saveM, List.getElem?_append_left he, List.getElem?_eq_getElem he, Option.bind_eq_bind,
    Option.bind_some, Option.some.injEq] at hy'
  subst hy'
  have hk : (e.toList ++ sh.toList).set i.val.toNat (.prim x) = e.toList.set i.val.toNat (.prim x) ++ sh.toList :=
    List.set_append_left _ _ he
  unfold elems; rw [e2, hv]
  simp only [List.length_map, SVec.toList_ofList, hk]
  refine ⟨he, ?_⟩
  rw [List.take_append_of_le_length (by simp [SVec.length_toList]),
    List.take_of_length_le (by simp [SVec.length_toList]),
    List.map_set]; rfl
end Arrays

/-! ## Continuation rules, continued from `Examples/SumInvariants` -/
section Rules
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {R : State C Γ → Prop}
/-- A conditional, its condition kept. -/
theorem cond {P : TStep C Γ Δ} {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {other : TStep C Γ Ξ}
    (yes : c.evalT σ = .ok (true : Bool) → After σ P (fun t => R (t.drop a)))
    (no : c.evalT σ = .ok (false : Bool) → After σ other (fun t => R (t.drop b))) :
    After σ (TRun.ite c a P b other) R := by
  intro o hr; obtain ⟨v, hv, h⟩ := tbind_ok_inv hr
  cases v <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
  · exact no hv x hx
  · exact yes hv x hx
/-- A guard that reverts, such as `onlyOwner`. -/
theorem only {c : Val C Γ .bool} {p : PrimTy} {e : Option (Val C Γ p)} {a : Ext Γ (.val p :: Γ)} {b : Ext Γ Γ}
    (h : c.evalT σ = .ok (false : Bool) → R (σ.drop b)) :
    After σ (TRun.ite c a (TRun.seq (TRun.declLocal p e) (TRun.seq (fun _ => .error .revert) TRun.nil)) b
      TRun.nil) R := by
  apply cond
  · intro _; apply seq; apply decl; intro _; apply seq; intro o h; cases h
  · intro hc; apply MappingSum.done; exact h hc
/-- `b.push(e)`, the word kept. -/
theorem pushWord {b : SPath C Γ (.array (.prim .uint))} {e : Val C Γ .uint} {r : SRef C (.array (.prim .uint))}
    (hb : b.resolveT σ = .ok r)
    (h : ∀ v t, e.evalT σ = .ok v → (σ.storage.push r fun _ => some (.prim v)) = some t →
      R (σ.withStorage t)) :
    After σ (TRun.push b (some (.val e))) R := by
  intro o hr; obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hb] at hr'; cases hr'
  obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, hx⟩ := tbind_ok_inv hx; cases hx
  obtain ⟨y, hy, hr⟩ := tbind_ok_inv hr; cases hy
  have hr : (if σ.storage.full r then .error .exhausted else do
      let st ← TRes.ofOpt (σ.storage.push r fun _ => some (.prim v))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H Γ)) = .ok o := by
    simpa only [SVal.strip_prim, Option.getD_some] using hr
  split at hr
  · cases hr
  · obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h v t hv (TRes.ofOpt_ok ht)
theorem popWord {b : SPath C Γ (.array (.prim .uint))} {r : SRef C (.array (.prim .uint))} (hb : b.resolveT σ = .ok r)
    (h : ∀ t, σ.storage.pop false r = some t → R (σ.withStorage t)) : After σ (TRun.pop b) R := by
  intro o hr; obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hb] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h t (TRes.ofOpt_ok ht)
theorem eraseAt {T : Ty} {l : Loc C Γ T} {r : SRef C T} (hl : l.resolveT σ = .ok r)
    (h : ∀ t, σ.storage.delete r = some t → R (σ.withStorage t)) : After σ (TRun.delete l) R := by
  intro o hr; obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h t (TRes.ofOpt_ok ht)
theorem len_ok {b : SPath C Γ (.array (.prim .uint))} {r : SRef C (.array (.prim .uint))} {v : Word}
    (hb : b.resolveT σ = .ok r) (h : (Val.len b rfl).evalT σ = .ok v) : v.val = (elems σ.storage r).length := by
  obtain ⟨r', hr', h⟩ := tbind_ok_inv h; rw [hb] at hr'; cases hr'
  obtain ⟨n, hn, h⟩ := tbind_ok_inv h; cases h; exact elems_len (TRes.ofOpt_ok hn)
/-- A comparison's value, both sides evaluated. -/
theorem compare {ha : BinOp.eqB.accepts .uint = true} {hq : BinOp.eqB.ret .uint = .bool} {a b : Val C Γ .uint}
    {v : Bool}
    (h : (Val.binop .eqB ha hq a b).evalT σ = .ok v) :
    ∃ x y : Word, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ v = decide (x.val = y.val) := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; obtain ⟨y, hy, h⟩ := tbind_ok_inv h
  exact ⟨x, y, hx, hy, (Except.ok.inj h).symm⟩
/-- `delete l` at a word whose place is known. -/
theorem eraseWord {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} (hl : l.resolveT σ = .ok r)
    (h : ∀ t, σ.storage.save r (.prim (PrimTy.dflt .uint)) = some t → R (σ.withStorage t)) :
    After σ (TRun.delete l) R :=
  erase fun r' t hr hs => by rw [hl] at hr; cases hr; exact h t hs
/-- An element read. -/
theorem read_at {b : SPath C Γ (.array (.prim .uint))} {i : Val C Γ .uint} {r : SRef C (.array (.prim .uint))}
    {x : Word} (hb : b.resolveT σ = .ok r) (h : (Val.read (.index (.arr .dyn) b i)).evalT σ = .ok x) :
    ∃ k : Word, i.evalT σ = .ok k ∧ (elems σ.storage r)[k.val.toNat]? = some x := by
  obtain ⟨q, hq, h⟩ := tbind_ok_inv h; obtain ⟨r', hr', hq⟩ := tbind_ok_inv hq; rw [hb] at hr'; cases hr'
  obtain ⟨k, hk, hq⟩ := tbind_ok_inv hq; obtain ⟨_, hc, hq⟩ := tbind_ok_inv hq; cases hq
  obtain ⟨v, hv, h⟩ := tbind_ok_inv h; cases h; cases v
  exact ⟨k, hk, elems_read (TRes.ofOpt_ok hc) (TRes.ofOpt_ok hv)⟩
/-- An element assigned. -/
theorem assignAt {b : SPath C Γ (.array (.prim .uint))} {i e : Val C Γ .uint} {r : SRef C (.array (.prim .uint))}
    (hb : b.resolveT σ = .ok r)
    (h : ∀ k v t, i.evalT σ = .ok k → e.evalT σ = .ok v →
      σ.storage.save (r.index (.arr .dyn) k) (.prim v) = some t →
      elems t r = (elems σ.storage r).set k.val.toNat v → R (σ.withStorage t)) :
    After σ (TRun.assign (.index (.arr .dyn) b i) (.val e)) R := by
  apply assign; intro q v t hq hv ht
  obtain ⟨r', hr', hq⟩ := tbind_ok_inv hq; rw [hb] at hr'; cases hr'
  obtain ⟨k, hk, hq⟩ := tbind_ok_inv hq; obtain ⟨_, hc, hq⟩ := tbind_ok_inv hq; cases hq
  exact h k v t hk hv ht (elems_write (TRes.ofOpt_ok hc) ht).2
/-- `last - 1` in an unchecked block, for a positive `last`. -/
theorem pred_ok {ha : BinOp.subW.accepts .uint = true} {hq : BinOp.subW.ret .uint = .uint} {a : Simple C Γ .uint}
    {h0 : PrimTy.uint.inRange 1 = true} {v n : Word}
    (h : (Val.binop .subW ha hq (.simple a) (.simple (.lit 1 h0))).evalT σ = .ok v) (e : a.evalT σ = n)
    (hp : 0 < n.val) : v.val = n.val - 1 := by
  subst e
  have hv : PrimTy.uint.ofInt? (((a.evalT σ).val - 1) % Semantics.uintBound) = some v := TRes.ofOpt_ok h
  have b := word_bounds (a.evalT σ)
  rw [Accounting.checked hv]
  exact Int.emod_eq_of_lt (by omega) (Int.lt_of_le_of_lt (Int.sub_le_self _ (by decide)) b.2)
theorem unequal {ha : BinOp.neB.accepts .uint = true} {hq : BinOp.neB.ret .uint = .bool} {a b : Val C Γ .uint}
    {v : Bool}
    (h : (Val.binop .neB ha hq a b).evalT σ = .ok v) :
    ∃ x y : Word, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ (v = true ↔ x.val ≠ y.val) := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; obtain ⟨y, hy, h⟩ := tbind_ok_inv h
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← (Except.ok.inj h : (!decide (x.val = y.val)) = v)]; simp
/-- `i + 1` in an unchecked block, below another word. -/
theorem succ_ok {ha : BinOp.addW.accepts .uint = true} {hq : BinOp.addW.ret .uint = .uint} {a : Simple C Γ .uint}
    {h0 : PrimTy.uint.inRange 1 = true} {v n m : Word}
    (h : (Val.binop .addW ha hq (.simple a) (.simple (.lit 1 h0))).evalT σ = .ok v) (e : a.evalT σ = n)
    (hp : n.val < m.val) : v.val = n.val + 1 := by
  subst e
  have hv : PrimTy.uint.ofInt? (((a.evalT σ).val + 1) % Semantics.uintBound) = some v := TRes.ofOpt_ok h
  have b := word_bounds (a.evalT σ); have b' := word_bounds m
  rw [Accounting.checked hv]; exact Int.emod_eq_of_lt (by omega) (Int.lt_of_le_of_lt hp b'.2)
/-- A loop's invariant over the locals too, and its condition false at the end. -/
theorem loops {Γ₁ : Ctx} {c : Val C Γ .bool} {ext : Ext Γ Γ₁} {body : TStep C Γ Γ₁} (hi : R σ)
    (h : ∀ t, R t → c.evalT t = .ok (true : Bool) → After t body fun u => R (u.drop ext)) :
    After σ (TRun.loop c ext body) fun t => R t ∧ c.evalT t = .ok (false : Bool) := by
  intro o hr; revert o
  apply TLoop.run_induct (P := fun o : Out C σ.H Γ => R o.st)
    (Q := fun r => ∀ o : Out C σ.H Γ, r = .ok o → R o.st ∧ c.evalT o.st = .ok (false : Bool)) hi
  · intro t ht; unfold TLoop.step; dsimp only
    cases hc : c.evalT t.st with
    | error e => dsimp only; intro o h; cases h
    | ok v =>
      cases v with
      | false => dsimp only; intro o h; cases h; exact ⟨ht, hc⟩
      | true =>
        dsimp only
        cases hb : body t.st with
        | error e => dsimp only [Except.map]; intro o h; cases h
        | ok u => dsimp only [Except.map]; exact h _ ht hc u hb
  · intro o h; cases h
theorem less {ha : BinOp.lt.accepts .uint = true} {hq : BinOp.lt.ret .uint = .bool} {a b : Simple C Γ .uint} {v : Bool}
    (h : (Val.binop .lt ha hq (.simple a) (.simple b)).evalT σ = .ok v) :
    v = true ↔ (a.evalT σ).val < (b.evalT σ).val := by
  rw [← (Except.ok.inj h : decide _ = v)]; exact decide_eq_true_iff
end Rules
end Solidity.Examples.Stress.EnumerableMap.Invariant
