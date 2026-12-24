import Solidity.Examples.Stress.RewardAccumulator.Exit
import Solidity.Theory.Typed.Obs.Ops

/-! # Deployment and the owner's functions keep the invariant -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum
open Solidity.Examples.SumInvariants.Accounting (checked)
attribute [local semireducible] Path.append Path.index
attribute [local irreducible] bsum
variable {Γ : Ctx} {σ : State RA Γ}

theorem setPaused_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ setPaused } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; quiet_assign "paused" hi; apply MappingSum.done; exact hi
theorem transferOwnership_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ transferOwnership } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; quiet_assign "pendingOwner" hi; apply MappingSum.done; exact hi
theorem acceptOwnership_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ acceptOwnership } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; quiet_assign "owner" hi
  apply seq; simp only [Stmt.runC]; apply deleteV
  intro _ _ s1 hp h1; cases hp; apply MappingSum.done; exact hi.quiet (Pays.root h1 (by decide))
theorem setRewardPerSecond_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ setRewardPerSecond } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard
  apply seq; apply callV; intro a _
  refine weaken (mass_run _ hi) fun t hi _ => ?_
  quiet_assign "rewardPerSecond" hi; apply MappingSum.done; exact hi
/-- A write to a pool's `allocPoint`: nothing the property reads. -/
theorem Pays.pool {s t : St} {p : Word} {f hf v} (h : s.save (poolCell p f hf) v = some t)
    (hr : f ≠ "accRewardPerShare" ∧ f ≠ "totalStaked") : Pays 0 s t :=
  ⟨by funext q; unfold acc; exact read_frame (pool_apart (.inr hr.1)) h,
   by funext q; unfold staked; exact read_frame (pool_apart (.inr hr.2)) h,
   by untouched h, by untouched h, by untouched h, count_pool h, by rw [Int.add_zero]; untouched h⟩
/-- An assignment, with the cell it wrote. -/
theorem assignR {P : PrimTy} {l : Loc RA Γ (.prim P)} {e : Val RA Γ P} {R : State RA Γ → Prop}
    (h : ∀ p v t, l.resolveT σ = .ok p → σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he; exact h p v t hp (TRes.ofOpt_ok ht)
theorem setPool_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ setPool } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard
  apply seq; simp only [Stmt.runC]; apply decl; intro _
  past_guard
  apply seq; apply callV; intro a _
  refine weaken (mass_run _ hi) fun t hi _ => ?_
  quiet_assign "totalAllocPoint" hi
  apply seq; simp only [Stmt.runC]; apply assignR; intro p v t hp h
  obtain ⟨_, hq, hp⟩ := tbind_ok_inv hp; cases poolV hq; cases hp
  apply MappingSum.done; exact hi.quiet (Pays.pool h (by decide))
theorem constructor_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ «constructor» } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; quiet_assign "rewardToken" hi; quiet_assign "rewardPerSecond" hi; quiet_assign "owner" hi
  apply MappingSum.done; exact hi
/-- The storage a deployment starts from. -/
theorem init_inv : Inv 0 (Storage.init RA) := by
  have pool (p f hf) : readWord (Storage.init RA) (poolCell p f hf) = 0 := by
    unfold readWord Storage.find Storage.init poolCell; dsimp only
    rw [SFields.dflt_get, SVal.dflt_array, SVal.find_at, SVec.toList_nil, SList.toList_nil]; rfl
  have pos (p u f hf) : readWord (Storage.init RA) (positionCell p u f hf) = 0 := by
    unfold readWord Storage.find Storage.init positionCell; dsimp only
    rw [SFields.dflt_get, SVal.dflt_map, SVal.find_key, SMap.toList_nil]; dsimp only [Semantics.lookupBy]
    rw [SVal.dflt_map, SVal.find_key, SMap.toList_nil]; dsimp only [Semantics.lookupBy]
    rw [SVal.dflt_struct, SVal.find_field, SFields.dflt_get]; rfl
  have root (r h) : readWord (Storage.init RA) (.ofRoot r h) = 0 := by
    unfold readWord Storage.find Storage.init SRef.ofRoot; dsimp only
    rw [SFields.dflt_get]; rfl
  have am (p) : amount (Storage.init RA) p = fun _ => 0 := by funext a; unfold amount; exact pos ..
  have st (p) : staked (Storage.init RA) p = 0 := by unfold staked; exact pool ..
  have ow (p) : owed (Storage.init RA) p = fun _ => 0 := by
    funext a; unfold owed; rw [am, show debt (Storage.init RA) p a = 0 by unfold debt; exact pos ..]
    rw [Int.zero_mul, Int.mul_zero]; rfl
  refine ⟨fun p => ?_, fun p _ => st p, fun p a => by rw [ow]; exact Int.le_refl _, ?_⟩
  · rw [am, st, wsum_zero]; exact Int.le_refl _
  · simp only [ow, wsum_zero]
    unfold paid emitted; rw [root, root]; simp only [Int.mul_zero, Int.add_zero]; exact Int.le_refl _
/-- An append moves no other element of a dynamic array, live or stale. -/
theorem pushed_get {α : Type} (e s : List α) (x : α) {i : Nat} (h : i ≠ e.length) :
    ((e ++ [x]) ++ s.tail)[i]? = (e ++ s)[i]? := by
  rcases Nat.lt_or_ge i e.length with h1 | h1
  · rw [List.append_assoc, List.getElem?_append_left h1, List.getElem?_append_left h1]
  · rw [List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_right h1]
    obtain ⟨k, hk⟩ : ∃ k, i - e.length = k + 1 := ⟨i - e.length - 1, by omega⟩
    rw [hk]; cases s <;> simp
/-- What `pools.push` does to the property: one more pool, and no other cell moves. -/
theorem pushed {s t : St} {val} (h : s.push poolsRef val = some t) :
    ∃ v, s.save poolsRef v = some t ∧ count t = count s + 1 ∧
      ∀ (p : Word) f hf, p.val ≠ count s → readWord t (poolCell p f hf) = readWord s (poolCell p f hf) := by
  obtain ⟨n, e, sh, hn, x, h', hf, _, hs⟩ := Storage.push_some h
  have ht := Storage.find_save_same hs
  have c : count s = n := by unfold count Storage.len; rw [hf]; rfl
  refine ⟨_, hs, ?_, fun p f hf' hp => ?_⟩
  · rw [c]; unfold count Storage.len; rw [ht]
    show ((e.toList ++ [x]).length : Int) = _; rw [List.length_append, SVec.length_toList]; rfl
  · have hl : p.val.toNat ≠ e.toList.length := by
      have := (word_bounds p).1; rw [SVec.length_toList]; omega
    have tl : (pushSlot (.ref (.struct poolName)) sh.toList).2 = sh.toList.tail := by cases sh.toList <;> rfl
    unfold readWord
    rw [show poolCell p f hf' = poolsRef.append (.at p (.field hf' .nil)) from rfl, Storage.find_append, Storage.find_append, ht, hf]
    simp only [Option.bind_some]
    rw [SVal.find_at, SVal.find_at, SVec.toList_ofList, SList.toList_ofList, tl, pushed_get _ _ _ hl]
/-- A new pool has no positions, so it owes nothing. -/
theorem Inv.push {n s t} {val} (h : Inv n s) (hs : s.push poolsRef val = some t) : Inv n t := by
  obtain ⟨v, hv, hc, frame⟩ := pushed hs
  have pos : amount t = amount s := by funext p a; unfold amount; exact read_frame (root_apart (by simp only [poolsRef, SRef.ofRoot, positionCell]; decide)) hv
  have dbt : debt t = debt s := by funext p a; unfold debt; exact read_frame (root_apart (by simp only [poolsRef, SRef.ofRoot, positionCell]; decide)) hv
  have em : emitted t = emitted s := by unfold emitted; exact read_frame (root_apart (by simp only [poolsRef, SRef.ofRoot]; decide)) hv
  have pd : paid t = paid s := by unfold paid; exact read_frame (root_apart (by simp only [poolsRef, SRef.ofRoot]; decide)) hv
  have none (p : Word) (hp : count s ≤ p.val) (a) : amount s p a = 0 := by
    have := le_wsum (amount_nonneg s p) a; have := h.amounts p; rw [h.fresh p hp] at this
    have := amount_nonneg s p a; omega
  have row (p a) : owed t p a = owed s p a := by
    unfold owed; rw [pos, dbt]
    by_cases e : p.val = count s
    · rw [none p (by omega), Int.zero_mul, Int.zero_mul]
    · rw [show acc t p = acc s p by unfold acc; exact frame p _ _ e]
  have ow : owed t = owed s := funext fun p => funext (row p)
  refine ⟨fun p => ?_, fun p hp => ?_, by rw [ow]; exact h.solvent, by rw [ow, em, pd]; exact h.total⟩
  · rw [pos]
    by_cases e : p.val = count s
    · rw [show amount s p = fun _ => 0 from funext (none p (by omega)), wsum_zero]; exact staked_nonneg t p
    · rw [show staked t p = staked s p by unfold staked; exact frame p _ _ e]; exact h.amounts p
  · rw [show staked t p = staked s p by unfold staked; exact frame p _ _ (by omega)]; exact h.fresh p (by omega)
/-- A write to memory. -/
theorem memV {T : Ty} {l : MLoc RA Γ T} {r : MSrc RA Γ T} {R : State RA Γ → Prop} (h : ∀ hp, R (σ.withHeap hp)) :
    After σ (TRun.assignMem l r) R := by
  intro o hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨hp, _, he⟩ := tbind_ok_inv hr; cases he; exact h hp
/-- A push to a storage array. -/
theorem pushV {E : Ty} {b : SPath RA Γ (.array E)} {v : Src RA Γ E} {R : State RA Γ → Prop}
    (h : ∀ p val t, b.resolveT σ = .ok p → σ.storage.push p val = some t → R (σ.withStorage t)) :
    After σ (TRun.push b (some v)) R := by
  intro o hr; obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr; obtain ⟨x, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨_, e, hr⟩ := tbind_ok_inv hr; cases e
  by_cases f : σ.storage.full p = true
  · dsimp only at hr; rw [if_pos f] at hr; cases hr
  · dsimp only at hr; rw [if_neg f] at hr; obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h p _ t hp (TRes.ofOpt_ok ht)
theorem addPool_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ addPool } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; past_guard
  apply seq; apply callV; intro a _
  refine weaken (mass_run _ hi) fun t hi _ => ?_
  apply seq; simp only [Stmt.runC]; apply opRoot; intro _ _ s1 _ _ h1
  replace hi := Inv.quiet hi (Pays.root h1 (by decide)); clear h1
  apply seq; simp only [Stmt.runC]; intro o ho; cases ho
  iterate 5 (apply seq; simp only [Stmt.runC]; apply memV; intro _)
  apply seq; simp only [Stmt.runC]; apply pushV; intro p val t hp h; cases hp
  apply seq; simp only [Stmt.runC]; apply decl; intro _; apply MappingSum.done
  exact hi.push h
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.constructor_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_inv
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.addPool_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms addPool_inv
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.setPool_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPool_inv
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.setRewardPerSecond_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setRewardPerSecond_inv
end Solidity.Examples.Stress.RewardAccumulator
