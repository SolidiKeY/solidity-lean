import Solidity.Examples.Stress.RewardAccumulator.Steps

/-! # Accrual keeps the invariant

`updatePool` and `massUpdatePools`, on the imported program. -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum
open Solidity.Examples.SumInvariants.Accounting (checked)
attribute [local semireducible] Path.append Path.index
attribute [local irreducible] bsum
variable {Γ : Ctx} {σ : State RA Γ}

/-- An accrual: pool `p` gets `r`, spread over its stake. -/
theorem Inv.accrue {n s t} (h : Inv n s) {p : Word} {r : Int} (hr : 0 ≤ r)
    (acc_p : acc t p = acc s p + r * PREC / staked s p) (acc_q : ∀ q, q ≠ p → acc t q = acc s q)
    (hs : staked t = staked s) (ha : amount t = amount s) (hd : debt t = debt s)
    (hc : count t = count s) (hp : paid t = paid s) (he : emitted t = emitted s + r) : Inv n t := by
  have hst : 0 ≤ staked s p := staked_nonneg s p
  have q0 : 0 ≤ r * PREC / staked s p := Int.ediv_nonneg (Int.mul_nonneg hr (Int.le_of_lt PREC_pos)) hst
  have am (q a) : 0 ≤ amount s q a := amount_nonneg s q a
  have row : ∀ q a, q ≠ p → owed t q a = owed s q a := fun q a hq => by
    unfold owed; rw [ha, hd, acc_q q hq]
  have at_p : ∀ a, owed t p a = owed s p a + r * PREC / staked s p * amount s p a := fun a => by
    unfold owed; rw [ha, hd, acc_p, Int.mul_add, Int.mul_comm (r * PREC / staked s p)]; omega
  refine ⟨fun q => by rw [ha, hs]; exact h.amounts q, fun q hq => by rw [hs]; exact h.fresh q (hc ▸ hq),
    fun q a => ?_, ?_⟩
  · by_cases e : q = p
    · subst e; rw [at_p]; exact Int.add_nonneg (h.solvent _ _) (Int.mul_nonneg q0 (am _ _))
    · rw [row q a e]; exact h.solvent _ _
  · have e := wsum_replace (f := fun q => wsum (owed s q)) (g := fun q => wsum (owed t q)) (k := p)
      fun q hq => congrArg wsum (funext fun a => row q a hq)
    have e' := wsum_linear at_p
    have b : r * PREC / staked s p * wsum (amount s p) ≤ r * PREC :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (h.amounts p) q0) ((by first | exact Int.ediv_mul_le _ (by omega) | (rcases Int.lt_or_eq_of_le hst with h0 | h0; exact Int.ediv_mul_le _ (by omega); rw [← h0, Int.mul_zero]; exact Int.mul_nonneg hr (Int.le_of_lt PREC_pos))))
    have := h.total
    rw [e, hp, he, Int.mul_add, Int.mul_comm PREC r]; dsimp only; rw [e']
    clear e e' at_p row acc_q; sum_omega
/-- `X t = X s` across the write `h`, for a cell of `X` the write misses. -/
scoped macro "untouched " h:term : tactic => `(tactic|
  (first | funext p a | funext p | skip
   first | unfold acc | unfold staked | unfold amount | unfold debt | unfold emitted | unfold paid
   refine read_frame ?_ $h
   first | (apply root_apart; simp only [poolCell, positionCell, SRef.ofRoot]; decide) | (apply pool_apart; right; decide) | (apply position_apart; right; right; decide)))
/-- `updatePool` with nothing to pay out. -/
theorem accrue_none {n s t p v} (h : Inv n s) (live : p.val < count s)
    (h3 : s.save (poolCell p "lastRewardTime" rfl) v = some t) : Inv n t ∧ p.val < count t :=
  have c := count_pool h3
  ⟨h.congr (by untouched h3) (by untouched h3) (by untouched h3) (by untouched h3) (by untouched h3) (by untouched h3) c, c ▸ live⟩
/-- `updatePool` with a reward: its three writes. -/
theorem accrue_saves {n s s1 s2 t} {p em ac r x m k y : Word} {v} (h : Inv n s) (live : p.val < count s)
    (h1 : s.save (.ofRoot "totalEmitted" rfl) (.prim em) = some s1)
    (hem : em.val = readWord s (.ofRoot "totalEmitted" rfl) + r.val)
    (h2 : s1.save (poolCell p "accRewardPerShare" rfl) (.prim ac) = some s2)
    (hac : ac.val = readWord s1 (poolCell p "accRewardPerShare" rfl) + x.val)
    (hx : y.val ≠ 0 ∧ x.val = m.val / y.val) (hm : m.val = r.val * k.val) (hk : k.val = 1000000000000)
    (hy : y.val = readWord s1 (poolCell p "totalStaked" rfl))
    (h3 : s2.save (poolCell p "lastRewardTime" rfl) v = some t) : Inv n t ∧ p.val < count t := by
  refine accrue_none ?_ ?_ h3
  · refine h.accrue (p := p) (r := r.val) (PrimTy.uint_nonneg _) ?_ (fun q hq => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · have e : acc s1 = acc s := by untouched h1
      have e' : staked s1 = staked s := by untouched h1
      rw [← e, ← e']; unfold acc staked; rw [read_save h2, hac, hx.2, hm, hk, hy]; unfold PREC; rfl
    · refine Eq.trans ?_ (congrFun (show acc s1 = acc s by untouched h1) q)
      unfold acc; exact read_frame (pool_apart (.inl (Ne.symm hq))) h2
    · exact Eq.trans (by untouched h2) (show staked s1 = staked s by untouched h1)
    · exact Eq.trans (by untouched h2) (show amount s1 = amount s by untouched h1)
    · exact Eq.trans (by untouched h2) (show debt s1 = debt s by untouched h1)
    · rw [count_pool h2, count_root h1 (by decide)]
    · exact Eq.trans (by untouched h2) (show paid s1 = paid s by untouched h1)
    · refine Eq.trans (show emitted s2 = emitted s1 by untouched h2) ?_
      unfold emitted; rw [read_save h1, hem]
  · rw [count_pool h2, count_root h1 (by decide)]; exact live
/-- Walk the body of `updatePool(pid)`, inlined wherever it is called: the invariant is kept, the pool exists. -/
scoped macro "update_pool " n:ident s:term:max hi:ident p:ident : tactic => `(tactic| (
     apply seq; apply declV; intro v hv; cases hv
     apply seq; apply iteV
     · intro _; apply seq; apply declV; intro _ _; apply seq; exact halts
     intro hlen; apply MappingSum.done
     replace hlen := lenV hlen
     apply seq; apply declRef; intro r hr; cases poolV hr; clear hr
     apply seq; apply iteV
     · intro _; apply MappingSum.done; apply MappingSum.done
       exact ⟨$hi, hlen, rfl⟩
     intro _; apply seq; apply iteV
     · intro hc
       apply seq; apply declRef; intro r hr; cases hr
       apply seq; apply decl; intro _
       apply seq; apply callV; intro a ha; clear ha
       refine weaken (Q := fun t => Inv $n t.storage ∧ Subtype.val $p < count t.storage ∧ t.tx = State.tx $s) ?_ ?_
       · apply seq; apply iteV
         · intro _; apply seq; apply localWrite; intro v; apply MappingSum.done; apply MappingSum.done
           exact ⟨$hi, hlen, rfl⟩
         intro _; apply seq; apply decl; intro _; apply seq; apply localWrite; intro _; apply MappingSum.done
         apply MappingSum.done; exact ⟨$hi, hlen, rfl⟩
       clear $hi hlen; intro u ⟨$hi, hlen, hx⟩ e
       apply seq; apply opRoot; intro x em s1 hx' hem h1; cases hx'
       apply seq; apply declV; intro _ h; cases h
       apply seq; refine opField (p := poolCell $p "accRewardPerShare" rfl) (hl := ?_) ?_; rfl; intro x ac s2 hx' hac h2
       apply seq; apply decl; intro _; apply MappingSum.done
       apply seq; refine assignV (p := poolCell $p "lastRewardTime" rfl) (hl := ?_) ?_; rfl; intro _ s3 _ h3
       apply MappingSum.done; apply MappingSum.done
       obtain ⟨m, y, hm, hy, hd⟩ := numV (.inr (.inr (.inr (.inl rfl)))) hx'
       obtain ⟨m1, m2, hm1, hm2, hm⟩ := numV (.inr (.inr (.inl rfl))) hm
       cases hm1; cases hm2
       replace hy := readV (p := poolCell $p "totalStaked" rfl) hy rfl
       have := accrue_saves $hi hlen h1 (checked hem) h2 (checked hac) (divV hd) (checked hm) (by rfl) hy h3
       exact ⟨this.1, this.2, hx⟩
     intro _; apply MappingSum.done
     apply seq; refine assignV (p := poolCell $p "lastRewardTime" rfl) (hl := ?_) ?_; rfl; intro _ s3 _ h3
     apply MappingSum.done; apply MappingSum.done
     have := accrue_none $hi hlen h3
     exact ⟨this.1, this.2, rfl⟩))
def updateBody := part%[sumCall[RA]{ updatePool }] body
/-- The body of `updatePool` from any state: the pool exists, and the invariant is kept. -/
theorem update_run {n : Int} (σ : State RA [.val .uint]) (hi : Inv n σ.storage) :
    After σ updateBody.runC fun t => Inv n t.storage ∧ σ.env.1.val < count t.storage ∧ t.tx = σ.tx := by
  obtain ⟨st, H, hp, ⟨pid, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [updateBody, Prog.runC, Stmt.runC]
  update_pool n (⟨st, H, hp, ⟨pid, ()⟩, net, sb, tx⟩ : State RA [.val .uint]) hi pid
theorem updatePool_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ updatePool } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a _
  exact weaken (update_run _ hi) fun t ht _ => MappingSum.done ht.1
def massBody := part%[sumCall[RA]{ massUpdatePools }] body
/-- The body of `massUpdatePools`: the loop keeps the invariant. -/
theorem mass_run {n : Int} (σ : State RA []) (hi : Inv n σ.storage) : After σ massBody.runC fun t => Inv n t.storage := by
  apply seq; simp only [Stmt.runC]; apply decl; intro _
  apply seq; simp only [Stmt.runC]; apply decl; intro _
  apply seq; simp only [Stmt.runC]; refine weaken (loopV (R := fun t => Inv n t.storage) hi ?_) fun t h => MappingSum.done h
  intro τ hi
  apply seq; apply callV; intro a _
  refine weaken (update_run _ hi) fun t ht _ => ?_
  apply seq; simp only [Stmt.runC]; apply localWrite; intro _
  apply MappingSum.done; exact ht.1
theorem massUpdatePools_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ massUpdatePools } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a _
  exact weaken (mass_run _ hi) fun t ht _ => MappingSum.done ht
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.updatePool_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms updatePool_inv
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.massUpdatePools_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms massUpdatePools_inv
end Solidity.Examples.Stress.RewardAccumulator
