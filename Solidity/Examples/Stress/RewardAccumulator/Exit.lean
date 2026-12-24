import Solidity.Examples.Stress.RewardAccumulator.Stake

/-! # `harvest` and `emergencyWithdraw` keep the invariant

Neither changes a stake and rounds it: the count of stake changes stays. -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum
open Solidity.Examples.SumInvariants.Accounting (checked)
attribute [local semireducible] Path.append Path.index
attribute [local irreducible] bsum
variable {Γ : Ctx} {σ : State RA Γ}

/-- A settlement with no stake change: nothing is lost to rounding. -/
theorem resettle {n b e f p u} {D : Word} {w : Int} (h : Inv n b) (live : p.val < count b)
    (h3 : b.save (positionCell p u "rewardDebt" rfl) (.prim D) = some e)
    (hD : D.val = amount b p u * acc b p / PREC)
    (hw : w = amount b p u * acc b p / PREC - debt b p u) (k : Pays w e f) : Inv n f := by
  have a : amount f = amount b := k.hAmount.trans (by untouched h3)
  have X : acc f = acc b := k.hAcc.trans (by untouched h3)
  have S : staked f = staked b := k.hStaked.trans (by untouched h3)
  have DD : debt f p u = amount b p u * acc b p / PREC := by rw [k.hDebt]; unfold debt; rw [read_save h3, hD]
  have ow : owed f p u = amount b p u * acc b p - PREC * (amount b p u * acc b p / PREC) := by unfold owed; rw [a, X, DD]
  refine h.move (p := p) (u := u) (w := w) X (k.hCount.trans (count_position h3)) (k.hEmitted.trans (by untouched h3))
    ?_ (fun q _ => by rw [S]) live (fun q a' hq => ⟨by rw [a], ?_⟩) ?_ ?_ ?_
  · rw [S, a]; omega
  · rw [k.hDebt]; unfold debt
    exact read_frame (position_apart (hq.elim (fun h => .inl (Ne.symm h)) fun h => .inr (.inl (Ne.symm h)))) h3
  · rw [ow]; unfold PREC; omega
  · rw [k.hPaid]; exact congrArg (· + w) (by untouched h3)
  · rw [ow, hw]; unfold owed PREC; omega
/-- A read of `pools[i].f`. -/
theorem readPool {h i f hf} {v : Word} (hr : (Val.read (Loc.field (T := .prim .uint)
    (.loc (.index (.arr .dyn) (.loc (.root "pools" h)) (.simple i))) f hf)).evalT σ = .ok v) :
    v.val = readWord σ.storage (poolCell (i.evalT σ) f hf) := by
  obtain ⟨r, h1, h2⟩ := tbind_ok_inv hr
  obtain ⟨q, h3, h1⟩ := tbind_ok_inv h1; cases poolV h3; cases h1
  exact readV (l := .field (.loc (.index (.arr .dyn) (.loc (.root "pools" h)) (.simple i))) f hf) hr
    (by unfold Loc.resolveT; rw [h3]; rfl)
/-- A read of `positions[i][j].f`. -/
theorem readPosition {h i j f hf} {v : Word} (hr : (Val.read (Loc.field (T := .prim .uint)
    (.loc (Loc.index (V := .ref (.struct positionName)) .map
    (.loc (.index .map (.loc (.root "positions" h)) (.simple i))) (.simple j))) f hf)).evalT σ = .ok v) :
    v.val = readWord σ.storage (positionCell (i.evalT σ) (j.evalT σ) f hf) := by
  obtain ⟨r, h1, h2⟩ := tbind_ok_inv hr
  obtain ⟨q, h3, h1⟩ := tbind_ok_inv h1; cases positionV h3; cases h1
  exact readV hr (by unfold Loc.resolveT; rw [h3]; rfl)
def harvestRest := part%[sumCall[RA]{ harvest }] body 9
/-- `harvest` after its settlement. -/
theorem harvest_rest {n : Int} {st H net sb tx} {w ac pid : Word} (hp : Heap H) (hi : Inv n st)
    (live : pid.val < count st) (hw : w.val = amount st pid tx.msgSender * ac.val / PREC - debt st pid tx.msgSender)
    (hac : ac.val = acc st pid) : After (⟨st, H, hp, (w, ac, some (positionRef pid tx.msgSender), ac,
      some (positionRef pid tx.msgSender), pid, ()), net, sb, tx⟩ :
        State RA [.val .uint, .val .uint, R positionName, .val .uint, R positionName, .val .uint])
      harvestRest.runC fun t => Inv n t.storage := by
  simp only [harvestRest, Prog.runC, Stmt.runC]
  apply seq; apply declV; intro _ h; cases h
  apply seq; refine assignV (p := positionCell pid tx.msgSender "rewardDebt" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro D e' hD h3
  obtain ⟨m, _, hm, h, hD⟩ := numV (.inr (.inr (.inr (.inl rfl)))) hD; cases h
  obtain ⟨x, _, hx, h, hm⟩ := numV (.inr (.inr (.inl rfl))) hm; cases h
  replace hx := readV (p := positionCell pid tx.msgSender "amount" rfl) hx rfl
  have key := fun f k => resettle (f := f) (w := w.val) hi live h3
    (by rw [(divV hD).2, checked hm, hx]; rw [← hac]; unfold amount PREC; rfl)
    (by rw [← hac]; exact hw) k
  apply seq; apply callV; intro a ha; two_args ha
  refine weaken (pay_run _) ?_
  intro t ht _
  replace ht := key _ ht
  apply seq; refine assignV (p := .ofRoot "_entered" rfl) (hl := ?_) ?_; rfl; intro _ s1 _ h1
  apply MappingSum.done; exact ht.lock h1
def harvestTail := part%[sumCall[RA]{ harvest }] body 3
/-- `harvest` after `updatePool`. -/
theorem harvest_tail {n : Int} (σ : State RA [.val .uint]) (hi : Inv n σ.storage)
    (live : σ.env.1.val < count σ.storage) : After σ harvestTail.runC fun t => Inv n t.storage := by
  obtain ⟨st, H, hp, ⟨pid, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [harvestTail, Prog.runC, Stmt.runC]
  apply seq; apply declRef; intro r hr; cases positionV hr; clear hr
  apply seq; apply declV; intro ac hac
  replace hac : ac.val = readWord st (poolCell pid "accRewardPerShare" rfl) := readPool hac
  apply seq; apply declRef; intro r hr; cases hr
  apply seq; apply declV; intro _ h; cases h
  apply seq; apply decl; intro _
  settle_call pid tx.msgSender w hw
  exact harvest_rest (tx := tx) (w := w) (ac := ac) (pid := pid) _ hi live
    (by unfold amount debt; exact hw) (by unfold acc; exact hac)
theorem harvest_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ harvest } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  apply seq; apply iteV
  · intro _; apply seq; exact halts
  intro _; apply MappingSum.done
  apply seq; refine assignV (p := .ofRoot "_entered" rfl) (hl := ?_) ?_; rfl; intro _ s1 _ h1
  apply seq; apply callV; intro a ha
  obtain ⟨_, h0, ha⟩ := tbind_ok_inv ha; cases h0
  obtain ⟨_, hpid, ha⟩ := tbind_ok_inv ha; cases hpid; cases ha
  exact weaken (update_run _ (hi.lock h1)) fun u ⟨hi, live, _⟩ e => harvest_tail _ hi live
/-- A `delete` writes the default. -/
theorem deleteV {T : Ty} {l : Loc RA Γ T} {R : State RA Γ → Prop}
    (h : ∀ p x t, l.resolveT σ = .ok p → σ.storage.save p (SVal.defaultOf x) = some t → R (σ.withStorage t)) :
    After σ (TRun.delete l) R := by
  intro o hr; obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨x, _, hs⟩ := Option.bind_eq_some_iff.1 (TRes.ofOpt_ok ht); exact h p x t hp hs
/-- A deleted position reads 0. -/
theorem deleted {s c : St} {p u : Word} {x} (h : s.save (positionRef p u) (SVal.defaultOf x) = some c) (f hf) :
    readWord c (positionCell p u f hf) = 0 := by
  have e := (Storage.find_append c (positionRef p u) (.field hf .nil)).trans (by rw [Storage.find_save_same h, Option.bind_some])
  unfold readWord
  rw [show positionCell p u f hf = (positionRef p u).append (.field hf .nil) from rfl, e]
  cases x with | struct fs =>
  rw [SVal.defaultOf_struct, SVal.find_field, SFields.get_defaultOf]
  cases (fs.get hf) with | prim v => rw [SVal.defaultOf_prim]; rfl
/-- A deleted position and a cell of another. -/
theorem left_apart {p q a b : Word} {g hg} (h : p ≠ q ∨ a ≠ b) :
    Theory.diverges (positionRef p a).labels (positionCell q b g hg).labels = true := by
  unfold SRef.labels
  change Theory.diverges [.root "positions", .key ⟨.uint, p⟩, .key ⟨.uint, a⟩]
    [.root "positions", .key ⟨.uint, q⟩, .key ⟨.uint, b⟩, .field g] = true
  by_cases e : p = q <;> by_cases e' : a = b <;> simp_all [Theory.diverges]
/-- The two writes of `emergencyWithdraw`: the position gives up what it is owed. -/
theorem leave {n b c d p u x} {K : Word} (h : Inv n b) (live : p.val < count b)
    (h1 : b.save (positionRef p u) (SVal.defaultOf x) = some c)
    (h2 : c.save (poolCell p "totalStaked" rfl) (.prim K) = some d)
    (hK : K.val = readWord c (poolCell p "totalStaked" rfl) - amount b p u) : Inv n d := by
  have ne : (positionRef p u).root ≠ "pools" := by simp only [positionRef]; decide
  have a1 : acc d = acc b := Eq.trans (by untouched h2) (by funext q; unfold acc; exact read_frame (root_apart ne) h1)
  have s1 : staked c = staked b := by funext q; unfold staked; exact read_frame (root_apart ne) h1
  have m : amount d = amount c := by untouched h2
  have dd : debt d = debt c := by untouched h2
  have A : amount d p u = 0 := by rw [m]; unfold amount; exact deleted h1 _ _
  have D : debt d p u = 0 := by rw [dd]; unfold debt; exact deleted h1 _ _
  have ow : owed d p u = 0 := by unfold owed; rw [A, D, Int.zero_mul, Int.mul_zero]; rfl
  refine h.move (p := p) (u := u) (w := 0) a1 ((count_pool h2).trans (count_root h1 ne)) ?_ ?_ (fun q hq => ?_) live
    (fun q a hq => ⟨?_, ?_⟩) ?_ ?_ ?_
  · exact Eq.trans (by untouched h2) (by unfold emitted; exact read_frame (root_apart (by simp only [positionRef]; decide)) h1)
  · rw [A, ← s1]; unfold staked; rw [read_save h2, hK]; omega
  · rw [← s1]; unfold staked; exact read_frame (pool_apart (.inl (Ne.symm hq))) h2
  · rw [m]; unfold amount; exact read_frame (left_apart (hq.imp Ne.symm Ne.symm)) h1
  · rw [dd]; unfold debt; exact read_frame (left_apart (hq.imp Ne.symm Ne.symm)) h1
  · rw [ow]; exact Int.le_refl _
  · rw [Int.add_zero]
    exact Eq.trans (by untouched h2) (by unfold paid; exact read_frame (root_apart (by simp only [positionRef]; decide)) h1)
  · have := h.solvent p u; rw [ow]; omega
def leaveBody := part%[sumCall[RA]{ emergencyWithdraw }] body 2
/-- `emergencyWithdraw` past its reentrancy guard. -/
theorem leave_run {n : Int} (σ : State RA [.val .uint]) (hi : Inv n σ.storage) :
    After σ leaveBody.runC fun t => Inv n t.storage := by
  obtain ⟨st, H, hp, ⟨pid, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [leaveBody, Prog.runC, Stmt.runC]
  apply seq; apply declV; intro _ h; cases h
  apply seq; apply iteV
  · intro _; apply seq; apply decl; intro _; apply seq; exact halts
  intro live; apply MappingSum.done; replace live := lenV live
  apply seq; apply declRef; intro r hr; cases poolV hr; clear hr
  apply seq; apply declV; intro amt ha
  replace ha : amt.val = readWord st (positionCell pid tx.msgSender "amount" rfl) := readPosition ha
  apply seq; apply deleteV; intro p x c hq h1; cases positionL hq
  apply seq; refine opField (p := poolCell pid "totalStaked" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro _ K d hx2 hK h2; cases hx2
  replace hi := leave hi live h1 h2 (by unfold amount; exact (checked hK).trans (congrArg (_ - ·) ha))
  apply seq; apply decl; intro _
  apply seq; token_call
  apply seq; refine assignV (p := .ofRoot "_entered" rfl) (hl := ?_) ?_; rfl; intro _ s1 _ h1
  apply MappingSum.done; exact hi.lock h1
theorem emergencyWithdraw_inv (n : Int) : Keeps (Inv n) sumCall[RA]{ emergencyWithdraw } := by
  apply keeps; intro σ hi
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv n t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; quiet_assign "_entered" hi
  exact leave_run _ hi
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.harvest_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms harvest_inv
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.emergencyWithdraw_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emergencyWithdraw_inv
end Solidity.Examples.Stress.RewardAccumulator
