import Solidity.Examples.Stress.RewardAccumulator.Accrual

/-! # `deposit` and `withdraw` keep the invariant, for one more unit of rounding

A stake change settles the position and rounds its new reward debt down, so
`Inv n` becomes `Inv (n + 1)`. A token call answers what the transaction's
table says; the token does not call back. -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum
open Solidity.Examples.SumInvariants.Accounting (checked)
attribute [local semireducible] Path.append Path.index
attribute [local irreducible] bsum
variable {Γ : Ctx} {σ : State RA Γ}

/-- A position move: `u` of pool `p` is settled for `w` and goes to `x` staked units. -/
theorem Inv.move {n m s t} (h : Inv n s) {p u : Word} {w : Int}
    (hacc : acc t = acc s) (hc : count t = count s) (he : emitted t = emitted s)
    (staked_p : staked t p = staked s p - amount s p u + amount t p u)
    (staked_q : ∀ q, q ≠ p → staked t q = staked s q) (live : p.val < count s)
    (row : ∀ q a, (q ≠ p ∨ a ≠ u) → amount t q a = amount s q a ∧ debt t q a = debt s q a)
    (sol : 0 ≤ owed t p u) (hp : paid t = paid s + w)
    (step : owed t p u + PREC * w ≤ owed s p u + (PREC - 1) * (m - n)) : Inv m t := by
  have rows : ∀ q a, (q ≠ p ∨ a ≠ u) → owed t q a = owed s q a := fun q a hq => by
    unfold owed; rw [(row q a hq).1, (row q a hq).2, hacc]
  refine ⟨fun q => ?_, fun q hq => ?_, fun q a => ?_, ?_⟩
  · by_cases e : q = p
    · subst e
      rw [wsum_replace (k := u) fun a ha => (row q a (.inr ha)).1, staked_p]
      have := h.amounts q; clear rows row staked_q; sum_omega
    · rw [staked_q q e, funext fun a => (row q a (.inl e)).1]; exact h.amounts q
  · rw [hc] at hq; have : q ≠ p := fun e => by subst e; omega
    rw [staked_q q this]; exact h.fresh q hq
  · by_cases e : q = p ∧ a = u
    · rw [e.1, e.2]; exact sol
    · rw [rows q a (by by_cases e' : q = p; exact .inr fun e'' => e ⟨e', e''⟩; exact .inl e')]
      exact h.solvent q a
  · have e := wsum_replace (f := fun q => wsum (owed s q)) (g := fun q => wsum (owed t q)) (k := p)
      fun q hq => congrArg wsum (funext fun a => rows q a (.inl hq))
    have e' := wsum_replace (f := owed s p) (g := owed t p) (k := u) fun a ha => rows p a (.inr ha)
    have := h.total
    rw [e, he, hp, Int.mul_add]; dsimp only; rw [e']
    rw [Int.mul_sub] at step; clear e e' rows row staked_q; sum_omega
/-- The property reads the same of `s` and `t`, but for `w` paid out. -/
structure Pays (w : Int) (s t : St) : Prop where
  hAcc : acc t = acc s
  hStaked : staked t = staked s
  hAmount : amount t = amount s
  hDebt : debt t = debt s
  hEmitted : emitted t = emitted s
  hCount : count t = count s
  hPaid : paid t = paid s + w
theorem Pays.refl (s : St) : Pays 0 s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, (Int.add_zero _).symm⟩
theorem Inv.quiet {n s t} (h : Inv n s) (k : Pays 0 s t) : Inv n t :=
  h.congr k.1 k.2 k.3 k.4 k.5 (by rw [k.7, Int.add_zero]) k.6
theorem count_position {s t : St} {p a f hf v} (h : s.save (positionCell p a f hf) v = some t) : count t = count s :=
  count_root h (by simp only [positionCell]; decide)
theorem Pays.root {s t : St} {U : Ty} {r : SRef RA U} {v} (h : s.save r v = some t)
    (hr : r.root ≠ "pools" ∧ r.root ≠ "positions" ∧ r.root ≠ "totalEmitted" ∧ r.root ≠ "totalPaid") : Pays 0 s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, count_root h hr.1, ?_⟩
  · funext p; unfold acc; exact read_frame (root_apart hr.1) h
  · funext p; unfold staked; exact read_frame (root_apart hr.1) h
  · funext p a; unfold amount; exact read_frame (root_apart hr.2.1) h
  · funext p a; unfold debt; exact read_frame (root_apart hr.2.1) h
  · unfold emitted; exact read_frame (root_apart hr.2.2.1) h
  · unfold paid; rw [Int.add_zero]; exact read_frame (root_apart hr.2.2.2) h
theorem Pays.lock {s t : St} {v} (h : s.save (.ofRoot "_entered" rfl) v = some t) : Pays 0 s t := .root h (by decide)
theorem Inv.lock {n s t v} (h : Inv n s) (k : s.save (.ofRoot "_entered" rfl) v = some t) : Inv n t :=
  h.quiet (Pays.lock k)
theorem Pays.pay {s t : St} {w v : Word} (h : s.save (.ofRoot "totalPaid" rfl) (.prim v) = some t)
    (hv : v.val = readWord s (.ofRoot "totalPaid" rfl) + w.val) : Pays w.val s t :=
  ⟨by untouched h, by untouched h, by untouched h, by untouched h, by untouched h, count_root h (by decide),
    by unfold paid; rw [read_save h, hv]⟩
/-- The writes of a stake change after its settlement, up to the payment. -/
theorem settle {n b c d e f p u} {A' K D : Word} {w : Int} (h : Inv n b) (live : p.val < count b)
    (h1 : b.save (positionCell p u "amount" rfl) (.prim A') = some c)
    (h2 : c.save (poolCell p "totalStaked" rfl) (.prim K) = some d)
    (hK : K.val = readWord c (poolCell p "totalStaked" rfl) - amount b p u + A'.val)
    (h3 : d.save (positionCell p u "rewardDebt" rfl) (.prim D) = some e)
    (hD : D.val = readWord d (positionCell p u "amount" rfl) * readWord d (poolCell p "accRewardPerShare" rfl) / PREC)
    (hw : w = amount b p u * acc b p / PREC - debt b p u) (k : Pays w e f) : Inv (n + 1) f := by
  have a1 : acc c = acc b := by untouched h1
  have a2 : acc d = acc c := by untouched h2
  have a3 : acc e = acc d := by untouched h3
  have m2 : amount d = amount c := by untouched h2
  have m3 : amount e = amount d := by untouched h3
  have s1 : staked c = staked b := by untouched h1
  have s3 : staked e = staked d := by untouched h3
  have A : amount f p u = A'.val := by rw [k.hAmount, m3, m2]; unfold amount; exact read_save h1
  have X : acc f = acc b := by rw [k.hAcc, a3, a2, a1]
  have DD : debt f p u = A'.val * acc b p / PREC := by
    rw [k.hDebt]; unfold debt; rw [read_save h3, hD, ← a1, ← a2, ← A, k.hAmount, m3]; unfold amount acc; rfl
  have c0 : count e = count b := by
    rw [count_position h3, count_pool h2, count_position h1]
  have ow : owed f p u = A'.val * acc b p - PREC * (A'.val * acc b p / PREC) := by unfold owed; rw [A, X, DD]
  refine h.move (p := p) (u := u) (w := w) X (k.hCount.trans c0) ?_ ?_ (fun q hq => ?_) live (fun q a hq => ⟨?_, ?_⟩)
    ?_ ?_ ?_
  · rw [k.hEmitted]
    exact Eq.trans (by untouched h3) (Eq.trans (show emitted d = emitted c by untouched h2) (by untouched h1))
  · rw [A, k.hStaked, s3, ← s1]; unfold staked; rw [read_save h2, hK]
  · rw [k.hStaked, s3, ← s1]; unfold staked; exact read_frame (pool_apart (.inl (Ne.symm hq))) h2
  · rw [k.hAmount, m3, m2]; unfold amount
    exact read_frame (position_apart (hq.elim (fun h => .inl (Ne.symm h)) fun h => .inr (.inl (Ne.symm h)))) h1
  · rw [k.hDebt]; unfold debt
    refine Eq.trans (b := debt d q a) (by
      unfold debt
      exact read_frame (position_apart (hq.elim (fun h => .inl (Ne.symm h)) fun h => .inr (.inl (Ne.symm h)))) h3) ?_
    refine Eq.trans (b := debt b q a) ?_ (by unfold debt; rfl)
    exact Eq.trans (congrFun (congrFun (show debt d = debt c by untouched h2) q) a)
      (congrFun (congrFun (show debt c = debt b by untouched h1) q) a)
  · rw [ow]; unfold PREC; omega
  · rw [k.hPaid]
    exact congrArg (· + w) (Eq.trans (by untouched h3) (Eq.trans (show paid d = paid c by untouched h2) (by untouched h1)))
  · rw [ow, hw]; unfold owed PREC; omega
def positionRef (p a : Word) : SRef RA (.ref (.struct positionName)) := ⟨"positions", rfl, .key p (.key a .nil)⟩
/-- The place `positions[i][j]` names. -/
theorem positionL {h i j r} (hr : (Loc.index (V := .ref (.struct positionName)) .map
    (.loc (.index .map (.loc (.root "positions" h)) (.simple i))) (.simple j)).resolveT σ = .ok r) :
    r = positionRef (i.evalT σ) (j.evalT σ) := by
  obtain ⟨_, h1, hr⟩ := tbind_ok_inv hr
  obtain ⟨_, h2, h1⟩ := tbind_ok_inv h1; cases h2
  obtain ⟨_, h2, h1⟩ := tbind_ok_inv h1; cases h2
  obtain ⟨_, _, h1⟩ := tbind_ok_inv h1; cases h1
  obtain ⟨_, h2, hr⟩ := tbind_ok_inv hr; cases h2
  obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; cases hr; rfl
theorem positionV {h i j r} (hr : (SPath.loc (Loc.index (V := .ref (.struct positionName)) .map
    (.loc (.index .map (.loc (.root "positions" h)) (.simple i))) (.simple j))).resolveT σ = .ok r) :
    r = positionRef (i.evalT σ) (j.evalT σ) := positionL (h := h) hr
/-- A call to a contract the source does not declare: each arm has to reach `R`. -/
theorem tryV {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {call : ExtCall RA Γ} {rets : Binders ρ}
    {h₁ : Ext (ρ ++ Γ) Γ₁} {ok : TStep RA (ρ ++ Γ) Γ₁} {h₂ : Ext Γ Γ₂} {err : TStep RA Γ Γ₂} {code : CodeBinder κ}
    {h₃ : Ext (κ ++ Γ) Γ₃} {pnc : TStep RA (κ ++ Γ) Γ₃} {h₄ : Ext Γ Γ₄} {other : TStep RA Γ Γ₄} {sargs : Args RA Γ ps}
    {hs : Ext (ρ ++ ps) Γf} {sbody : TStep RA (ρ ++ ps) Γf} {R : State RA Γ → Prop}
    (hok : ∀ r, After (σ.withEnv (TEnv.append ρ r σ.env)) ok fun u => R (u.drop ((Ext.append Γ ρ).trans h₁)))
    (herr : After σ err fun u => R (u.drop h₂))
    (hpnc : ∀ r, After (σ.withEnv (TEnv.append κ r σ.env)) pnc fun u => R (u.drop ((Ext.append Γ κ).trans h₃)))
    (hoth : After σ other fun u => R (u.drop h₄)) :
    After σ (TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody false) R := by
  intro o hr; unfold TRun.tryCall at hr
  simp only [Bool.false_and, Bool.false_eq_true, if_false] at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  · obtain ⟨⟨r, _⟩, _, hr⟩ := tbind_ok_inv hr; obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr; exact hok r x hx
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr; exact herr x hx
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr; exact hpnc _ x hx
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr; exact hoth x hx
/-- `try t.f(…) returns (bool ok) { if (!ok) revert E(); } catch { revert E(); }` moves nothing here. -/
scoped macro "token_call" : tactic => `(tactic| (
  refine tryV (fun _ => ?_) ?_ (fun _ => ?_) ?_
  rotate_left
  iterate 3 (apply seq; exact halts)
  apply seq; apply iteV
  · intro _; apply seq; exact halts
  intro _; apply MappingSum.done; apply MappingSum.done))
/-- The value of `_settle`. -/
theorem settledV {s : State RA Γ} {l l' : Loc RA Γ (.prim .uint)} {a k : Val RA Γ .uint} {p q h1 h2 h3 h4 h5 h6} {w K : Word}
    (hw : (Val.binop .sub h1 h2 (.binop .div h3 h4 (.binop .mul h5 h6 (.read l) a) k) (.read l')).evalT s = .ok w)
    (hp : l.resolveT s = .ok p) (hq : l'.resolveT s = .ok q) (hk : k.evalT s = .ok K) (hK : K.val = 1000000000000) :
    ∃ x, a.evalT s = .ok x ∧ w.val = readWord s.storage p * x.val / PREC - readWord s.storage q := by
  obtain ⟨d, r, hd, hr, hw⟩ := numV (.inr (.inl rfl)) hw
  obtain ⟨m, y, hm, hy, hd⟩ := numV (.inr (.inr (.inr (.inl rfl)))) hd
  obtain ⟨x, z, hx, hz, hm⟩ := numV (.inr (.inr (.inl rfl))) hm
  cases hk.symm.trans hy
  refine ⟨z, hz, ?_⟩
  rw [checked hw, (divV hd).2, checked hm, readV hx hp, readV hr hq, hK]; unfold PREC; rfl
/-- The new reward debt. -/
theorem debtV {s : State RA Γ} {l l' : Loc RA Γ (.prim .uint)} {k : Val RA Γ .uint} {p q h3 h4 h5 h6} {w K : Word}
    (hw : (Val.binop .div h3 h4 (.binop .mul h5 h6 (.read l) (.read l')) k).evalT s = .ok w)
    (hp : l.resolveT s = .ok p) (hq : l'.resolveT s = .ok q) (hk : k.evalT s = .ok K) (hK : K.val = 1000000000000) :
    w.val = readWord s.storage p * readWord s.storage q / PREC := by
  obtain ⟨m, y, hm, hy, hd⟩ := numV (.inr (.inr (.inr (.inl rfl)))) hw
  obtain ⟨x, z, hx, hz, hm⟩ := numV (.inr (.inr (.inl rfl))) hm
  cases hk.symm.trans hy
  rw [(divV hd).2, checked hm, readV hx hp, readV hz hq, hK]; unfold PREC; rfl
scoped macro "two_args " ha:ident : tactic => `(tactic| (
  obtain ⟨a1, ha1, $ha⟩ := tbind_ok_inv $ha
  obtain ⟨_, h0, ha1⟩ := tbind_ok_inv ha1; cases h0
  obtain ⟨_, h0, ha1⟩ := tbind_ok_inv ha1; cases h0; cases ha1
  obtain ⟨_, h0, $ha⟩ := tbind_ok_inv $ha; cases h0; cases $ha:ident))
scoped macro "settle_call " pid:ident who:term:max w:ident hw:ident : tactic => `(tactic| (
  apply seq; apply callV; intro a ha; two_args ha
  apply seq; apply declV; intro _ h; cases h
  apply seq; apply localV; intro $w $hw; apply MappingSum.done; intro e
  obtain ⟨_, h0, $hw⟩ := settledV (p := positionCell $pid $who "amount" rfl)
    (q := positionCell $pid $who "rewardDebt" rfl) $hw rfl rfl rfl rfl
  cases h0))
/-- The guard `staked < amount`, passed. -/
theorem ltV {a b : Val RA Γ .uint} {ha} {hq : BinOp.ret .lt .uint = .bool}
    (h : (Val.binop .lt ha hq a b).evalT σ = .ok (false : Bool)) :
    ∃ x y : Word, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ y.val ≤ x.val := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  obtain ⟨y, hy, h⟩ := tbind_ok_inv h
  have : decide (x.val < y.val) = false := Option.some.inj (TRes.ofOpt_ok h)
  exact ⟨x, y, hx, hy, Int.not_lt.mp (of_decide_eq_false this)⟩
def payBody := part%[sumCall[RA]{ deposit }] body 14 body
/-- The body of `_payReward`: only `totalPaid` moves, by the reward. -/
theorem pay_run (σ : State RA [.val .uint, .val .uint]) :
    After σ payBody.runC fun t => Pays σ.env.1.val σ.storage t.storage := by
  obtain ⟨st, H, hp, ⟨w, pid, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [payBody, Prog.runC, Stmt.runC]
  apply seq; apply iteV
  · intro h; apply MappingSum.done; apply MappingSum.done
    have : w.val = 0 := by
      obtain ⟨_, h1, h⟩ := tbind_ok_inv h; cases h1
      obtain ⟨_, h1, h⟩ := tbind_ok_inv h; cases h1
      have h := TRes.ofOpt_ok h; exact of_decide_eq_true (Option.some.inj h)
    show Pays w.val _ _; rw [this]; exact .refl _
  intro _; apply seq; apply opRoot; intro _ x t hx hv h; cases hx
  apply seq; apply decl; intro _
  apply seq; token_call
  apply MappingSum.done; apply MappingSum.done
  exact .pay h (checked hv)
def depositRest := part%[sumCall[RA]{ deposit }] body 10
abbrev R (n : Name) := LTy.alias (.struct n)
/-- `deposit` after its settlement. -/
theorem deposit_rest {n : Int} {st H net sb tx} {w ac amt pid : Word} (hp : Heap H) (hi : Inv n st)
    (live : pid.val < count st) (hw : w.val = amount st pid tx.msgSender * ac.val / PREC - debt st pid tx.msgSender)
    (hac : ac.val = acc st pid) : After (⟨st, H, hp, (w, ac, some (positionRef pid tx.msgSender),
      some (positionRef pid tx.msgSender), some (poolRef pid), amt, pid, ()), net, sb, tx⟩ :
        State RA [.val .uint, .val .uint, R positionName, R positionName, R poolName, .val .uint, .val .uint])
      depositRest.runC fun t => Inv (n + 1) t.storage := by
  simp only [depositRest, Prog.runC, Stmt.runC]
  apply seq; refine opField (p := positionCell pid tx.msgSender "amount" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro _ A' c hx1 hA h1; cases hx1
  apply seq; refine opField (p := poolCell pid "totalStaked" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro _ K d hx2 hK h2; cases hx2
  apply seq; apply declV; intro _ h; cases h
  apply seq; refine assignV (p := positionCell pid tx.msgSender "rewardDebt" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro D e' hD h3
  replace hD := debtV (p := positionCell pid tx.msgSender "amount" rfl)
    (q := poolCell pid "accRewardPerShare" rfl) hD rfl rfl rfl rfl
  have key := fun f k => settle (f := f) (w := w.val) hi live h1 h2 (by
    rw [show A'.val = amount st pid _ + amt.val by unfold amount; exact checked hA]
    refine (checked hK).trans ?_; change readWord c _ + amt.val = _; omega) h3 hD (by rw [hw, hac]) k
  apply seq; apply callV; intro a ha
  obtain ⟨a1, ha1, ha⟩ := tbind_ok_inv ha
  obtain ⟨_, h0, ha1⟩ := tbind_ok_inv ha1; cases h0
  obtain ⟨_, h0, ha1⟩ := tbind_ok_inv ha1; cases h0; cases ha1
  obtain ⟨_, h0, ha⟩ := tbind_ok_inv ha; cases h0; cases ha
  refine weaken (pay_run _) ?_
  intro t ht _
  replace ht := key _ ht
  apply seq; apply decl; intro _
  apply seq; token_call
  apply seq; refine assignV (p := .ofRoot "_entered" rfl) (hl := ?_) ?_; rfl; intro _ s1 _ h1
  apply MappingSum.done; exact ht.lock h1
def depositTail := part%[sumCall[RA]{ deposit }] body 4
/-- `deposit` after `updatePool`. -/
theorem deposit_tail {n : Int} (σ : State RA [.val .uint, .val .uint]) (hi : Inv n σ.storage)
    (live : σ.env.2.1.val < count σ.storage) : After σ depositTail.runC fun t => Inv (n + 1) t.storage := by
  obtain ⟨st, H, hp, ⟨amt, pid, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [depositTail, Prog.runC, Stmt.runC]
  apply seq; apply declRef; intro r hr; cases poolV hr; clear hr
  apply seq; apply declRef; intro r hr; cases positionV hr; clear hr
  apply seq; apply declRef; intro r hr; cases hr
  apply seq; apply declV; intro ac hac
  replace hac := readV (p := poolCell pid "accRewardPerShare" rfl) hac rfl
  apply seq; apply decl; intro _
  apply seq; apply callV; intro a ha
  obtain ⟨a1, ha1, ha⟩ := tbind_ok_inv ha
  obtain ⟨_, h0, ha1⟩ := tbind_ok_inv ha1; cases h0
  obtain ⟨_, h0, ha1⟩ := tbind_ok_inv ha1; cases h0; cases ha1
  obtain ⟨_, h0, ha⟩ := tbind_ok_inv ha; cases h0; cases ha
  apply seq; apply declV; intro _ h; cases h
  apply seq; apply localV; intro w hw; apply MappingSum.done; intro e
  obtain ⟨_, h0, hw⟩ := settledV (p := positionCell pid tx.msgSender "amount" rfl)
    (q := positionCell pid tx.msgSender "rewardDebt" rfl) hw rfl rfl rfl rfl
  cases h0
  exact deposit_rest (tx := tx) (w := w) (ac := ac) (amt := amt) (pid := pid) _ hi live
    (by unfold amount debt; exact hw) (by unfold acc; exact hac)
/-- An assignment to a state variable the property does not read. -/
scoped macro "quiet_assign " r:str hi:ident : tactic => `(tactic| (
  apply seq; simp only [Stmt.runC]
  refine assignV (p := .ofRoot $r rfl) (hl := ?_) ?_; rfl; intro _ s1 _ h1
  replace $hi := Inv.quiet $hi (Pays.root h1 (by decide)); clear h1))
/-- A `require`-like guard: the reverting branch. -/
scoped macro "past_guard" : tactic => `(tactic| (
  apply seq; simp only [Stmt.runC]; apply iteV
  · intro _; repeat (first | (apply seq; exact halts) | (apply seq; simp only [Stmt.runC]; apply decl; intro _))
  intro _; apply MappingSum.done))
theorem deposit_inv (n : Int) (σ : State RA _) (hi : Inv n σ.storage) :
    After σ (Prog.runC sumCall[RA]{ deposit }) fun t => Inv (n + 1) t.storage := by
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv (n + 1) t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; past_guard; quiet_assign "_entered" hi
  apply seq; apply callV; intro a ha
  obtain ⟨_, h0, ha⟩ := tbind_ok_inv ha; cases h0
  obtain ⟨_, hpid, ha⟩ := tbind_ok_inv ha; cases hpid; cases ha
  exact weaken (update_run _ hi) fun u ⟨hi, live, _⟩ e => deposit_tail _ hi live
def withdrawRest := part%[sumCall[RA]{ withdraw }] body 11
/-- `withdraw` after its settlement. -/
theorem withdraw_rest {n : Int} {st H net sb tx} {w ac old amt pid : Word} (hp : Heap H) (hi : Inv n st)
    (live : pid.val < count st) (hw : w.val = amount st pid tx.msgSender * ac.val / PREC - debt st pid tx.msgSender)
    (hac : ac.val = acc st pid) (ho : old.val = amount st pid tx.msgSender) (hle : amt.val ≤ old.val) :
    After (⟨st, H, hp, (w, ac, some (positionRef pid tx.msgSender), old,
      some (positionRef pid tx.msgSender), some (poolRef pid), amt, pid, ()), net, sb, tx⟩ :
        State RA [.val .uint, .val .uint, R positionName, .val .uint, R positionName, R poolName, .val .uint, .val .uint])
      withdrawRest.runC fun t => Inv (n + 1) t.storage := by
  simp only [withdrawRest, Prog.runC, Stmt.runC]
  apply seq; refine assignV (p := positionCell pid tx.msgSender "amount" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro A' c hA h1
  obtain ⟨_, _, h, h', hA⟩ := numV (.inr (.inr (.inr (.inr (.inr rfl))))) hA; cases h; cases h'
  replace hA : A'.val = old.val - amt.val := by
    have a := word_bounds old; have b := word_bounds amt
    exact (checked hA).trans (Int.emod_eq_of_lt (a := old.val - amt.val) (by omega) (by omega))
  apply seq; refine opField (p := poolCell pid "totalStaked" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro _ K d hx2 hK h2; cases hx2
  apply seq; apply declV; intro _ h; cases h
  apply seq; refine assignV (p := positionCell pid tx.msgSender "rewardDebt" rfl) (hl := ?_) ?_
  case refine_1 => rfl
  intro D e' hD h3
  replace hD := debtV (p := positionCell pid tx.msgSender "amount" rfl)
    (q := poolCell pid "accRewardPerShare" rfl) hD rfl rfl rfl rfl
  have key := fun f k => settle (f := f) (w := w.val) hi live h1 h2 (by
    refine (checked hK).trans ?_; change readWord c _ - amt.val = _; omega) h3 hD (by rw [hw, hac]) k
  apply seq; apply callV; intro a ha; two_args ha
  refine weaken (pay_run _) ?_
  intro t ht _
  replace ht := key _ ht
  apply seq; apply decl; intro _
  apply seq; token_call
  apply seq; refine assignV (p := .ofRoot "_entered" rfl) (hl := ?_) ?_; rfl; intro _ s1 _ h1
  apply MappingSum.done; exact ht.lock h1
def withdrawTail := part%[sumCall[RA]{ withdraw }] body 3
/-- `withdraw` after `updatePool`. -/
theorem withdraw_tail {n : Int} (σ : State RA [.val .uint, .val .uint]) (hi : Inv n σ.storage)
    (live : σ.env.2.1.val < count σ.storage) : After σ withdrawTail.runC fun t => Inv (n + 1) t.storage := by
  obtain ⟨st, H, hp, ⟨amt, pid, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [withdrawTail, Prog.runC, Stmt.runC]
  apply seq; apply declRef; intro r hr; cases poolV hr; clear hr
  apply seq; apply declRef; intro r hr; cases positionV hr; clear hr
  apply seq; apply declV; intro old ho
  replace ho := readV (p := positionCell pid tx.msgSender "amount" rfl) ho rfl
  apply seq; apply iteV
  · intro _; iterate 2 (apply seq; apply decl; intro _)
    apply seq; exact halts
  intro hc; apply MappingSum.done
  obtain ⟨_, _, h, h', hc⟩ := ltV hc; cases h; cases h'
  apply seq; apply declRef; intro r hr; cases hr
  apply seq; apply declV; intro ac hac
  replace hac := readV (p := poolCell pid "accRewardPerShare" rfl) hac rfl
  apply seq; apply decl; intro _
  settle_call pid tx.msgSender w hw
  exact withdraw_rest (tx := tx) (w := w) (ac := ac) (old := old) (amt := amt) (pid := pid) _ hi live
    (by unfold amount debt; exact hw) (by unfold acc; exact hac) (by unfold amount; exact ho) hc
theorem withdraw_inv (n : Int) (σ : State RA _) (hi : Inv n σ.storage) :
    After σ (Prog.runC sumCall[RA]{ withdraw }) fun t => Inv (n + 1) t.storage := by
  apply seq; apply callV; intro a ha; clear ha
  refine weaken (Q := fun t => Inv (n + 1) t.storage) ?_ fun t ht _ => MappingSum.done ht
  past_guard; quiet_assign "_entered" hi
  apply seq; apply callV; intro a ha
  obtain ⟨_, h0, ha⟩ := tbind_ok_inv ha; cases h0
  obtain ⟨_, hpid, ha⟩ := tbind_ok_inv ha; cases hpid; cases ha
  exact weaken (update_run _ hi) fun u ⟨hi, live, _⟩ e => withdraw_tail _ hi live
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.deposit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_inv
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.withdraw_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_inv
end Solidity.Examples.Stress.RewardAccumulator
