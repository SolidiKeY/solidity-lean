import Solidity.Examples.Benchmark.Defi.StakingPool
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.TotalSpecs.Queue
import Solidity.Examples.TotalSpecs.UniswapV2Library

/-!
# Total specifications of the staking pool's owner setter and views

Where `requires` holds the call returns with `ensures`, otherwise it reverts (`*_total`).
`rewardPerToken` returns exactly where the supply is zero or four checked operations succeed
(`rewardPerToken_returns_iff`): the subtraction `lastTimeRewardApplicable() - updatedAt`
(`SubOk`), the product with `rewardRate` (`MulOk`), the scaling by `1e18` (`ScaleOk`) and the
final sum (`AddOk`). The division cannot revert there: its divisor is a nonzero supply. Each of
the four can be the first to fail (`rewardPerToken_controls`); those are typed states of the
model, not claimed reachable by the contract's calls.

`rewardPerToken_obligation_valid` proves the obligation the port leaves unknown: under the box, so
it says nothing about a reverting call, and with the premises `spec!{…}` adds. The specifications
are of the internal bodies: they do not state the revert of an external call that sends value.
-/

namespace Solidity.Examples.TotalSpecs.StakingPool

open Solidity.Examples.Benchmark.Defi.StakingPool
open Solidity.Examples.SumInvariants.Withdrawal (word find_word)
open UniswapV2Library (checked overflow range le_tdiv tdiv_range valid_declThen)
open scoped Scoped
local instance : InContract := ⟨StakingRewards⟩

/-- The largest `uint`. -/
local notation "MAX" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)

def setCall : Fml StakingRewards [] := dl!{ [ setRewardsDuration(d); ] true }
def minCall : Fml StakingRewards [] := dl!{ [ uint z = _min(a, b); ] true }
def lastCall : Fml StakingRewards [] := dl!{ [ uint z = lastTimeRewardApplicable(); ] true }
def rateCall : Fml StakingRewards [] := dl!{ [ uint z = rewardPerToken(); ] true }

/-- What the `uint` state variable `n` holds. -/
def var (s : Storage StakingRewards) (n : Name)
    (h : StakingRewards.rootType n = some (.prim .uint) := by rfl) : PrimTy.uint.Denote :=
  word s (.ofRoot n h)
/-- A run reads it. -/
theorem find_var (s : Storage StakingRewards) (n : Name)
    (h : StakingRewards.rootType n = some (.prim .uint)) :
    s.find (.ofRoot n h) = some (.prim (var s n h)) := find_word s rfl
attribute [irreducible] var
/-- A clause reads it. -/
theorem denote_var {Γ : Ctx} (σ : State StakingRewards Γ) (n : Name)
    (h : StakingRewards.rootType n = some (.prim .uint)) :
    Tm.denote σ (.app2 .find (.app0 .storage) (.app0 (.root n h))) = some (var σ.storage n h) := by
  have e := congrArg (fun o => o.word .nil) (Storage.obs_find_some (find_var σ.storage n h))
  exact congrArg some (Eq.trans (congrArg σ.storage.obs.word (SLoc.app_nil _).symm) e)

section
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {p : PrimTy} {H : HTy}

/-! Blocks that declare no local pop none, and a call gives the caller's values back. -/
theorem drop_cons {s : Stmt C Γ Γ₁} (P : Prog C Γ₁ Γ₂) (e : TEnv C H Γ₂) :
    TEnv.drop (Prog.cons s P).ext e = TEnv.drop s.ext (TEnv.drop P.ext e) := TEnv.drop_trans ..
theorem drop_same (h : Ext Γ Γ) (e : TEnv C H Γ) : TEnv.drop h e = e := by
  cases (Subsingleton.elim h .refl : h = .refl); rfl
theorem drop_decl (x : Var) (i : Option (Val C Γ p)) (e : TEnv C H (.val p :: Γ)) :
    TEnv.drop (Stmt.declLocal p x i).ext e = e.2 := rfl
theorem wk_val {H' : HTy} (h : H <+: H') (e : TEnv C H (.val p :: Γ)) :
    (TEnv.wk h (.val p :: Γ) e).1 = e.1 ∧ (TEnv.wk h (.val p :: Γ) e).2 = TEnv.wk h Γ e.2 :=
  ⟨rfl, rfl⟩
end

/-- `eval_run` with the storage reads, the branches and the calls of this contract. -/
local macro "eval_pool" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  eval_run [TRun.ite, TRun.call, TRun.revertData, RevPart.evalT, THalt.ofData, Loc.resolveT,
    find_var, Args.evalT, State.withEnv, State.envVal, SVal.view, CallRet.leaveT, TEnv.take,
    State.drop, drop_cons, drop_same, drop_decl, wk_val, $ts,*])

/-- The two `require`s, read on the integers. -/
theorem setReq_iff (σ : State StakingRewards [.val .uint]) :
    holds σ cdlIn![uint se1]{ msg.sender == owner ∧ finishAt < block.timestamp } ↔
      σ.tx.msgSender.val = (var σ.storage "owner").val ∧
        (var σ.storage "finishAt").val < σ.tx.timestamp.val := by
  eval_fml [denote_var]
  exact fun _ => Subtype.ext_iff

/-- `setRewardsDuration` returns exactly where the sender is the owner and `finishAt` has passed;
it sets `duration` and keeps every other state variable. -/
theorem setRewardsDuration_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall)
      cdlIn![uint se1]{ msg.sender == owner ∧ finishAt < block.timestamp }
      cdlIn![uint se1, old, oldNet]{ find(storage, duration) = se1 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, stakingToken) = find(old, stakingToken) ∧
        find(storage, rewardsToken) = find(old, rewardsToken) ∧
        find(storage, owner) = find(old, owner) ∧ find(storage, finishAt) = find(old, finishAt) ∧
        find(storage, updatedAt) = find(old, updatedAt) ∧
        find(storage, rewardRate) = find(old, rewardRate) ∧
        find(storage, rewardPerTokenStored) = find(old, rewardPerTokenStored) ∧
        find(storage, totalSupply) = find(old, totalSupply) ∧
        (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) ∧
        (∀ uint k; find(storage, rewards[k]) = find(old, rewards[k])) ∧
        (∀ uint k;
          find(storage, userRewardPerTokenPaid[k]) = find(old, userRewardPerTokenPaid[k])) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 setCall) (by sol_symex; sol_close),
    fun σ h => ?_⟩
  rw [setReq_iff] at h; obtain ⟨st, H, hp, ⟨d, ⟨⟩⟩, nt, sb, tx⟩ := σ
  by_cases h1 : tx.msgSender.val = (var st "owner").val
  · eval_pool [h1, show ¬ (var st "finishAt").val < tx.timestamp.val from fun h2 => h ⟨h1, h2⟩]
  · eval_pool [h1]

/-- `_min` always returns the smaller argument; `min_run` says it keeps the state. -/
theorem min_total :
    TotalSpec (call_part% 1 minCall) (call_part% 2 minCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, uint res]{
        (se1 <= se2 → res = se1) ∧ (se1 > se2 → res = se2) } .tt := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 minCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex <;> sol_close

/-- `lastTimeRewardApplicable` always returns the earlier of `finishAt` and now; `lastTime_run`
says it keeps the state. -/
theorem lastTimeRewardApplicable_total :
    TotalSpec (call_part% 1 lastCall) (call_part% 2 lastCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{
        (finishAt <= block.timestamp → res = finishAt) ∧
          (finishAt > block.timestamp → res = block.timestamp) } .tt := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 lastCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex <;> sol_close

section
variable {Γ : Ctx} (σ : State StakingRewards Γ)

/-- The state variables `rewardPerToken` reads, on the integers. -/
abbrev supply : Int := (var σ.storage "totalSupply").val
abbrev stored : Int := (var σ.storage "rewardPerTokenStored").val
abbrev rate : Int := (var σ.storage "rewardRate").val
abbrev updated : Int := (var σ.storage "updatedAt").val
/-- What `lastTimeRewardApplicable()` returns. -/
def cap : PrimTy.uint.Denote :=
  if (var σ.storage "finishAt").val ≤ σ.tx.timestamp.val then var σ.storage "finishAt"
  else σ.tx.timestamp
abbrev applicable : Int := (cap σ).val
/-- The reward since the last update, `rewardRate * (lastTimeRewardApplicable() - updatedAt)`. -/
abbrev accrued : Int := rate σ * (applicable σ - updated σ)

/-- `lastTimeRewardApplicable() - updatedAt` does not underflow. -/
abbrev SubOk : Prop := updated σ ≤ applicable σ
/-- `rewardRate * (…)` does not overflow. -/
abbrev MulOk : Prop := accrued σ ≤ MAX
/-- `… * 1e18` does not overflow. -/
abbrev ScaleOk : Prop := accrued σ * 1000000000000000000 ≤ MAX
/-- `rewardPerTokenStored + …` does not overflow. -/
abbrev AddOk : Prop :=
  stored σ + (accrued σ * 1000000000000000000).tdiv (supply σ) ≤ MAX
/-- The exact return condition. -/
abbrev Returns : Prop := supply σ = 0 ∨ (SubOk σ ∧ MulOk σ ∧ ScaleOk σ ∧ AddOk σ)
/-- The returned value. -/
abbrev reward : Int :=
  if supply σ = 0 then stored σ
  else stored σ + (accrued σ * 1000000000000000000).tdiv (supply σ)
end

/-- The five checked operations in evaluation order, on the operands read. -/
def checks (last updated supply rate stored : Int) : Option PrimTy.uint.Denote :=
  (PrimTy.uint.ofInt? (last - updated)).bind fun a =>
  (PrimTy.uint.ofInt? (rate * a.val)).bind fun b =>
  (PrimTy.uint.ofInt? (b.val * 1000000000000000000)).bind fun c =>
  (PrimTy.uint.ofInt? (c.val.tdiv supply)).bind fun q => PrimTy.uint.ofInt? (stored + q.val)
/-- What the body computes. -/
def value {Γ : Ctx} (σ : State StakingRewards Γ) : Option PrimTy.uint.Denote :=
  if supply σ = 0 then some (var σ.storage "rewardPerTokenStored")
  else checks (applicable σ) (updated σ) (supply σ) (rate σ) (stored σ)

/-- A call whose body returns. -/
theorem call_run {C : Contract} {Γ rs Γ' ps Γf : Ctx} {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps}
    {o : Out C _ Γf} (ha : args.evalT σ = .ok a)
    (hb : Prog.run (ret.enterT (σ.withEnv a)).st body = .ok o) :
    Stmt.run σ (.call f args ret body) =
      .ok (TRun.callLeave ret body.ext σ (ret.enterT (σ.withEnv a)) o) := by
  show TRun.call args ret body.ext body.runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a)) = _
  rw [TRun.callFrom_eq, show body.runR _ = _ from hb]; rfl

/-- `_min`, run. -/
theorem min_run (σ : State StakingRewards [.val .uint, .val .uint, .val .uint]) :
    Prog.run σ (call_part% 2 minCall) = .ok ⟨σ.setLocal .here
      (if σ.env.2.2.1.val ≤ σ.env.2.1.val then σ.env.2.2.1 else σ.env.2.1),
      List.prefix_refl _⟩ := by
  obtain ⟨st, H, hp, ⟨r, y, x, ⟨⟩⟩, nt, sb, tx⟩ := σ
  by_cases h : x.val ≤ y.val <;> eval_pool [h]

/-- The body of `lastTimeRewardApplicable`, run, for any fresh names. -/
theorem last_run (x y z : Var) (σ : State StakingRewards [.val .uint]) :
    Prog.run σ (.cons (.call "_min" (.snoc (.snoc .nil .uint x (.read (.root "finishAt" rfl)))
      .uint y (.simple (.env .timestamp rfl))) (.val .uint z (some .here)) (call_part% 2 minCall))
        .nil) = .ok ⟨σ.setLocal .here (cap σ), List.prefix_refl _⟩ := by
  obtain ⟨st, H, hp, ⟨r, ⟨⟩⟩, nt, sb, tx⟩ := σ
  rw [Prog.run_cons_ok (call_run (ps := [.val .uint, .val .uint])
    (a := (tx.timestamp, var st "finishAt", ())) (by eval_pool []) (min_run _))]
  rfl
/-- `lastTimeRewardApplicable`, run. -/
theorem lastTime_run (σ : State StakingRewards [.val .uint]) :
    Prog.run σ (call_part% 2 lastCall) = .ok ⟨σ.setLocal .here (cap σ), List.prefix_refl _⟩ :=
  last_run _ _ _ σ

/-- The final checked expression, once the locals hold what was read. -/
theorem sum_run (st H hp nt sb tx) (t u s r : PrimTy.uint.Denote) (hs : s.val ≠ 0) :
    Prog.run (C := StakingRewards) (Γ := [.val .uint, .val .uint, .val .uint, .val .uint])
      ⟨st, H, hp, (t, u, s, r, ()), nt, sb, tx⟩
      (.cons (.assignLocal (.there (.there (.there .here))) (.binop .add rfl rfl
        (.read (.root "rewardPerTokenStored" rfl)) (.binop .div rfl rfl (.binop .mul rfl rfl
          (.binop .mul rfl rfl (.read (.root "rewardRate" rfl)) (.binop .sub rfl rfl
            (.simple (.local .here)) (.simple (.local (.there .here)))))
          (.simple (.lit 1000000000000000000 rfl))) (.simple (.local (.there (.there .here)))))))
        .nil) =
      match checks t.val u.val s.val (var st "rewardRate").val
          (var st "rewardPerTokenStored").val with
      | some r => .ok ⟨⟨st, H, hp, (t, u, s, r, ()), nt, sb, tx⟩, List.prefix_refl _⟩
      | none => .error .revert := by
  eval_pool [hs]
  unfold checks
  generalize PrimTy.uint.ofInt? = f
  rcases f (t.val - u.val) with _ | a; · rfl
  dsimp only [Option.bind]; rcases f ((var st "rewardRate").val * a.val) with _ | b; · rfl
  dsimp only; rcases f (b.val * 1000000000000000000) with _ | c; · rfl
  dsimp only; rcases f (c.val.tdiv s.val) with _ | q; · rfl
  dsimp only; cases f ((var st "rewardPerTokenStored").val + q.val) <;> rfl

/-- A state variable, read by a run. -/
theorem read_var {Γ : Ctx} (σ : State StakingRewards Γ) (n : Name)
    (h : StakingRewards.rootType n = some (.prim .uint)) :
    (Val.read (.root n h)).evalT σ = .ok (var σ.storage n h) := by eval_pool []
/-- `uint x;`, run. -/
theorem decl_none_run {C : Contract} {Γ : Ctx} {p : PrimTy} (x : Var) (σ : State C Γ) :
    Stmt.run σ (.declLocal p x none) =
      .ok ⟨σ.push (t := .val p) (PrimTy.dflt p), List.prefix_refl _⟩ := rfl
/-- A program of one statement. -/
theorem run_one {C : Contract} {Γ Γ₁ : Ctx} (σ : State C Γ) (s : Stmt C Γ Γ₁) :
    Prog.run σ (.cons s .nil) = s.run σ := by
  cases h : s.run σ with
  | ok o => rw [Prog.run_cons_ok h]; rfl
  | error e => exact Taclets.LoopRun.run_cons_error h

/-- The run of `rewardPerToken`'s body in the caller's state. -/
abbrev rateRun (σ : State StakingRewards []) :=
  Prog.run ((call_part% 1 rateCall).enterT σ).st (call_part% 2 rateCall)

/-- **The run of `rewardPerToken`**: the value of `value`, in the caller's state, or a revert where
a check fails. -/
theorem rewardPerToken_run (σ : State StakingRewards []) :
    rateRun σ = match value σ with
      | some r => .ok ⟨σ.withEnv (Γ := []) (Δ := [.val .uint]) (r, ()), List.prefix_refl _⟩
      | none => .error .revert := by
  obtain ⟨st, H, hp, ⟨⟩, nt, sb, tx⟩ := σ
  unfold rateRun
  by_cases h0 : (var st "totalSupply").val = 0
  · eval_pool [value, h0]
  rw [run_one, Taclets.LoopRun.run_ite, Taclets.LoopRun.ite_of_false (by eval_pool [h0])]
  change Except.map _ (Prog.run _ _) = _
  rw [Prog.run_cons_ok (Queue.run_decl _ (read_var _ _ _)),
    Prog.run_cons_ok (Queue.run_decl _ (read_var _ _ _)), Prog.run_cons_ok (decl_none_run _ _),
    Prog.run_cons_ok (call_run (ps := []) (a := ()) rfl (last_run _ _ _ _))]
  have e := sum_run st H hp nt sb tx (cap (Γ := []) ⟨st, H, hp, (), nt, sb, tx⟩)
    (var st "updatedAt") (var st "totalSupply") (PrimTy.dflt .uint) h0
  change Except.map _ (Except.map _ (Except.map _ (Except.map _ (Except.map _ (Prog.run
    (C := StakingRewards) (Γ := [.val .uint, .val .uint, .val .uint, .val .uint])
    ⟨st, H, hp, (cap (Γ := []) ⟨st, H, hp, (), nt, sb, tx⟩, var st "updatedAt",
      var st "totalSupply", PrimTy.dflt .uint, ()), nt, sb, tx⟩ _))))) = _
  rw [e, value, if_neg h0]
  generalize checks _ _ _ _ _ = v
  cases v <;> rfl

/-- Where `Returns` holds the checks pass, with the value `reward`. -/
theorem value_eq_some {Γ : Ctx} (σ : State StakingRewards Γ) (h : Returns σ) :
    ∃ r, value σ = some r ∧ r.val = reward σ := by
  unfold value checks reward
  by_cases h0 : supply σ = 0
  · rw [if_pos h0, if_pos h0]; exact ⟨_, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.resolve_left h0
  have rs := range (var σ.storage "rewardPerTokenStored")
  have ru := range (var σ.storage "totalSupply")
  have rc := range (cap σ); have rd := range (var σ.storage "updatedAt")
  have a := Int.mul_nonneg (range (var σ.storage "rewardRate")).1 (Int.sub_nonneg.2 h1)
  have d := tdiv_range (n := accrued σ * 1000000000000000000) (d := supply σ)
    (Int.mul_nonneg a (by decide)) (by simp only [supply] at h0 ⊢; omega)
  have e1 := (checked (Int.sub_nonneg.2 h1) (by simp only [updated, applicable] at *; omega)).1
  have e2 := (checked a h2).1
  have e3 := (checked (Int.mul_nonneg a (by decide)) h3).1
  have e4 := (checked d.1 (Int.le_trans d.2 h3)).1
  have e5 := (checked (Int.add_nonneg rs.1 d.1) h4).1
  rw [if_neg h0, if_neg h0, e1, Option.bind_some, e2, Option.bind_some, e3, Option.bind_some, e4,
    Option.bind_some, e5]
  exact ⟨_, rfl, rfl⟩

/-- A word made from an integer. -/
theorem of_some {n : Int} {r : PrimTy.uint.Denote} (h : PrimTy.uint.ofInt? n = some r) :
    r.val = n ∧ 0 ≤ n ∧ n ≤ MAX :=
  have e := Taclets.LoopRun.ofInt_uint_val h; ⟨e, e ▸ range r⟩
/-- Where the checks pass `Returns` holds. -/
theorem returns_of_value {Γ : Ctx} (σ : State StakingRewards Γ) {r} (h : value σ = some r) :
    Returns σ := by
  unfold value checks at h
  by_cases h0 : supply σ = 0
  · exact .inl h0
  simp only [if_neg h0, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, c, hc, q, hq, hr⟩ := h
  have ha := of_some ha; have hb := of_some hb; have hc := of_some hc
  have hq := of_some hq; have hr := of_some hr
  rw [ha.1] at hb; rw [hb.1] at hc; rw [hc.1] at hq; rw [hq.1] at hr
  exact .inr ⟨Int.sub_nonneg.1 ha.2.1, hb.2.2, hc.2.2, hr.2.2⟩

/-- `rewardPerToken` reverts wherever `Returns` fails. -/
theorem rewardPerToken_reverts (σ : State StakingRewards []) (h : ¬ Returns σ) :
    rateRun σ = .error .revert := by
  rw [rewardPerToken_run]
  cases hv : value σ with
  | none => rfl
  | some r => exact absurd (returns_of_value σ hv) h

/-- **`rewardPerToken` returns exactly where the supply is zero or its four checks pass.** -/
theorem rewardPerToken_returns_iff (σ : State StakingRewards []) :
    (∃ o, rateRun σ = .ok o) ↔ Returns σ :=
  ⟨fun ⟨_, h⟩ => Classical.byContradiction fun n => by simp [rewardPerToken_reverts σ n] at h,
    fun h => by obtain ⟨r, hv, _⟩ := value_eq_some σ h; rw [rewardPerToken_run, hv]; exact ⟨_, rfl⟩⟩

/-- `Returns` as a clause: each bound is a quotient or a difference of the largest `uint`, so none
overflows where the conjuncts before it hold. -/
abbrev rateReq : Fml StakingRewards [] :=
  cdlIn![]{
    totalSupply != 0 →
      (finishAt <= block.timestamp → updatedAt <= finishAt ∧
        (updatedAt < finishAt → rewardRate <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 /
            (finishAt - updatedAt)) ∧ rewardRate * (finishAt - updatedAt) <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 /
            1000000000000000000 ∧
        rewardRate * (finishAt - updatedAt) * 1000000000000000000 / totalSupply <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
            rewardPerTokenStored) ∧
      (finishAt > block.timestamp → updatedAt <= block.timestamp ∧
        (updatedAt < block.timestamp → rewardRate <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 /
            (block.timestamp - updatedAt)) ∧ rewardRate * (block.timestamp - updatedAt) <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 /
            1000000000000000000 ∧
        rewardRate * (block.timestamp - updatedAt) * 1000000000000000000 / totalSupply <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 -
            rewardPerTokenStored) }

/-- The three `ensures` of the source. -/
abbrev rateEns : Fml StakingRewards [.val .uint, .oldNet, .old] :=
  cdlIn![old, oldNet, uint res]{
    (totalSupply == 0 → res = rewardPerTokenStored) ∧
      ((totalSupply > 0 ∧ finishAt <= block.timestamp) →
        res = rewardPerTokenStored +
          rewardRate * (finishAt - updatedAt) * 1000000000000000000 / totalSupply) ∧
      ((totalSupply > 0 ∧ finishAt > block.timestamp) →
        res = rewardPerTokenStored +
          rewardRate * (block.timestamp - updatedAt) * 1000000000000000000 / totalSupply) }

/-- The clause is the return condition. -/
theorem rateReq_iff (σ : State StakingRewards []) : holds σ rateReq ↔ Returns σ := by
  obtain ⟨st, H, hp, ⟨⟩, nt, sb, tx⟩ := σ
  by_cases h0 : var st "totalSupply" = ⟨0, rfl⟩
  · eval_fml [denote_var, h0, Returns, supply]
  have h0' : (var st "totalSupply").val ≠ 0 := fun h => h0 (Subtype.ext h)
  have ru := range (var st "totalSupply"); have rr := range (var st "rewardRate")
  have rd := range (var st "updatedAt"); have rs := range (var st "rewardPerTokenStored")
  by_cases ht : (var st "finishAt").val ≤ tx.timestamp.val
  all_goals simp only [Returns, SubOk, MulOk, ScaleOk, AddOk, supply, stored, rate, updated,
    accrued, applicable, cap]
  case' pos =>
    rw [if_pos ht]
    eval_fml [denote_var, h0, h0', ht, Int.not_lt.2 ht]
    generalize var st "finishAt" _ = T at *
  case' neg =>
    rw [if_neg ht]
    eval_fml [denote_var, h0, h0', ht, Int.not_le.1 ht]
    generalize tx.timestamp = T at *
  all_goals
    have rt := range T; clear ht h0
    generalize var st "totalSupply" _ = U at *; generalize var st "rewardRate" _ = R at *
    generalize var st "updatedAt" _ = D at *; generalize var st "rewardPerTokenStored" _ = V at *
    by_cases h1 : D.val ≤ T.val
    case neg => simp [h1]
    have a := Int.sub_nonneg.2 h1; have p := Int.mul_nonneg rr.1 a
    have e1 := checked a (by omega)
    by_cases h2 : R.val * (T.val - D.val) ≤ MAX
    case neg => simp [h1, e1, overflow h2]; omega
    have e3 := checked p h2
    by_cases h3 : R.val * (T.val - D.val) * 1000000000000000000 ≤ MAX
    case neg =>
      simp [h1, h3, e1, e3, show ¬ R.val * (T.val - D.val) ≤
        115792089237316195423570985008687907853269984665640564039457 by omega]
    have e4 := checked (by omega) h3
    have q := tdiv_range e4.2.1 (show 0 < U.val by omega)
    have hq : D.val < T.val → ((PrimTy.uint.ofInt? (Int.tdiv MAX (T.val - D.val))).bind
        fun b => some (decide (R.val ≤ b.val))) = some true := fun h => by
      have hd : 0 < T.val - D.val := by omega
      have m := tdiv_range (n := MAX) (by decide) hd
      rw [(checked m.1 m.2).1]
      exact congrArg some (decide_eq_true ((le_tdiv (by decide) hd).2 h2))
    simp (config := { contextual := true }) [h1, h2, h3, hq, rs.2, e1, e3, e4,
      Int.ne_of_gt (Int.sub_pos.2 _), checked (n := MAX - V.val) (by omega) (by omega),
      checked q.1 (Int.le_trans q.2 h3), show R.val * (T.val - D.val) ≤
        115792089237316195423570985008687907853269984665640564039457 by omega]
    rw [decide_eq_true_iff]; omega

/-- `rewardPerToken` returns with the source's `ensures` exactly where `rateReq` holds; that it
keeps the caller's state is `rewardPerToken_run`. -/
theorem rewardPerToken_total :
    TotalSpec (call_part% 1 rateCall) (call_part% 2 rateCall) rateReq rateEns .tt := by
  refine ⟨fun σ h => ?_, fun σ h => ⟨_, rewardPerToken_reverts σ (h ∘ (rateReq_iff σ).2), .inl rfl⟩⟩
  replace h := (rateReq_iff σ).1 h
  obtain ⟨r, hv, hr⟩ := value_eq_some σ h
  have e := rewardPerToken_run σ; unfold rateRun at e
  rw [e, hv]
  refine ⟨⟨?_, trivial⟩, nofun⟩
  obtain ⟨st, H, hp, ⟨⟩, nt, sb, tx⟩ := σ
  show holds (Γ := [.val .uint, .oldNet, .old]) ⟨st, H, hp, (r, nt, st, ()), nt, sb, tx⟩ rateEns
  by_cases h0 : var st "totalSupply" = ⟨0, rfl⟩
  · eval_fml [denote_var, h0]
    exact Subtype.ext (hr.trans (if_pos (congrArg Subtype.val h0)))
  have h0' : (var st "totalSupply").val ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨h1, h2, h3, h4⟩ := h.resolve_left h0'; replace hr := hr.trans (if_neg h0')
  have ru := range (var st "totalSupply"); have rs := range (var st "rewardPerTokenStored")
  have rf := range (var st "finishAt"); have rd := range (var st "updatedAt")
  have rt := range tx.timestamp; have hu : 0 < (var st "totalSupply").val := by omega
  by_cases ht : (var st "finishAt").val ≤ tx.timestamp.val
  case' pos =>
    have ht' := Int.not_lt.2 ht
    simp only [SubOk, MulOk, ScaleOk, AddOk, accrued, applicable, cap, if_pos ht] at h1 h2 h3 h4 hr
  case' neg =>
    have ht' := Int.not_le.1 ht
    simp only [SubOk, MulOk, ScaleOk, AddOk, accrued, applicable, cap, if_neg ht] at h1 h2 h3 h4 hr
  all_goals
    simp only [supply, stored, rate, updated] at h1 h2 h3 h4 hr
    have p := Int.mul_nonneg (range (var st "rewardRate")).1 (Int.sub_nonneg.2 h1)
    have e3 := checked (Int.mul_nonneg p (by decide)) h3
    have q := tdiv_range e3.2.1 hu
    eval_fml [denote_var, h0, h0', hu, ht, ht', h1, checked (Int.sub_nonneg.2 h1) (by omega),
      checked p h2, e3, checked q.1 (Int.le_trans q.2 h3), checked (Int.add_nonneg rs.1 q.1) h4]
    exact Subtype.ext hr

/-- The port's `rewardPerToken_obligation`, its call taken by specification. -/
theorem rewardPerToken_obligation_valid : ⊨ᶠ rewardPerToken_obligation := by
  unfold rewardPerToken_obligation
  refine valid_declThen (H := Hyps.nil.pre _) ?_
  simp only [Hyps.wrap]
  total_contract .view ⟨rewardPerToken_total.normal, rewardPerToken_total.revert⟩
  · sol_symex; sol_close
  · sol_symex; intro σ _ r
    refine Upd.afterT_intro (fun _ => trivial) fun _ _ _ n h => ?_
    refine Upd.afterT_intro (fun _ => trivial) fun _ _ hL => ?_
    refine holds_upd_of_substU (hs := rfl) _ ?_
    exact (Fml.substU_holds hL _ rfl).1 h.1

/-- `s` with the word `v` in the state variable `n`. -/
def put (s : Storage StakingRewards) (n : Name) (v : PrimTy.uint.Denote)
    (h : StakingRewards.rootType n = some (.prim .uint) := by rfl) : Storage StakingRewards :=
  (s.save (.ofRoot n h) (.prim v)).getD s
/-- A pool with `totalSupply = 1`, at time `2` and `finishAt = 2`, and the other values given. -/
def pool (updatedAt rewardRate stored : PrimTy.uint.Denote) : State StakingRewards [] :=
  { storage := put (put (put (put (put (Storage.init _) "totalSupply" ⟨1, by decide⟩)
      "finishAt" ⟨2, by decide⟩) "updatedAt" updatedAt) "rewardRate" rewardRate)
      "rewardPerTokenStored" stored
    H := [], heap := Heap.empty, env := (), tx := { timestamp := ⟨2, by decide⟩ } }
attribute [local semireducible] var

/-- Each check can be the first to fail, and the call reverts: the subtraction with
`updatedAt = 3`, the product with `rewardRate = MAX` over two seconds, the scaling with it over
one, the sum with `rewardPerTokenStored = MAX`. -/
theorem rewardPerToken_controls :
    (let σ := pool ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩;
      supply σ = 1 ∧ ¬ SubOk σ ∧ rateRun σ = .error .revert) ∧
    (let σ := pool ⟨0, by decide⟩ ⟨MAX, by decide⟩ ⟨0, by decide⟩;
      supply σ = 1 ∧ SubOk σ ∧ ¬ MulOk σ ∧ rateRun σ = .error .revert) ∧
    (let σ := pool ⟨1, by decide⟩ ⟨MAX, by decide⟩ ⟨0, by decide⟩;
      supply σ = 1 ∧ SubOk σ ∧ MulOk σ ∧ ¬ ScaleOk σ ∧ rateRun σ = .error .revert) ∧
    (let σ := pool ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨MAX, by decide⟩;
      supply σ = 1 ∧ SubOk σ ∧ MulOk σ ∧ ScaleOk σ ∧ ¬ AddOk σ ∧ rateRun σ = .error .revert) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> and_intros <;>
    first | exact rewardPerToken_reverts _ (by decide +kernel) | decide +kernel

-- The specifications, the obligation and the controls rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``setRewardsDuration_total, ``min_total, ``lastTimeRewardApplicable_total,
    ``rewardPerToken_run, ``rewardPerToken_returns_iff, ``rewardPerToken_total,
    ``rewardPerToken_obligation_valid, ``rewardPerToken_controls] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.StakingPool
