import Solidity.Examples.Benchmark.FixedPoint.LinearInterest
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-! A total specification of Aave v2's `calculateLinearInterest(rate, last)`: it returns the port's
value exactly where `last` is not in the future and `rate * (block.timestamp - last)` is a `uint`,
and reverts otherwise. -/

namespace Solidity.Examples.TotalSpecs.LinearInterest

open Solidity.Examples.Benchmark.FixedPoint.LinearInterest
open scoped Scoped
local instance : InContract := ⟨LinearInterest⟩

/-! ## The clauses -/

def interestCall : Fml LinearInterest [] :=
  dl!{ ∀ uint rate; ∀ uint last; ∀ uint r; [ r = calculateLinearInterest(rate, last); ] true }

/-- The callee's parameters: `last` on top of `rate`. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- `last <= block.timestamp`. -/
abbrev inTime : Fml LinearInterest Params :=
  cdlIn![uint se1, uint se2]{ se2 <= block.timestamp }

/-- `rate * (block.timestamp - last)` is a `uint`, by a quotient that neither
underflows nor divides by zero; it says nothing of a `last` in the future. -/
abbrev productFits : Fml LinearInterest Params :=
  cdlIn![uint se1, uint se2]{ se2 < block.timestamp →
    se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 /
      (block.timestamp - se2) }

/-- The final sum is a `uint`: the quotient is at most `type(uint).max - 1e27`. -/
abbrev sumFits : Fml LinearInterest Params :=
  cdlIn![uint se1, uint se2]{ se1 * (block.timestamp - se2) / 31536000 <=
    115792089237316195423570985008687907853269984665639564039457584007913129639935 }

/-- The port's two `ensures`. -/
abbrev accrued : Fml LinearInterest ([.val .uint] ++ (Olds ++ Params)) :=
  cdlIn![uint se1, uint se2, old, oldNet, uint r]{
    r >= 1000000000000000000000000000 ∧
      r = se1 * (block.timestamp - se2) / 31536000 + 1000000000000000000000000000 }

abbrev ledgerKept : Fml LinearInterest ([.val .uint] ++ (Olds ++ Params)) :=
  cdlIn![uint se1, uint se2, old, oldNet, uint r]{ ∀ uint a; net(oldNet, a) = net(a) }

/-- `productFits` as the body computes it: false where the product overflows
or the difference underflows. The closer proves this form. -/
private abbrev productReturns : Fml LinearInterest Params :=
  cdlIn![uint se1, uint se2]{ se1 * (block.timestamp - se2) <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-! ## What the clauses say of integers -/

/-- `type(uint).max`. -/
local notation "MAX" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)

/-- The entry's `rate`. -/
abbrev rateOf (σ : State LinearInterest Params) : PrimTy.uint.Denote :=
  TEnv.get (.there .here) σ.env

/-- The entry's `last`. -/
abbrev lastOf (σ : State LinearInterest Params) : PrimTy.uint.Denote := TEnv.get .here σ.env

private theorem range (a : PrimTy.uint.Denote) : 0 ≤ a.1 ∧ a.1 ≤ MAX := by
  have h := a.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  omega

private theorem ofInt_some {n : Int} (h₀ : 0 ≤ n) (h₁ : n ≤ MAX) :
    ∃ v : PrimTy.uint.Denote, PrimTy.uint.ofInt? n = some v ∧ v.1 = n :=
  have h : PrimTy.uint.inRange n = true := by simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  ⟨⟨n, h⟩, dif_pos h, rfl⟩

private theorem ofInt_none {n : Int} (h : MAX < n) :
    PrimTy.uint.ofInt? n = none :=
  dif_neg (by simp only [PrimTy.inRange, decide_eq_true_eq]; omega)

theorem inTime_iff (σ : State LinearInterest Params) :
    holds σ inTime ↔ (lastOf σ).1 ≤ σ.tx.timestamp.1 := by
  show some (decide ((lastOf σ).1 ≤ σ.tx.timestamp.1)) = some true ↔ _
  rw [Option.some.injEq, decide_eq_true_eq]

/-- Of a `last` in time, `productFits` is the bound on the integer product. -/
theorem productFits_iff (σ : State LinearInterest Params)
    (ht : (lastOf σ).1 ≤ σ.tx.timestamp.1) :
    holds σ productFits ↔ (rateOf σ).1 * (σ.tx.timestamp.1 - (lastOf σ).1) ≤ MAX := by
  show (some (decide ((lastOf σ).1 < σ.tx.timestamp.1)) = some true →
    ((PrimTy.uint.ofInt? (σ.tx.timestamp.1 - (lastOf σ).1)).bind fun d =>
      (if d.1 = 0 then none else some (Int.tdiv MAX d.1)).bind
        PrimTy.uint.ofInt?).bind (fun q => some (decide ((rateOf σ).1 ≤ q.1))) = some true) ↔ _
  have hl := range (lastOf σ)
  have hs := range σ.tx.timestamp
  obtain ⟨d, hd, hdv⟩ := ofInt_some (n := σ.tx.timestamp.1 - (lastOf σ).1) (by omega) (by omega)
  rw [hd, Option.bind_some, Option.some.injEq, decide_eq_true_eq, ← hdv]
  by_cases h0 : d.1 = 0
  · rw [h0, Int.mul_zero]
    exact ⟨fun _ => by decide, fun _ h => by omega⟩
  · have hp : 0 < d.1 := by omega
    have he : Int.tdiv MAX d.1 = MAX / d.1 :=
      Int.tdiv_eq_ediv_of_nonneg (by decide)
    obtain ⟨q, hq, hqv⟩ := ofInt_some (Int.ediv_nonneg (by decide) (Int.le_of_lt hp))
      (Int.ediv_le_self (b := d.1) (a := MAX) (by decide))
    rw [if_neg h0, Option.bind_some, he, hq, Option.bind_some, Option.some.injEq,
      decide_eq_true_eq, hqv, Int.le_ediv_iff_mul_le hp]
    exact ⟨fun h => h (by omega), fun h _ => h⟩

private theorem productReturns_iff (σ : State LinearInterest Params)
    (ht : (lastOf σ).1 ≤ σ.tx.timestamp.1) :
    holds σ productReturns ↔ (rateOf σ).1 * (σ.tx.timestamp.1 - (lastOf σ).1) ≤ MAX := by
  show ((PrimTy.uint.ofInt? (σ.tx.timestamp.1 - (lastOf σ).1)).bind fun d =>
      PrimTy.uint.ofInt? ((rateOf σ).1 * d.1)).bind (fun p =>
        some (decide (p.1 ≤ MAX))) = some true ↔ _
  have hr := range (rateOf σ)
  have hl := range (lastOf σ)
  have hs := range σ.tx.timestamp
  obtain ⟨d, hd, hdv⟩ := ofInt_some (n := σ.tx.timestamp.1 - (lastOf σ).1) (by omega) (by omega)
  rw [hd, Option.bind_some, ← hdv]
  have hn : 0 ≤ (rateOf σ).1 * d.1 := Int.mul_nonneg hr.1 (by omega)
  by_cases h : (rateOf σ).1 * d.1 ≤ MAX
  · obtain ⟨p, hp, hpv⟩ := ofInt_some hn h
    rw [hp, Option.bind_some, Option.some.injEq, decide_eq_true_eq, hpv]
  · rw [ofInt_none (by omega)]
    exact ⟨fun h => (Option.noConfusion h), fun h' => absurd h' h⟩

/-- **The third condition follows from the second**: a `uint` over `31536000`
is far below `type(uint).max - 1e27`. So `interest_total` does not require it. -/
theorem sumFits_of_productFits (σ : State LinearInterest Params) (ht : holds σ inTime)
    (hp : holds σ productFits) : holds σ sumFits := by
  have ht' := (inTime_iff σ).1 ht
  have hp' := (productFits_iff σ ht').1 hp
  show (((PrimTy.uint.ofInt? (σ.tx.timestamp.1 - (lastOf σ).1)).bind fun d =>
      PrimTy.uint.ofInt? ((rateOf σ).1 * d.1)).bind fun p =>
        PrimTy.uint.ofInt? (Int.tdiv p.1 31536000)).bind (fun q => some (decide (q.1 ≤
        115792089237316195423570985008687907853269984665639564039457584007913129639935)))
      = some true
  have hl := range (lastOf σ)
  have hs := range σ.tx.timestamp
  obtain ⟨d, hd, hdv⟩ := ofInt_some (n := σ.tx.timestamp.1 - (lastOf σ).1) (by omega) (by omega)
  rw [← hdv] at hp'
  have hn : 0 ≤ (rateOf σ).1 * d.1 := Int.mul_nonneg (range (rateOf σ)).1 (range d).1
  obtain ⟨p, hp, hpv⟩ := ofInt_some hn hp'
  have hq := Int.tdiv_eq_ediv_of_nonneg (b := 31536000) (range p).1
  obtain ⟨q, hq', hqv⟩ := ofInt_some (n := Int.tdiv p.1 31536000)
    (by have := (range p).1; omega) (by have := range p; omega)
  rw [hd, Option.bind_some, hp, Option.bind_some, hq', Option.bind_some, Option.some.injEq,
    decide_eq_true_eq, hqv]
  have := range p
  omega

/-! ## The total specification -/

private theorem productReturns_congr (σ : State LinearInterest Params) :
    holds σ (.and inTime productReturns) ↔ holds σ (.and inTime productFits) :=
  and_congr_right fun ht =>
    have ht := (inTime_iff σ).1 ht
    (productReturns_iff σ ht).trans (productFits_iff σ ht).symm

/-- The body halts only by a revert: a checked declaration, then a
`Prog.revOnly` rest (`Prog.revOnly` itself admits no declaration). -/
private theorem declLocal_revertOnly {C : Contract} {Γ Γ' : Ctx} {p : PrimTy} {x : Var}
    {e : Val C Γ p} {P : Prog C (.val p :: Γ) Γ'} (hP : P.revOnly = true) (σ : State C Γ) :
    (Prog.run σ (.cons (.declLocal p x (some e)) P)).RevertOnly := by
  have hs : (Stmt.run σ (.declLocal p x (some e))).RevertOnly :=
    (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _
  cases h : Stmt.run σ (.declLocal p x (some e)) with
  | ok o => rw [Prog.run_cons_ok h]; exact (Prog.run_revertOnly P hP o.st).map' _
  | error e' =>
    rw [h] at hs
    rw [Taclets.LoopRun.run_cons_error h]
    exact fun _ he => by cases he; exact hs _ rfl

/-- The body reverts, or returns. -/
theorem body_revertOnly (σ : State LinearInterest ([.val .uint] ++ Params)) :
    (Prog.run σ (call_part% 2 interestCall)).RevertOnly := declLocal_revertOnly rfl σ

/-- `requires last <= block.timestamp && rate * (block.timestamp - last) <=
type(uint).max; ensures \result >= 1e27 && \result == rate *
(block.timestamp - last) / 31536000 + 1e27;`, a revert otherwise. -/
theorem interest_total :
    TotalSpec (call_part% 1 interestCall) (call_part% 2 interestCall)
      (.and inTime productFits) accrued ledgerKept := by
  have hn : Fml.Valid (Fml.allArgs (call_part% 0 interestCall)
      (FunContract.obligation (call_part% 1 interestCall) (call_part% 2 interestCall)
        (.and inTime productReturns) (.and accrued ledgerKept) .diamond)) := by
    sol_symex; sol_close
  have hr : Fml.Valid (Fml.allArgs (call_part% 0 interestCall)
      (FunContract.obligation (call_part% 1 interestCall) (call_part% 2 interestCall)
        (.not (.and inTime productReturns)) .ff .box)) := by
    sol_symex; sol_close
  refine ⟨fun σ hq => FunContract.ofValid' hn σ ((productReturns_congr σ).2 hq), fun σ hq => ?_⟩
  have h := FunContract.ofValid' hr σ (fun h => hq ((productReturns_congr σ).1 h))
  have ho := body_revertOnly ((call_part% 1 interestCall).enterT σ).st
  revert h ho
  cases Prog.run ((call_part% 1 interestCall).enterT σ).st (call_part% 2 interestCall) with
  | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun _ ho => ⟨e, rfl, .inl (ho e rfl)⟩

/-- The value of the call `[ r = calculateLinearInterest(rate, last); ]`, by
`interest_total` at the box: no `requires` owed. -/
theorem callValue : ⊨ᶠ dl!{ ∀ uint rate; ∀ uint last; ∀ uint r;
    [ r = calculateLinearInterest(rate, last); ]
      r = rate * (block.timestamp - last) / 31536000 + 1000000000000000000000000000 } := by
  total_contract .view interest_total
  all_goals (sol_symex; sol_close)

/-! ## Runs of the call -/

/-- `r = calculateLinearInterest(rate, last);` -/
def callProg : Prog LinearInterest [.val .uint, .val .uint, .val .uint]
    [.val .uint, .val .uint, .val .uint] :=
  .cons (.call "calculateLinearInterest" (call_part% 0 interestCall) (call_part% 1 interestCall)
    (call_part% 2 interestCall)) .nil

/-- The state `g` with the call's locals: `rate`, `last` and `r` unset. -/
abbrev atCall (g : State LinearInterest []) (rate last : PrimTy.uint.Denote) :
    State LinearInterest [.val .uint, .val .uint, .val .uint] :=
  ((g.push (t := .val .uint) rate).push (t := .val .uint) last).push (t := .val .uint)
    (PrimTy.dflt .uint)

/-- What the call returns from the state `g`, or how it halts. -/
def interestAt (g : State LinearInterest []) (rate last : PrimTy.uint.Denote) :
    TRes PrimTy.uint.Denote :=
  (Prog.run (atCall g rate last) callProg).map fun o => TEnv.get .here o.st.env

/-- The callee's frame at the call. -/
abbrev atEntry (g : State LinearInterest []) (rate last : PrimTy.uint.Denote) :
    State LinearInterest Params :=
  (g.push (t := .val .uint) rate).push (t := .val .uint) last

/-- **The frame**: the call keeps the whole storage and the ledger. (The
contract has no state variable, so no clause of `interest_total` can name a
cell.) -/
theorem interest_frame {σ : State LinearInterest [.val .uint, .val .uint, .val .uint]}
    {o : Out LinearInterest σ.H _} (h : Prog.run σ callProg = .ok o) :
    o.st.storage = σ.storage ∧ o.st.net = σ.net :=
  (Prog.run_frame (μ := .view) callProg (by rfl) 0 h).1.keeps (by decide)

/-- The body, run from the callee's frame. -/
private abbrev bodyRun (g : State LinearInterest []) (rate last : PrimTy.uint.Denote) :=
  Prog.run ((call_part% 1 interestCall).enterT (atEntry g rate last)).st (call_part% 2 interestCall)

/-- The return variable, under the body's `timeDifference`. -/
private abbrev retOf {H : HTy}
    (e : TEnv LinearInterest H [.val .uint, .val .uint, .val .uint, .val .uint]) :
    PrimTy.uint.Denote := TEnv.get (.there .here) e

/-- The call leaves its caller the return variable, and halts as the body does. -/
private theorem callProg_run (g : State LinearInterest []) (rate last : PrimTy.uint.Denote) :
    Prog.run (atCall g rate last) callProg = (bodyRun g rate last).bind fun o =>
      .ok ⟨o.st.withEnv (retOf o.st.env, (last, (rate, ()))), o.ext⟩ := by
  have h : Stmt.run (atCall g rate last) (.call "calculateLinearInterest"
      (call_part% 0 interestCall) (call_part% 1 interestCall) (call_part% 2 interestCall)) =
      (bodyRun g rate last).bind fun o =>
        .ok ⟨o.st.withEnv (retOf o.st.env, (last, (rate, ()))), o.ext⟩ := rfl
  revert h
  cases bodyRun g rate last with
  | ok o => exact fun h => Prog.run_cons_ok h
  | error e => exact fun h => Taclets.LoopRun.run_cons_error h

private theorem interestAt_eq (g : State LinearInterest []) (rate last : PrimTy.uint.Denote) :
    interestAt g rate last = (bodyRun g rate last).map fun o => retOf o.st.env := by
  unfold interestAt
  rw [callProg_run]
  cases bodyRun g rate last <;> rfl

private theorem ofInt_eq {n : Int} {v : PrimTy.uint.Denote}
    (h : PrimTy.uint.ofInt? n = some v) : v.1 = n := by
  by_cases hr : PrimTy.uint.inRange n = true
  · rw [show PrimTy.uint.ofInt? n = some ⟨n, hr⟩ from dif_pos hr] at h
    cases h; rfl
  · rw [show PrimTy.uint.ofInt? n = none from dif_neg hr] at h
    cases h

/-- A returned value is the port's, on integers, with `last` in time and the
product a `uint`. -/
theorem interestAt_ok {g : State LinearInterest []} {rate last v : PrimTy.uint.Denote}
    (h : interestAt g rate last = .ok v) :
    last.1 ≤ g.tx.timestamp.1 ∧ rate.1 * (g.tx.timestamp.1 - last.1) ≤ MAX ∧
      v.1 = rate.1 * (g.tx.timestamp.1 - last.1) / 31536000 + 1000000000000000000000000000 := by
  have hc : Modality.box.afterRunTR _ ((Prog.runSt (atCall g rate last) callProg).bind _) :=
    (holds_modal_iff ..).1 (callValue g rate last (PrimTy.dflt .uint))
  have hrun := callProg_run g rate last
  rw [interestAt_eq] at h
  revert hrun h
  cases bodyRun g rate last with
  | error e => exact fun h => by cases h
  | ok o =>
    intro h hrun
    cases h
    have ht := (Prog.run_frame (μ := .view) callProg (by rfl) 0 hrun).1.tx
    unfold Prog.runSt at hc
    rw [hrun] at hc
    have he : some (retOf o.st.env) =
        (((PrimTy.uint.ofInt? (o.st.tx.timestamp.1 - last.1)).bind fun d =>
          PrimTy.uint.ofInt? (rate.1 * d.1)).bind fun p =>
            PrimTy.uint.ofInt? (Int.tdiv p.1 31536000)).bind fun q =>
              PrimTy.uint.ofInt? (q.1 + 1000000000000000000000000000) := hc.1
    rw [show o.st.tx = g.tx from ht] at he
    obtain ⟨q, hq, he⟩ := Option.bind_eq_some_iff.1 he.symm
    obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨d, hd, hp⟩ := Option.bind_eq_some_iff.1 hp
    have hpr := range p
    have hdr := range d
    have hpi := ofInt_eq hp
    rw [ofInt_eq hd] at hpi hdr
    have hqi := ofInt_eq hq
    rw [Int.tdiv_eq_ediv_of_nonneg hpr.1] at hqi
    rw [← hpi, ofInt_eq he, hqi]
    exact ⟨by omega, hpr.2, rfl⟩

/-- **When the call returns, and what**: exactly where `last` is in time and
the product is a `uint`. -/
theorem interestAt_ok_iff {g : State LinearInterest []} {rate last v : PrimTy.uint.Denote} :
    interestAt g rate last = .ok v ↔
      last.1 ≤ g.tx.timestamp.1 ∧ rate.1 * (g.tx.timestamp.1 - last.1) ≤ MAX ∧
      v.1 = rate.1 * (g.tx.timestamp.1 - last.1) / 31536000 + 1000000000000000000000000000 := by
  refine ⟨interestAt_ok, fun ⟨ht, hp, hv⟩ => ?_⟩
  have hq : holds (atEntry g rate last) (.and inTime productFits) :=
    ⟨(inTime_iff _).2 ht, (productFits_iff (atEntry g rate last) ht).2 hp⟩
  have hn := interest_total.normal _ hq
  have ho := body_revertOnly ((call_part% 1 interestCall).enterT (atEntry g rate last)).st
  have hi := interestAt_eq g rate last
  revert hn ho hi
  change Modality.diamond.afterRunTR _ ((bodyRun g rate last).map _) →
    (bodyRun g rate last).RevertOnly → _
  cases bodyRun g rate last with
  | error e =>
    intro hn ho _
    cases ho e rfl
    cases hn.1
  | ok o =>
    intro _ _ hi
    rw [hi]
    exact congrArg _ (Subtype.ext ((interestAt_ok hi).2.2.trans hv.symm))

/-- **A `last` in the future reverts**, at every rate, 0 among them. -/
theorem future_reverts {g : State LinearInterest []} (rate : PrimTy.uint.Denote)
    {last : PrimTy.uint.Denote} (h : g.tx.timestamp.1 < last.1) :
    interestAt g rate last = .error .revert := by
  have ho := body_revertOnly ((call_part% 1 interestCall).enterT (atEntry g rate last)).st
  obtain ⟨e, he, -⟩ := interest_total.revert (atEntry g rate last)
    fun hq => absurd ((inTime_iff _).1 hq.1) (Int.not_le.2 h)
  cases ho e he
  rw [interestAt_eq, show bodyRun g rate last = _ from he]
  rfl

/-- **A rate of 0, or an update in this block, returns exactly one ray.** A
rate of 0 still needs `last` in time (`future_reverts`). -/
theorem oneRay {g : State LinearInterest []} {rate last : PrimTy.uint.Denote}
    (h : last.1 = g.tx.timestamp.1 ∨ (rate.1 = 0 ∧ last.1 ≤ g.tx.timestamp.1)) :
    interestAt g rate last = .ok ⟨1000000000000000000000000000, by decide⟩ := by
  have hp : rate.1 * (g.tx.timestamp.1 - last.1) = 0 := by
    rcases h with h | h
    · rw [h, Int.sub_self, Int.mul_zero]
    · rw [h.1, Int.zero_mul]
  rw [interestAt_ok_iff, hp]
  exact ⟨by omega, by decide, by decide⟩

/-- **At a fixed time the interest does not fall when the rate grows**: two
successful calls with one `last`, from states of one block time. -/
theorem interest_mono {g g' : State LinearInterest []} {rate rate' last v v' : PrimTy.uint.Denote}
    (ht : g.tx.timestamp = g'.tx.timestamp) (hr : rate.1 ≤ rate'.1)
    (h : interestAt g rate last = .ok v) (h' : interestAt g' rate' last = .ok v') :
    v.1 ≤ v'.1 := by
  obtain ⟨hl, -, hv⟩ := interestAt_ok h
  obtain ⟨-, -, hv'⟩ := interestAt_ok h'
  rw [hv, hv', ← ht]
  exact Int.add_le_add_right (Int.ediv_le_ediv (by decide)
    (Int.mul_le_mul_of_nonneg_right hr (by omega))) _

/-! ## Control: the condition on the timestamps is needed -/

/-- Block time 0, and a `last` of 1: an update in the future. -/
def future : State LinearInterest Params :=
  atEntry (State.init LinearInterest) (PrimTy.dflt .uint) ⟨1, by decide⟩

/-- **Without `last <= block.timestamp` it is no total specification**: the
rest of `requires` holds at `future`, where the body reverts. -/
theorem not_total_without_inTime :
    ¬ TotalSpec (call_part% 1 interestCall) (call_part% 2 interestCall)
      productFits accrued ledgerKept := by
  refine TotalSpec.not_of_reverts future ?_ (interest_total.revert future fun hq => ?_)
  · exact fun h => nomatch (show some false = some true from h)
  · exact absurd ((inTime_iff future).1 hq.1) (by decide)

/-! ## Two successful calls, and the axioms -/

/-- `interest_mono` is of actual runs: a year after `last`, a rate of 0
returns one ray and a rate of one ray returns two. -/
example : ∃ g : State LinearInterest [],
    interestAt g ⟨0, by decide⟩ ⟨0, by decide⟩ =
        .ok ⟨1000000000000000000000000000, by decide⟩ ∧
      interestAt g ⟨1000000000000000000000000000, by decide⟩ ⟨0, by decide⟩ =
        .ok ⟨2000000000000000000000000000, by decide⟩ :=
  ⟨{ State.init LinearInterest with tx := { timestamp := ⟨31536000, by decide⟩ } },
    interestAt_ok_iff.2 (by decide), interestAt_ok_iff.2 (by decide)⟩

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.sumFits_of_productFits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sumFits_of_productFits

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.interest_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interest_total

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.interest_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interest_frame

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.interestAt_ok_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interestAt_ok_iff

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.oneRay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms oneRay

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.future_reverts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms future_reverts

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.interest_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interest_mono

/-- info: 'Solidity.Examples.TotalSpecs.LinearInterest.not_total_without_inTime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_total_without_inTime

end Solidity.Examples.TotalSpecs.LinearInterest
