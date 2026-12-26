import Solidity.Examples.Benchmark.Defi.UniswapV2Library
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the Uniswap v2 pricing functions

`quote`, `getAmountOut` and `getAmountIn` of `Examples/Benchmark/Defi/UniswapV2Library.lean`:
where `requires` holds the call returns with `ensures`, otherwise it reverts. Each `requires` is
the success condition (`quoteReq_iff`, `outReq_iff`, `inReq_iff` read it on the integers): the
positivity checks, then a bound for each checked operation, written as a quotient or a difference
of the largest `uint`, so that no bound overflows where the conjuncts before it hold.

Positive amounts and reserves within `uint112` meet `requires` (`*_uint112`), for `getAmountIn`
with `amountOut < reserveOut`. The output of `getAmountOut` is below the reserve and does not
decrease the product; the three obligations the port leaves unknown follow (`*_valid`), their
calls taken by specification.

The runs are evaluated check by check (`eval_run`): `sol_close` leaves the products of two
variables open, and `TotalSpec.ofValid'` takes no body that declares a local (`Stmt.revOnly`).
-/

namespace Solidity.Examples.TotalSpecs.UniswapV2Library

open Solidity.Examples.Benchmark.Defi.UniswapV2Library
open scoped Scoped
local instance : InContract := ⟨UniswapV2Library⟩

/-- The largest `uint`. -/
local notation "MAX" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)

/-- `MAX - 1` and the largest factors of `997` and `1000`, as `simp` leaves them in a clause. -/
local notation "MAX₁" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639934 : Int)
local notation "MAX₉₉₇" =>
  (116140510769625070635477417260469315800672000667643494523026663999912868244 : Int)
local notation "MAX₁₀₀₀" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639 : Int)

/-- The largest `uint112`. -/
local notation "MAX112" => (5192296858534827628530496329220095 : Int)

/-- The parameters, the last one first. -/
abbrev Ps : Ctx := [.val .uint, .val .uint, .val .uint]

/-- The frame of an `ensures`: the result, the snapshots, the parameters. -/
abbrev Es : Ctx := .val .uint :: .oldNet :: .old :: Ps

def quoteCall : Fml UniswapV2Library [] := dl!{ [ uint z = quote(a, x, r); ] true }
def outCall : Fml UniswapV2Library [] := dl!{ [ uint z = getAmountOut(a, x, r); ] true }
def inCall : Fml UniswapV2Library [] := dl!{ [ uint z = getAmountIn(y, x, r); ] true }

/-! ## Checked arithmetic, evaluated -/

/-- A checked `uint` result in range, as the run and as a clause compute it. -/
theorem checked {n : Int} (h₀ : 0 ≤ n) (h₁ : n ≤ MAX) :
    PrimTy.uint.ofInt? n = some ⟨n, CloseS.inRange_uint_of h₀ (by omega)⟩ ∧ 0 ≤ n ∧
      n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
      CloseS.uintOf n = ⟨n, CloseS.inRange_uint_of h₀ (by omega)⟩ :=
  ⟨dif_pos _, h₀, by omega, dif_pos _⟩

/-- …and past the range. -/
theorem overflow {n : Int} (h : ¬ n ≤ MAX) :
    PrimTy.uint.ofInt? n = none ∧
      ¬ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  ⟨dif_neg (by simp only [PrimTy.inRange, decide_eq_true_eq]; omega), by omega⟩

/-- A `uint` is in range. -/
theorem range (a : PrimTy.uint.Denote) : 0 ≤ a.val ∧ a.val ≤ MAX :=
  ⟨(CloseS.uintRange a).1, Int.le_of_lt_add_one (CloseS.uintRange a).2⟩

/-- A bound by a quotient bounds the product. -/
theorem le_tdiv {a b M : Int} (hM : 0 ≤ M) (hb : 0 < b) : a ≤ M.tdiv b ↔ a * b ≤ M := by
  rw [Int.tdiv_eq_ediv_of_nonneg hM, Int.le_ediv_iff_mul_le hb]

/-- A quotient of naturals is at most the dividend. -/
theorem tdiv_range {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) : 0 ≤ n.tdiv d ∧ n.tdiv d ≤ n := by
  rw [Int.tdiv_eq_ediv_of_nonneg hn]
  exact ⟨Int.ediv_nonneg hn (Int.le_of_lt hd), Int.ediv_le_self _ hn⟩

/-- A quotient by more than `1` leaves room for `+ 1`. -/
theorem tdiv_succ {n d : Int} (hn : 0 ≤ n) (h : n ≤ MAX) (hd : 1 < d) :
    0 ≤ n.tdiv d ∧ n.tdiv d ≤ MAX₁ := by
  refine ⟨(tdiv_range hn (by omega)).1, ?_⟩
  rw [Int.tdiv_eq_ediv_of_nonneg hn]
  exact Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega))

/-- A comparison's typed Boolean, at each comparison the clauses use. -/
theorem decide_cmp (p : Prop) [Decidable p] :
    (@Eq (BinOp.gt.ret .uint).Denote (decide p) true ↔ p) ∧
      (@Eq (BinOp.lt.ret .uint).Denote (decide p) true ↔ p) ∧
      (@Eq (BinOp.le.ret .uint).Denote (decide p) true ↔ p) :=
  ⟨decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff⟩

/-- A clause over `uint` locals, read at the integers they hold. -/
macro "eval_fml" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp only [close_rw_s]
   simp [State.locV, State.getV, TEnv.get, LTy.VDen.ofT, decide_cmp, $ts,*]))

/-- A body's run, each check decided by the facts given. -/
macro "eval_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [CallRet.enterT, Prog.run, Prog.runR, Prog.runC, Stmt.runC, Stmt.runR, TRun.seq,
    TRun.nil, TRun.require, TRun.assignLocal, TRun.declLocal, Val.evalT, Simple.evalT,
    BinOp.shortT, BinOp.evalT, BinOp.evalNum, BinOp.evalBool, BinOp.arithInt, TEnv.get, TEnv.set,
    bind, Except.bind, pure, Except.pure, Except.map, TRes.ofOpt, PrimTy.ofLit, boolT, State.push,
    State.setLocal, $ts,*])

/-! ## `quote` -/

/-- `requires` of `quote`: `amountA * reserveB` is within `uint`. -/
abbrev quoteReq : Fml UniswapV2Library Ps :=
  cdlIn![uint se1, uint se2, uint se3]{
    se1 > 0 ∧ se2 > 0 ∧ se3 > 0 ∧
      se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se3 }

/-- `ensures` of `quote`, the port's. -/
abbrev quoteEns : Fml UniswapV2Library Es :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{
    se1 > 0 ∧ se2 > 0 ∧ se3 > 0 ∧ res = se1 * se3 / se2 }

/-- `quoteReq` on the integers. -/
theorem quoteReq_iff (σ : State UniswapV2Library Ps) :
    holds σ quoteReq ↔ 0 < σ.env.2.2.1.1 ∧ 0 < σ.env.2.1.1 ∧ 0 < σ.env.1.1 ∧
      σ.env.2.2.1.1 * σ.env.1.1 ≤ MAX := by
  obtain ⟨st, H, hp, ⟨r, x, a, ⟨⟩⟩, nt, sb, tx⟩ := σ
  by_cases h3 : 0 < r.1
  · have d := tdiv_range (n := MAX) (by decide) h3
    eval_fml [h3, Int.ne_of_gt h3, checked d.1 d.2, le_tdiv]
  · eval_fml [h3]

/-- **`quote`** returns the pro-rata amount where `quoteReq` holds, and reverts elsewhere. -/
theorem quote_total :
    TotalSpec (call_part% 1 quoteCall) (call_part% 2 quoteCall) quoteReq quoteEns .tt := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩ <;> rw [quoteReq_iff] at h <;>
    obtain ⟨st, H, hp, ⟨r, x, a, ⟨⟩⟩, nt, sb, tx⟩ := σ <;> simp only at h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have p := Int.mul_nonneg (Int.le_of_lt h1) (Int.le_of_lt h3)
    have d := tdiv_range p h2
    have e := And.intro (checked p h4) (checked d.1 (Int.le_trans d.2 h4))
    eval_run [h1, h2, h3, e, Int.ne_of_gt h2]
    refine ⟨⟨?_, trivial⟩, nofun⟩
    show holds (Γ := Es) ⟨st, H, hp, (⟨_, _⟩, nt, st, r, x, a, ()), nt, sb, tx⟩ quoteEns
    eval_fml [h1, h2, h3, e, Int.ne_of_gt h2]
  · by_cases h1 : 0 < a.1 <;> by_cases h2 : 0 < x.1 <;> by_cases h3 : 0 < r.1
    · simp only [h1, h2, h3, true_and] at h
      eval_run [h1, h2, h3, overflow h]
    all_goals eval_run [h1, h2, h3]

/-! ## `getAmountOut` -/

/-- `requires` of `getAmountOut`: `amountIn * 997`, its product with `reserveOut`,
`reserveIn * 1000` and the denominator are within `uint`, in evaluation order. -/
abbrev outReq : Fml UniswapV2Library Ps :=
  cdlIn![uint se1, uint se2, uint se3]{
    se1 > 0 ∧ se2 > 0 ∧ se3 > 0 ∧
      se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / 997 ∧
      se1 * 997 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se3 ∧
      se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / 1000 ∧
      se2 * 1000 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se1 * 997 }

/-- `ensures` of `getAmountOut`, the port's. -/
abbrev outEns : Fml UniswapV2Library Es :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{
    se1 > 0 ∧ se2 > 0 ∧ se3 > 0 ∧ res = se1 * 997 * se3 / (se2 * 1000 + se1 * 997) }

/-- `outReq` on the integers. -/
theorem outReq_iff (σ : State UniswapV2Library Ps) :
    holds σ outReq ↔ 0 < σ.env.2.2.1.1 ∧ 0 < σ.env.2.1.1 ∧ 0 < σ.env.1.1 ∧
      σ.env.2.2.1.1 * 997 ≤ MAX ∧ σ.env.2.2.1.1 * 997 * σ.env.1.1 ≤ MAX ∧
      σ.env.2.1.1 * 1000 ≤ MAX ∧ σ.env.2.1.1 * 1000 + σ.env.2.2.1.1 * 997 ≤ MAX := by
  obtain ⟨st, H, hp, ⟨r, x, a, ⟨⟩⟩, nt, sb, tx⟩ := σ
  have ra := range a; have rx := range x
  by_cases h3 : 0 < r.1
  · have d := tdiv_range (n := MAX) (by decide) h3
    have e := checked d.1 d.2
    by_cases h4 : a.1 * 997 ≤ MAX
    · have e4 := checked (by omega) h4
      have e5 := checked (n := MAX - a.1 * 997) (by omega) (by omega)
      by_cases h6 : x.1 * 1000 ≤ MAX
      · have e6 := checked (by omega) h6
        eval_fml [h3, Int.ne_of_gt h3, e, h4, e4, e5, h6, e6, le_tdiv]
        omega
      · eval_fml [h6, show ¬ x.1 ≤ MAX₁₀₀₀ by omega]
    · eval_fml [h4, show ¬ a.1 ≤ MAX₉₉₇ by omega]
  · eval_fml [h3]

/-- The run of `getAmountOut`: any `ensures` that follows from the returned quotient and the
checks passed gives a total specification. -/
theorem getAmountOut_total_of {ens : Fml UniswapV2Library Es}
    (he : ∀ st H hp nt sb tx (y r x a : PrimTy.uint.Denote), 0 < a.1 → 0 < x.1 → 0 < r.1 →
      a.1 * 997 * r.1 ≤ MAX → x.1 * 1000 + a.1 * 997 ≤ MAX →
      y.1 = (a.1 * 997 * r.1).tdiv (x.1 * 1000 + a.1 * 997) →
      holds (Γ := Es) ⟨st, H, hp, (y, nt, st, r, x, a, ()), nt, sb, tx⟩ ens) :
    TotalSpec (call_part% 1 outCall) (call_part% 2 outCall) outReq ens .tt := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩ <;> rw [outReq_iff] at h <;>
    obtain ⟨st, H, hp, ⟨r, x, a, ⟨⟩⟩, nt, sb, tx⟩ := σ <;> simp only at h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have p := Int.mul_nonneg (a := a.1 * 997) (by omega) (Int.le_of_lt h3)
    have hd : 0 < x.1 * 1000 + a.1 * 997 := by omega
    have d := tdiv_range p hd
    eval_run [h1, h2, h3, checked (by omega) h4, checked p h5, checked (by omega) h6,
      checked (by omega) h7, checked d.1 (Int.le_trans d.2 h5), Int.ne_of_gt hd]
    exact ⟨⟨he _ _ _ _ _ _ ⟨_, _⟩ r x a h1 h2 h3 h5 h7 rfl, trivial⟩, nofun⟩
  · by_cases h1 : 0 < a.1 <;> by_cases h2 : 0 < x.1 <;> by_cases h3 : 0 < r.1
    · simp only [h1, h2, h3, true_and] at h
      by_cases h4 : a.1 * 997 ≤ MAX
      · have e4 := checked (by omega) h4
        by_cases h5 : a.1 * 997 * r.1 ≤ MAX
        · have e5 := checked (Int.mul_nonneg (a := a.1 * 997) (by omega) (Int.le_of_lt h3)) h5
          by_cases h6 : x.1 * 1000 ≤ MAX
          · have e6 := checked (by omega) h6
            have e7 := overflow (n := x.1 * 1000 + a.1 * 997)
              (by simpa only [h4, h5, h6, true_and] using h)
            eval_run [h1, h2, h3, e4, e5, e6, e7]
          · eval_run [h1, h2, h3, e4, e5, overflow h6]
        · eval_run [h1, h2, h3, e4, overflow h5]
      · eval_run [h1, h2, h3, overflow h4]
    all_goals eval_run [h1, h2, h3]

/-- **`getAmountOut`** returns the output after the fee where `outReq` holds, and reverts
elsewhere. -/
theorem getAmountOut_total :
    TotalSpec (call_part% 1 outCall) (call_part% 2 outCall) outReq outEns .tt :=
  getAmountOut_total_of fun st H hp nt sb tx y r x a h1 h2 h3 h5 h7 hy => by
    have p := Int.mul_nonneg (a := a.1 * 997) (by omega) (Int.le_of_lt h3)
    eval_fml [h1, h2, h3, checked (n := a.1 * 997) (by omega) (by omega), checked p h5,
      checked (n := x.1 * 1000) (by omega) (by omega), checked (by omega) h7,
      show x.1 * 1000 + a.1 * 997 ≠ 0 by omega, ← hy,
      checked (range y).1 (range y).2]
    rfl

/-! ## `getAmountIn` -/

/-- `requires` of `getAmountIn` but for `amountOut < reserveOut`: positivity, `reserveIn *
amountOut`, its product with `1000`, and, for an output below the reserve, the denominator and the
final `+ 1` are within `uint`. The guard keeps the clause defined elsewhere (`lt_of_quotient`). -/
abbrev inBounds : Fml UniswapV2Library Ps :=
  cdlIn![uint se1, uint se2, uint se3]{
    se1 > 0 ∧ se2 > 0 ∧ se3 > 0 ∧
      se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se1 ∧
      se2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / 1000 ∧
      (se1 < se3 →
        se3 - se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / 997 ∧
          se2 * se1 * 1000 / ((se3 - se1) * 997) <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935 - 1) }

/-- `requires` of `getAmountIn`: `inBounds` and `amountOut < reserveOut`. -/
abbrev inReq : Fml UniswapV2Library Ps :=
  .and inBounds cdlIn![uint se1, uint se2, uint se3]{ se1 < se3 }

/-- `ensures` of `getAmountIn`, the port's. -/
abbrev inEns : Fml UniswapV2Library Es :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{
    se1 > 0 ∧ se1 < se3 ∧ se2 > 0 ∧ res = se2 * se1 * 1000 / ((se3 - se1) * 997) + 1 }

/-- `inReq` on the integers. The other conjuncts follow: `reserveOut > 0`, the bound of
`reserveIn * amountOut`, and the final `+ 1`, the quotient being at most `MAX / 997`. -/
theorem inReq_iff (σ : State UniswapV2Library Ps) :
    holds σ inReq ↔ 0 < σ.env.2.2.1.1 ∧ 0 < σ.env.2.1.1 ∧ σ.env.2.2.1.1 < σ.env.1.1 ∧
      σ.env.2.1.1 * σ.env.2.2.1.1 * 1000 ≤ MAX ∧ (σ.env.1.1 - σ.env.2.2.1.1) * 997 ≤ MAX := by
  obtain ⟨st, H, hp, ⟨r, x, y, ⟨⟩⟩, nt, sb, tx⟩ := σ
  have ry := range y; have rx := range x; have rr := range r
  by_cases h1 : 0 < y.1
  case neg => eval_fml [h1]
  by_cases h6 : y.1 < r.1
  case neg => eval_fml [h6]
  have h3 : 0 < r.1 := by omega
  have p := Int.mul_nonneg rx.1 ry.1
  have dy := tdiv_range (n := MAX) (by decide) h1
  have s := checked (n := r.1 - y.1) (by omega) (by omega)
  by_cases h4 : x.1 * y.1 * 1000 ≤ MAX
  case neg =>
    by_cases h4' : x.1 * y.1 ≤ MAX
    · eval_fml [h4, checked p h4', show ¬ x.1 * y.1 ≤ MAX₁₀₀₀ by omega]
    · eval_fml [h1, Int.ne_of_gt h1, checked dy.1 dy.2, le_tdiv, h4, h4']
  have e4 := checked p (by omega)
  have e5 := checked (by omega) h4
  by_cases h7 : (r.1 - y.1) * 997 ≤ MAX
  case neg =>
    eval_fml [h7, s, show y.1 ≤ r.1 by omega, show ¬ r.1 - y.1 ≤ MAX₉₉₇ by omega]
  have hd : 0 < (r.1 - y.1) * 997 := by omega
  have q := tdiv_succ e5.2.1 h4 (d := (r.1 - y.1) * 997) (by omega)
  eval_fml [h1, h3, h6, Int.ne_of_gt h1, checked dy.1 dy.2, le_tdiv, e4, e5, s, h4, h7,
    show y.1 ≤ r.1 by omega, checked (by omega) h7, Int.ne_of_gt hd, checked q.1 (by omega), q.2,
    show x.1 * y.1 ≤ MAX by omega, show x.1 * y.1 ≤ MAX₁₀₀₀ by omega,
    show r.1 - y.1 ≤ MAX₉₉₇ by omega]

/-- **`getAmountIn`** returns the input before the fee, rounded up, where `inReq` holds, and
reverts elsewhere. -/
theorem getAmountIn_total :
    TotalSpec (call_part% 1 inCall) (call_part% 2 inCall) inReq inEns .tt := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩ <;> rw [inReq_iff] at h <;>
    obtain ⟨st, H, hp, ⟨r, x, y, ⟨⟩⟩, nt, sb, tx⟩ := σ <;> simp only at h <;>
    have ry := range y <;> have rx := range x <;> have rr := range r <;>
    have p := Int.mul_nonneg rx.1 ry.1
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h3' : 0 < r.1 := by omega
    have hd : 0 < (r.1 - y.1) * 997 := by omega
    have e5 := checked (by omega) h4
    have e6 := checked (n := r.1 - y.1) (by omega) (by omega)
    have e7 := And.intro (checked p (by omega)) (checked (by omega) h5)
    have q := tdiv_succ e5.2.1 h4 (d := (r.1 - y.1) * 997) (by omega)
    have e8 := checked q.1 (by omega)
    have e9 := checked (n := (x.1 * y.1 * 1000).tdiv ((r.1 - y.1) * 997) + 1) (by omega) (by omega)
    eval_run [h1, h2, h3', e5, e6, e7, e8, e9, Int.ne_of_gt hd]
    refine ⟨⟨?_, trivial⟩, nofun⟩
    show holds (Γ := Es) ⟨st, H, hp, (⟨_, _⟩, nt, st, r, x, y, ()), nt, sb, tx⟩ inEns
    eval_fml [h1, h2, h3, h3', e5, e6, e7, e8, e9, Int.ne_of_gt hd, show y.1 ≤ r.1 by omega]
  · by_cases h1 : 0 < y.1 <;> by_cases h2 : 0 < x.1 <;> by_cases h3 : 0 < r.1
    · simp only [h1, h2, true_and] at h
      by_cases h4' : x.1 * y.1 ≤ MAX
      · have e4 := checked p h4'
        by_cases h4 : x.1 * y.1 * 1000 ≤ MAX
        · have e5 := checked (by omega) h4
          rcases Int.lt_trichotomy y.1 r.1 with h6 | h6 | h6
          · have e6 := checked (n := r.1 - y.1) (by omega) (by omega)
            have e7 := overflow (n := (r.1 - y.1) * 997) (by simpa only [h4, h6, true_and] using h)
            eval_run [h1, h2, h3, e4, e5, e6, e7]
          · have e6 : PrimTy.uint.ofInt? (r.1 - y.1) = some ⟨0, rfl⟩ := by
              rw [h6, Int.sub_self]; rfl
            eval_run [h1, h2, h3, e4, e5, e6, checked (n := 0) (by decide) (by decide)]
          · have e6 : PrimTy.uint.ofInt? (r.1 - y.1) = none :=
              dif_neg (by simp only [PrimTy.inRange, decide_eq_true_eq]; omega)
            eval_run [h1, h2, h3, e4, e5, e6]
        · eval_run [h1, h2, h3, e4, overflow h4]
      · eval_run [h1, h2, h3, overflow h4']
    all_goals eval_run [h1, h2, h3]

/-! ## The fee formula -/

/-- The quoted output is below the reserve. -/
theorem getAmountOut_lt {a x r : Int} (ha : 0 < a) (hx : 0 < x) (hr : 0 < r) :
    a * 997 * r / (x * 1000 + a * 997) < r := by
  refine (Int.ediv_lt_iff_lt_mul (by omega)).mpr ?_
  have h := Int.mul_pos hr (show 0 < x * 1000 by omega)
  rw [Int.mul_add, Int.mul_comm (a * 997) r]
  omega

/-- A swap at the quoted output `y` does not decrease the product:
`(x + a) * (r - y) >= x * r`. -/
theorem getAmountOut_k_le {a x r : Int} (ha : 0 < a) (hx : 0 < x) (hr : 0 < r) :
    x * r ≤ (x + a) * (r - a * 997 * r / (x * 1000 + a * 997)) := by
  have hq := Int.ediv_mul_le (a * 997 * r) (show x * 1000 + a * 997 ≠ 0 by omega)
  have h0 : 0 ≤ a * 997 * r / (x * 1000 + a * 997) :=
    Int.ediv_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hr)) (by omega)
  generalize a * 997 * r / (x * 1000 + a * 997) = y at hq h0 ⊢
  have h1 := Int.mul_nonneg h0 (Int.le_of_lt hx)
  have e1 : y * (x * 1000 + a * 997) = 1000 * (y * x) + 997 * (y * a) := by grind
  have e2 : a * 997 * r = 997 * (a * r) := by grind
  have e3 : (x + a) * (r - y) = x * r + a * r - y * x - y * a := by grind
  omega

/-! ## Inputs within `uint112` -/

/-- Positive amounts and reserves within `uint112`. -/
abbrev uint112In : Fml UniswapV2Library Ps :=
  cdlIn![uint se1, uint se2, uint se3]{
    se1 > 0 ∧ se2 > 0 ∧ se3 > 0 ∧ se1 <= 5192296858534827628530496329220095 ∧
      se2 <= 5192296858534827628530496329220095 ∧ se3 <= 5192296858534827628530496329220095 }

/-- `uint112In` on the integers. -/
theorem uint112In_iff (σ : State UniswapV2Library Ps) :
    holds σ uint112In ↔ 0 < σ.env.2.2.1.1 ∧ 0 < σ.env.2.1.1 ∧ 0 < σ.env.1.1 ∧
      σ.env.2.2.1.1 ≤ MAX112 ∧ σ.env.2.1.1 ≤ MAX112 ∧ σ.env.1.1 ≤ MAX112 := by
  obtain ⟨st, H, hp, ⟨r, x, a, ⟨⟩⟩, nt, sb, tx⟩ := σ
  eval_fml []

/-- `uint112` inputs meet `requires` of `quote`. -/
theorem quote_uint112 (σ : State UniswapV2Library Ps) (h : holds σ uint112In) :
    holds σ quoteReq := by
  rw [uint112In_iff] at h; rw [quoteReq_iff]
  have := Int.mul_le_mul h.2.2.2.1 h.2.2.2.2.2 (by omega) (by decide); omega

/-- `uint112` inputs meet `requires` of `getAmountOut`. -/
theorem getAmountOut_uint112 (σ : State UniswapV2Library Ps) (h : holds σ uint112In) :
    holds σ outReq := by
  rw [uint112In_iff] at h; rw [outReq_iff]
  have := Int.mul_le_mul (show σ.env.2.2.1.1 * 997 ≤ MAX112 * 997 by omega) h.2.2.2.2.2
    (by omega) (by decide); omega

/-- `uint112` inputs with `amountOut < reserveOut` meet `requires` of `getAmountIn`: the bound
suffices. -/
theorem getAmountIn_uint112 (σ : State UniswapV2Library Ps) (h : holds σ uint112In)
    (hlt : holds σ cdlIn![uint se1, uint se2, uint se3]{ se1 < se3 }) : holds σ inReq := by
  rw [uint112In_iff] at h; rw [inReq_iff]
  have hlt : σ.env.2.2.1.1 < σ.env.1.1 := by
    obtain ⟨st, H, hp, ⟨r, x, y, ⟨⟩⟩, nt, sb, tx⟩ := σ
    revert hlt; eval_fml []
  have := Int.mul_le_mul h.2.2.2.2.1 h.2.2.2.1 (by omega) (by decide); omega

/-! ## Without `amountOut < reserveOut` -/

/-- **Control**: without `amountOut < reserveOut` it is no total specification, whatever its
`ensures`: at `amountOut = reserveIn = reserveOut = 1` the call divides by `0` and reverts. -/
theorem getAmountIn_not_total (ens frame : Fml UniswapV2Library Es) :
    ¬ TotalSpec (call_part% 1 inCall) (call_part% 2 inCall) inBounds ens frame := by
  let one : PrimTy.uint.Denote := ⟨1, by decide⟩
  let σ : State UniswapV2Library Ps := (State.init _).withEnv (Γ := []) (one, one, one, ())
  refine TotalSpec.not_of_reverts σ ?_ (getAmountIn_total.revert σ ?_)
  · eval_fml [σ, one, State.withEnv, checked (n := MAX) (by decide) (by decide),
      checked (n := 1) (by decide) (by decide)]
  · rw [inReq_iff]; exact fun h => absurd h.2.2.1 (by decide)

/-- Why `inBounds` guards the quotient: a clause that reads it unguarded already says
`amountOut < reserveOut`, as the checked difference or the division fails otherwise. -/
theorem lt_of_quotient (σ : State UniswapV2Library Ps)
    (h : holds σ cdlIn![uint se1, uint se2, uint se3]{
      se2 * se1 * 1000 / ((se3 - se1) * 997) <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 - 1 }) :
    holds σ cdlIn![uint se1, uint se2, uint se3]{ se1 < se3 } := by
  obtain ⟨st, H, hp, ⟨r, x, y, ⟨⟩⟩, nt, sb, tx⟩ := σ
  have ry := range y; have rx := range x; have rr := range r
  rcases Int.lt_trichotomy y.1 r.1 with h6 | h6 | h6
  · eval_fml [h6]
  · revert h
    have p := Int.mul_nonneg rx.1 rr.1
    by_cases h4 : x.1 * r.1 * 1000 ≤ MAX
    · eval_fml [h6, checked p (by omega), checked (by omega) h4,
        checked (n := 0) (by decide) (by decide)]
    · by_cases h4' : x.1 * r.1 ≤ MAX
      · eval_fml [h6, checked p h4', overflow h4]
      · eval_fml [h6, overflow h4']
  · revert h; eval_fml [h6, show ¬ y.1 ≤ r.1 by omega]

/-! ## The port's obligations, at the call -/

/-- `T x; P` at the box, from `P` at every value of `x`: `uint y = f(..);` puts its
call at the head. -/
theorem valid_declThen {C : Contract} {Γ Γ₁ Γ₀ : Ctx} {H : Hyps C [] Γ} {p : PrimTy}
    {x : Var} {P : Prog C (.val p :: Γ) Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (h : Fml.Valid ((H.bind .box x (.val p)).wrap (.modal .box P κ φ))) :
    Fml.Valid (H.wrap (.modal .box (.cons (.declLocal p x none) P) κ φ)) := by
  refine fun σ => Hyps.wrap_mono H (fun σ hσ => ?_) σ (h σ)
  have := (holds_modal_iff _ _ _ _).1 (hσ (PrimTy.dflt p))
  rwa [holds_modal_iff, Prog.runSt_cons, Stmt.runSt_declLocal_none]

/-- `getAmountOut` returns less than the reserve and, for `uint112` inputs, an output that does not
decrease the product. -/
theorem getAmountOut_fee_total :
    TotalSpec (call_part% 1 outCall) (call_part% 2 outCall) outReq
      cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{
        res < se3 ∧
          ((se1 <= 5192296858534827628530496329220095 ∧ se2 <= 5192296858534827628530496329220095 ∧
            se3 <= 5192296858534827628530496329220095) →
              (se2 + se1) * (se3 - res) >= se2 * se3) } .tt :=
  getAmountOut_total_of fun st H hp nt sb tx y r x a h1 h2 h3 _ _ hy => by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt h3))] at hy
    have hl := hy ▸ getAmountOut_lt h1 h2 h3
    have hk := hy ▸ getAmountOut_k_le h1 h2 h3
    have ry := range y
    by_cases b : a.1 ≤ MAX112 ∧ x.1 ≤ MAX112 ∧ r.1 ≤ MAX112
    · have b1 := Int.mul_le_mul (show x.1 + a.1 ≤ 2 * MAX112 by omega)
        (show r.1 - y.1 ≤ MAX112 by omega) (by omega) (by decide)
      have b0 := Int.mul_nonneg (Int.le_of_lt h2) (Int.le_of_lt h3)
      eval_fml [hl, b, checked (n := x.1 + a.1) (by omega) (by omega), Int.le_of_lt hl,
        checked (n := r.1 - y.1) (by omega) (by omega), checked b0 (by omega),
        checked (Int.le_trans b0 hk) (by omega), hk]
    · eval_fml [hl]; omega

/-- The port's `getAmountOut_below_reserve`. -/
theorem getAmountOut_below_reserve_valid : ⊨ᶠ getAmountOut_below_reserve := by
  unfold getAmountOut_below_reserve
  refine valid_declThen (H := ((Hyps.nil.all _ _).all _ _).all _ _) ?_
  simp only [Hyps.wrap]
  total_contract .pure getAmountOut_fee_total
  all_goals (sol_symex; sol_close)

/-- The port's `getAmountOut_k`. -/
theorem getAmountOut_k_valid : ⊨ᶠ getAmountOut_k := by
  unfold getAmountOut_k
  refine valid_declThen (H := (((Hyps.nil.all _ _).all _ _).all _ _).pre _) ?_
  simp only [Hyps.wrap]
  total_contract .pure getAmountOut_fee_total
  all_goals (sol_symex; sol_close)

/-- The port's `getAmountIn_obligation`. -/
theorem getAmountIn_obligation_valid : ⊨ᶠ getAmountIn_obligation := by
  unfold getAmountIn_obligation
  refine valid_declThen (H := (((Hyps.nil.bind _ _ _).bind _ _ _).bind _ _ _).pre _) ?_
  simp only [Hyps.wrap]
  total_contract .pure ⟨getAmountIn_total.normal, getAmountIn_total.revert⟩
  all_goals (sol_symex; sol_close)

-- The specifications and the obligations rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [
    ``quote_total, ``getAmountOut_total, ``getAmountIn_total, ``quote_uint112,
    ``getAmountOut_uint112, ``getAmountIn_uint112, ``getAmountOut_lt, ``getAmountOut_k_le,
    ``getAmountIn_not_total, ``lt_of_quotient, ``getAmountOut_below_reserve_valid,
    ``getAmountOut_k_valid, ``getAmountIn_obligation_valid] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.UniswapV2Library
