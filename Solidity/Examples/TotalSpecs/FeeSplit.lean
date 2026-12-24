import Solidity.Calculus.HashSwap
import Solidity.Examples.Benchmark.Algorithms.LeafKit
import Solidity.Examples.Benchmark.FixedPoint.FeeSplit
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of pro-rata payment splitting

`pendingPayment` and `splitTwo` of `Examples/Benchmark/FixedPoint/FeeSplit.lean`
return exactly where `requires` holds, with `ensures`, and revert elsewhere
(`TotalSpec`). `splitTwo` pays out all of `totalReceived` or one unit less, and
calls `pendingPayment` by its total specification.
Both box obligations of the port follow (`pendingPayment_box`, `splitTwo_box`).

What `sol_symex; sol_close` leaves, proved here:
* `x * y <= c` against `x <= c / y`, a quotient by a symbolic divisor (`fits_iff`);
* `(n / d) * d <= n` (`quot_mul_le`);
* the leaves past two calls run out of heartbeats before the arithmetic, so
  their updates are applied one at a time (`upd_to`).
-/

namespace Solidity.Examples.TotalSpecs.FeeSplit

open Solidity.Examples.Benchmark.FixedPoint.FeeSplit
open Solidity.Examples.Benchmark.Algorithms
open scoped Scoped

local instance : InContract := ⟨FeeSplit⟩

/-- `2 ** 256`. -/
local notation "W" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)
/-- `type(uint256).max / s`, as a clause evaluates it. -/
local notation "maxDiv " s:max =>
  Int.tdiv 115792089237316195423570985008687907853269984665640564039457584007913129639935 s

/-! ## Integer facts -/

/-- A rounded-down quotient times its divisor is at most the dividend. -/
theorem quot_mul_le (n : Int) {d : Int} (hd : 0 < d) : n / d * d ≤ n :=
  Int.ediv_mul_le n (Int.ne_of_gt hd)

/-- Rounded-down parts sum to at most the rounded-down whole. -/
theorem quot_add_le (a b : Int) {d : Int} (hd : 0 < d) : a / d + b / d ≤ (a + b) / d :=
  (Int.le_ediv_iff_mul_le hd).2 <| by
    rw [Int.add_mul]; exact Int.add_le_add (quot_mul_le a hd) (quot_mul_le b hd)

/-- Rounding two parts down loses at most one unit of the whole. -/
theorem quot_add_gap (a b : Int) {d : Int} (hd : 0 < d) : (a + b) / d ≤ a / d + b / d + 1 := by
  have h1 := Int.lt_ediv_add_one_mul_self a hd
  have h2 := Int.lt_ediv_add_one_mul_self b hd
  refine Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul hd).2 ?_)
  simp only [Int.add_mul, Int.one_mul] at *
  omega

/-- Two pro-rata parts of `R` sum to `R` or `R - 1`. -/
theorem parts_bounds {R s t : Int} (h : 0 < s + t) :
    R * s / (s + t) + R * t / (s + t) ≤ R ∧ R ≤ R * s / (s + t) + R * t / (s + t) + 1 := by
  have h1 := quot_add_le (R * s) (R * t) h
  have h2 := quot_add_gap (R * s) (R * t) h
  rw [← Int.mul_add, Int.mul_ediv_cancel _ (Int.ne_of_gt h)] at h1 h2
  exact ⟨h1, h2⟩

/-- A `uint256` is below `2 ** 256`. -/
theorem uint_lt (x : PrimTy.uint.Denote) : x.val < W := by
  have := x.2; simp only [PrimTy.inRange, decide_eq_true_eq] at this; exact this.2

/-- **The final checked addition of `splitTwo` cannot overflow**, whatever the
shares: its sum is at most `totalReceived`, a `uint256`. -/
theorem parts_add_fits (R : PrimTy.uint.Denote) {s t : Int} (h : 0 < s + t) :
    R.val * s / (s + t) + R.val * t / (s + t) < W :=
  Int.lt_of_le_of_lt (parts_bounds h).1 (uint_lt R)

/-- Two `uint256` values' sum, where it fits. -/
theorem sum_uint {s t : PrimTy.uint.Denote} (h : s.val + t.val < W) :
    ∃ T : PrimTy.uint.Denote, T.val = s.val + t.val :=
  (uint_witness _ (Int.add_nonneg (uint_nonneg s) (uint_nonneg t)) h).imp fun _ h => h.2

/-- `R <= type(uint256).max / s` says that `R * s` fits, and the quotient does. -/
theorem maxDiv_spec {s : Int} (hs : 0 < s) (R : Int) :
    0 ≤ maxDiv s ∧ maxDiv s < W ∧ (R ≤ maxDiv s ↔ R * s < W) := by
  have hM : (0 : Int) ≤ W - 1 := by decide
  have h0 := Int.ediv_nonneg hM (Int.le_of_lt hs)
  have h1 := Int.ediv_le_self s hM
  have h2 := Int.le_ediv_iff_mul_le (a := R) (b := W - 1) hs
  simp only [Int.reduceSub] at h0 h1 h2
  rw [Int.tdiv_eq_ediv_of_nonneg (by decide)]
  omega

/-- The clause `s == 0 || R <= type(uint256).max / s` as the closer leaves it. -/
theorem fits_iff {s : Int} (hs : 0 ≤ s) (R : Int) :
    (¬s = 0 → ¬((0 ≤ maxDiv s → maxDiv s < W → R ≤ maxDiv s) →
      ¬((0 ≤ maxDiv s → ¬maxDiv s < W) → False))) ↔ R * s < W := by
  by_cases hs0 : s = 0
  · simp [hs0]
  have := maxDiv_spec (show 0 < s by omega) R
  omega

/-! ## `pendingPayment` -/

def payCall : Fml FeeSplit [] := dl!{ [ uint z = pendingPayment(R, s, T, r); ] true }

/-- `requires totalShares > 0 && (shares == 0 || totalReceived <=
type(uint256).max / shares) && alreadyReleased <= totalReceived * shares /
totalShares;`: the division bounds the product and cannot overflow. -/
abbrev payReq : Fml FeeSplit [.val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, uint se4]{
    se3 > 0 ∧
      (se2 == 0 ∨
        se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se2) ∧
      se4 <= se1 * se2 / se3 }

/-- `ensures result == totalReceived * shares / totalShares - alreadyReleased &&
(result + alreadyReleased) * totalShares <= totalReceived * shares;`. -/
abbrev payEns : Fml FeeSplit
    ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint se1, uint se2, uint se3, uint se4, old, oldNet, uint res]{
    res = se1 * se2 / se3 - se4 ∧ (res + se4) * se3 <= se1 * se2 }

/-- Nothing to frame: the contract has no storage. -/
abbrev noFrame {Γ : Ctx} : Fml FeeSplit Γ := .tt

/-- The normal half: `quot_mul_le` closes what `sol_close` leaves. -/
theorem pendingPayment_normal :
    Fml.Valid (Fml.allArgs (call_part% 0 payCall) (FunContract.obligation (call_part% 1 payCall)
      (call_part% 2 payCall) payReq (.and payEns noFrame) .diamond)) := by
  sol_symex
  algo_leaf
  rename_i R _ _ s _ _ T hT _ r _ _ hT0 _ _ _ _ _ _ _ _ _ _ hn _ _ _ hq0 _
  have hq := quot_mul_le (R * s) hT0
  rw [← Int.tdiv_eq_ediv_of_nonneg hn] at hq
  have hp := Int.mul_nonneg hq0 hT
  simp only [Int.sub_add_cancel]
  omega

/-- The exceptional half: a run that returns met `requires`. -/
theorem pendingPayment_revert :
    Fml.Valid (Fml.allArgs (call_part% 0 payCall) (FunContract.obligation (call_part% 1 payCall)
      (call_part% 2 payCall) (.not payReq) .ff .box)) := by
  sol_symex
  algo_leaf
  rename_i R _ _ s hs _ T _ _ r _ _ _ _ _ _ _ _ _ _ hreq _ hn _ _ _ _ _ _
  exact hreq (by omega) ((fits_iff hs R).2 hn) (by omega)

/-- A call with one `uint` return enters its callee the same way whether the
return is declared, assigned or dropped. -/
theorem enter_uint {Γ Γ' ps : Ctx} (ret : CallRet Γ [.val .uint] Γ') (σ : State FeeSplit ps) :
    ret.enterT σ = ⟨σ.push (t := .val .uint) (PrimTy.dflt .uint), List.prefix_refl _⟩ := by
  cases ret with
  | val p x i => rfl
  | rets bs => cases bs with | snoc bs p x => cases bs; rfl

/-- So a total specification of a `uint` function serves every such call. -/
theorem anyRet {Γ Γ' Δ Δ' ps Γf : Ctx} {ret : CallRet Γ [.val .uint] Γ'}
    {body : Prog FeeSplit ([.val .uint] ++ ps) Γf} {req : Fml FeeSplit ps}
    {ens frame : Fml FeeSplit ([.val .uint] ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame)
    (ret' : CallRet Δ [.val .uint] Δ') : TotalSpec ret' body req ens frame := by
  have e (σ : State FeeSplit ps) : ret'.enterT σ = ret.enterT σ := by rw [enter_uint, enter_uint]
  exact ⟨fun σ hq => e σ ▸ h.normal σ hq, fun σ hq => e σ ▸ h.revert σ hq⟩

/-- **`pendingPayment` returns the pro-rata part less what was released exactly
where `payReq` holds, and reverts elsewhere**, at a call of any form. -/
theorem pendingPayment_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 payCall) payReq payEns noFrame :=
  anyRet (TotalSpec.ofValid' pendingPayment_normal pendingPayment_revert) ret

/-- `payReq` without its condition on `alreadyReleased`. -/
abbrev payReqWeak : Fml FeeSplit [.val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, uint se4]{
    se3 > 0 ∧
      (se2 == 0 ∨
        se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se2) }

/-- `pendingPayment(0, 0, 1, 1)`'s frame. -/
def overReleased : State FeeSplit [.val .uint, .val .uint, .val .uint, .val .uint] :=
  (((((State.init FeeSplit).push (t := .val .uint) (PrimTy.ofLit .uint 0 rfl)).push
    (t := .val .uint) (PrimTy.ofLit .uint 0 rfl)).push
    (t := .val .uint) (PrimTy.ofLit .uint 1 rfl)).push (t := .val .uint) (PrimTy.ofLit .uint 1 rfl))

/-- **Control**: without the condition on `alreadyReleased` it is no total
specification, since `pendingPayment(0, 0, 1, 1)` reverts on `0 - 1`. -/
theorem pendingPayment_not_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    ¬ TotalSpec ret (call_part% 2 payCall) payReqWeak payEns noFrame := by
  refine TotalSpec.not_of_reverts overReleased ?_ ⟨.revert, ?_, .inl rfl⟩
  · unfold overReleased; sol_close_eval; simp
  · rw [enter_uint]; rfl

/-- The clause `s == 0 || R <= type(uint256).max / s` as `sol_close_eval` leaves it. -/
theorem fits_eval {s : Int} (hs : 0 ≤ s) (R : Int) :
    (¬s = 0 → (((if s = 0 then none else some (maxDiv s)).bind PrimTy.uint.ofInt?).bind
      fun b => some (decide (R ≤ b.val))) = some true) ↔ R * s < W := by
  by_cases hs0 : s = 0
  · simp [hs0]
  obtain ⟨h0, h1, h2⟩ := maxDiv_spec (show 0 < s by omega) R
  have hb : 0 ≤ maxDiv s ∧ maxDiv s < Semantics.uintBound := ⟨h0, h1⟩
  simp [hs0, CloseS.ofInt?_uint, hb, CloseS.uintOf_val', h2]

/-- A checked result `n` read by a test `p`, as `sol_close_eval` leaves it. -/
theorem test_eval (n : Int) (p : Int → Bool) :
    ((if 0 ≤ n ∧ n < W then some (CloseS.uintOf n) else none).bind fun b => some (p b.val)) =
      some true ↔ (0 ≤ n ∧ n < W) ∧ p n = true := by
  by_cases h : 0 ≤ n ∧ n < W <;> simp [h]
  rw [CloseS.uintOf_val h]

/-- A checked sum's value. -/
theorem sum_eval {n : Int} {T : PrimTy.uint.Denote} (h : T.val = n) :
    (if 0 ≤ n ∧ n < W then some (CloseS.uintOf n) else none) = some T := by
  have hb : 0 ≤ n ∧ n < W := h ▸ ⟨uint_nonneg T, uint_lt T⟩
  exact (if_pos hb).trans <| congrArg some (Subtype.ext ((CloseS.uintOf_val hb).trans h.symm))

set_option quotPrecheck false in
/-- `R * s / T`, checked, as `sol_close_eval` leaves it. -/
local notation "quotU " R:max s:max T:max => Option.bind
  (if 0 ≤ R * s ∧ R * s < W then some (CloseS.uintOf (R * s)) else none)
  (fun x => (if T = 0 then none else some (Int.tdiv x.val T)).bind PrimTy.uint.ofInt?)

/-- It is the rounded-down quotient exactly where the product fits and `T > 0`. -/
theorem quotU_iff (R s T q : PrimTy.uint.Denote) : quotU R.val s.val T.val = some q ↔
    R.val * s.val < W ∧ 0 < T.val ∧ q.val = R.val * s.val / T.val := by
  have h0 := Int.mul_nonneg (uint_nonneg R) (uint_nonneg s)
  have hT := uint_nonneg T
  by_cases h : R.val * s.val < W
  · by_cases hT0 : T.val = 0
    · simp [hT0]
    · have hb : 0 ≤ R.val * s.val / T.val ∧ R.val * s.val / T.val < Semantics.uintBound :=
        ⟨Int.ediv_nonneg h0 hT, Int.lt_of_le_of_lt (Int.ediv_le_self _ h0) h⟩
      have hp : 0 ≤ R.val * s.val ∧ R.val * s.val < Semantics.uintBound := ⟨h0, h⟩
      have hv := CloseS.uintOf_val hb
      simp only [h0, h, and_self, if_true, Option.bind_some, CloseS.uintOf_val hp, hT0, if_false,
        Int.tdiv_eq_ediv_of_nonneg h0, CloseS.ofInt?_uint, hb, Option.some.injEq, true_and]
      exact ⟨by rintro rfl; exact ⟨by omega, hv⟩, fun h => Subtype.ext (hv.trans h.2.symm)⟩
  · simp [h]

/-- What `payEns` says of a call that releases nothing. -/
theorem payEns_eval {R s T p : PrimTy.uint.Denote}
    (h : some p = (quotU R.val s.val T.val).bind fun x =>
      if 0 ≤ x.val - 0 ∧ x.val - 0 < W then some (CloseS.uintOf (x.val - 0)) else none) :
    R.val * s.val < W ∧ 0 < T.val ∧ p.val = R.val * s.val / T.val := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h.symm
  rw [sum_eval (T := q) (by omega)] at h
  exact (quotU_iff R s T p).1 (hq.trans h)

/-! ## One update at a time -/

/-- `{old := storage ‖ oldNet := net} φ` from `φ` where the snapshots are bound. -/
theorem snap_intro {C : Contract} {Γ : Ctx} {σ : State C Γ} {φ : Fml C (Olds ++ Γ)}
    (h : holds ((σ.push (t := .old) σ.storage).push (t := .oldNet) σ.net) φ) :
    holds σ (.upd .box snapOld φ) :=
  Upd.afterT_intro (fun _ => trivial) fun g σ' hL => by
    obtain rfl : σ.globG = g := Option.some.inj (Eq.trans rfl hL.1)
    have hS : Upd.Lands σ snapOld σ.globG σ.snap := ⟨hL.1, rfl, fun i => by
      cases i with
      | here => rfl
      | there i => cases i with
        | here => rfl
        | there j => rfl⟩
    exact Upd.Lands.eq hS hL ▸ h

/-- `{x := t} φ` for a new local `x`, from `φ` where `x` is `t`'s value. -/
theorem decl_intro {C : Contract} {Γ : Ctx} {m : Modality} {σ : State C Γ} {x : Var}
    {t : Tm C Γ (.val .uint)} {φ : Fml C (.val .uint :: Γ)} {v : PrimTy.uint.Denote}
    (hp : (Upd.nil.decl x (.val t) : Upd C Γ (.val .uint :: Γ)).pushFree = true)
    (ht : t.eval σ = some v) (h : holds (σ.push (t := .val .uint) v) φ) :
    holds σ (.upd m (Upd.nil.decl x (.val t)) φ) :=
  (Decide.Upd.afterT_decl1 m σ x t hp (holds · φ)).2 (by rw [ht]; exact h)

/-- `{i := t} φ` from `φ` where the local `i` is `t`'s value. -/
theorem local_intro {C : Contract} {Γ : Ctx} {m : Modality} {σ : State C Γ} {i : Idx Γ (.val .uint)}
    {t : Tm C Γ (.val .uint)} {φ : Fml C Γ} {v : PrimTy.uint.Denote}
    (hp : (Upd.nil.snoc (.local i (.val t)) : Upd C Γ Γ).pushFree = true)
    (ht : t.eval σ = some v) (h : holds (σ.setLocal i v) φ) :
    holds σ (.upd m (Upd.nil.snoc (.local i (.val t))) φ) :=
  (Decide.Upd.afterT_local1 m σ i t hp (holds · φ)).2 (by rw [ht]; exact h)

/-- Under the box `{i := t} φ` holds where `t` halts. -/
theorem local_halts {C : Contract} {Γ : Ctx} {σ : State C Γ} {i : Idx Γ (.val .uint)}
    {t : Tm C Γ (.val .uint)} {φ : Fml C Γ}
    (hp : (Upd.nil.snoc (.local i (.val t)) : Upd C Γ Γ).pushFree = true)
    (ht : t.eval σ = none) : holds σ (.upd .box (Upd.nil.snoc (.local i (.val t))) φ) :=
  (Decide.Upd.afterT_local1 .box σ i t hp (holds · φ)).2 (by rw [ht]; trivial)

/-- The next update gives its local the value `v`. -/
local macro "upd_to " v:term:max : tactic => `(tactic| first
  | refine decl_intro (v := $v) rfl rfl ?_
  | refine local_intro (v := $v) rfl rfl ?_
  | (refine fun (_ : PrimTy.uint.Denote) => (?_ : holds _ _)
     refine local_intro (v := $v) rfl rfl ?_))

/-- The next update gives its local the checked sum `T`, which `h` says fits. -/
local macro "upd_sum " T:term:max ppSpace h:term:max : tactic => `(tactic| (
  try refine fun (_ : PrimTy.uint.Denote) => (?_ : holds _ _)
  refine local_intro (v := $T) rfl ?_ ?_
  · sol_close_eval; exact sum_eval $h))

/-- The parameters of `pendingPayment(R, s, T, 0)`, assigned to a local that starts at `0`. -/
local macro "upd_args " R:term:max ppSpace s:term:max ppSpace T:term:max : tactic => `(tactic| (
  upd_to (PrimTy.ofLit .uint 0 rfl); upd_to $R; upd_to $s; upd_to $T
  upd_to (PrimTy.ofLit .uint 0 rfl)))

/-- The result `p` of `pendingPayment(R, s, T, 0)`, with what `payEns` says of it
(`hp`), assigned. -/
local macro "upd_result " R:term:max ppSpace s:term:max ppSpace T:term:max
    " with " p:ident ppSpace hp:ident : tactic => `(tactic| (
  refine snap_intro ?_
  intro $p:ident hens
  have $hp:ident := payEns_eval (R := $R) (s := $s) (T := $T) (p := $p)
    (by revert hens; sol_close_eval; exact fun h _ => h)
  clear hens
  upd_to $p
  refine (holds_upd_popNil _ _ _ _).2 ?_))

/-! ## `splitTwo` -/

def splitCall : Fml FeeSplit [] := dl!{ [ uint z = splitTwo(R, s, t); ] true }

/-- `requires s1 <= type(uint256).max - s2 && s1 + s2 > 0 &&
(s1 == 0 || totalReceived <= type(uint256).max / s1) &&
(s2 == 0 || totalReceived <= type(uint256).max / s2);`: nothing is asked of
the final addition (`parts_add_fits`). -/
abbrev splitReq : Fml FeeSplit [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3]{
    se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se3 ∧
      se2 + se3 > 0 ∧
      (se2 == 0 ∨
        se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se2) ∧
      (se3 == 0 ∨
        se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / se3) }

/-- `ensures result <= totalReceived && totalReceived - result <= 1;`. -/
abbrev splitEns : Fml FeeSplit ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{ res <= se1 ∧ se1 - res <= 1 }

/-- `splitReq` in integers. -/
theorem splitReq_iff (σ : State FeeSplit []) (R s t : PrimTy.uint.Denote) :
    holds (((σ.push (t := .val .uint) R).push (t := .val .uint) s).push (t := .val .uint) t) splitReq ↔
      s.val + t.val < W ∧ 0 < s.val + t.val ∧ R.val * s.val < W ∧ R.val * t.val < W := by
  sol_close_eval
  have hs := uint_nonneg s; have ht := uint_nonneg t
  rw [fits_eval hs, fits_eval ht, test_eval _ (fun x => decide (s.val ≤ x)),
    test_eval _ (fun x => decide (0 < x)), decide_eq_true_eq, decide_eq_true_eq]
  have := uint_lt t
  omega

/-- `payReq` at a call that releases nothing, as `sol_close_eval` leaves it. -/
theorem payReq_eval {R s T : PrimTy.uint.Denote} (hT : 0 < T.val) (h : R.val * s.val < W) :
    decide (0 < T.val) = true ∧
      (¬s.val = 0 → (((if s.val = 0 then none else some (maxDiv s.val)).bind PrimTy.uint.ofInt?).bind
        fun b => some (decide (R.val ≤ b.val))) = some true) ∧
      ((quotU R.val s.val T.val).bind fun b => some (decide (0 ≤ b.val))) = some true := by
  have h0 := Int.mul_nonneg (uint_nonneg R) (uint_nonneg s)
  obtain ⟨q, _, hq⟩ := uint_witness (R.val * s.val / T.val) (Int.ediv_nonneg h0 (Int.le_of_lt hT))
    (Int.lt_of_le_of_lt (Int.ediv_le_self _ h0) h)
  refine ⟨decide_eq_true hT, (fits_eval (uint_nonneg s) _).2 h, ?_⟩
  rw [(quotU_iff R s T q).2 ⟨h, hT, hq⟩]
  exact congrArg some (decide_eq_true (uint_nonneg q))

/-- From `splitReq` to the arguments of `splitTwo`'s first call. -/
local macro "split_start " R:ident s:ident t:ident T:ident hT:ident h0:ident h1:ident h2:ident :
    tactic => `(tactic| (
  sol_symex
  intro σ $R $s $t hreq
  obtain ⟨hs, $h0, $h1, $h2⟩ := (splitReq_iff σ $R $s $t).1 hreq
  obtain ⟨$T, $hT⟩ := sum_uint hs
  refine snap_intro ?_
  upd_to (PrimTy.ofLit .uint 0 rfl); upd_sum $T $hT; upd_args $R $s $T))

/-- The normal half: each call by `pendingPayment_total`. -/
theorem splitTwo_normal :
    Fml.Valid (Fml.allArgs (call_part% 0 splitCall) (FunContract.obligation (call_part% 1 splitCall)
      (call_part% 2 splitCall) splitReq (.and splitEns noFrame) .diamond)) := by
  iterate 5 sol_step
  total_contract .pure (pendingPayment_total _)
  case pre =>
    split_start R s t T hT h0 h1 h2
    sol_close_eval
    exact fun _ => payReq_eval (by omega) h1
  iterate 12 sol_step
  total_contract .pure (pendingPayment_total _)
  case pre =>
    split_start R s t T hT h0 h1 h2
    upd_result R s T with p hp; upd_sum T hT; upd_args R t T
    sol_close_eval
    exact fun _ => payReq_eval (by omega) h2
  split_start R s t T hT h0 h1 h2
  upd_result R s T with p hp; upd_sum T hT; upd_args R t T
  upd_result R t T with q hq
  have hpq : p.val + q.val = R.val * s.val / (s.val + t.val) + R.val * t.val / (s.val + t.val) := by
    rw [hp.2.2, hq.2.2, hT]
  obtain ⟨P, hP⟩ := sum_uint (s := p) (t := q) (hpq ▸ parts_add_fits R h0)
  obtain ⟨hle, hgap⟩ := parts_bounds (R := R.val) h0
  upd_sum P hP
  sol_close_eval
  have := uint_nonneg P; have := uint_lt R
  exact fun _ => ⟨decide_eq_true (by omega),
    (test_eval _ (fun x => decide (x ≤ 1))).2 ⟨by omega, decide_eq_true (by omega)⟩⟩

/-- The exceptional half: a run that returns met `requires`. -/
theorem splitTwo_revert :
    Fml.Valid (Fml.allArgs (call_part% 0 splitCall) (FunContract.obligation (call_part% 1 splitCall)
      (call_part% 2 splitCall) (.not splitReq) .ff .box)) := by
  iterate 5 sol_step
  total_contract .pure (pendingPayment_total _)
  case pre => sol_symex; sol_close
  iterate 12 sol_step
  total_contract .pure (pendingPayment_total _)
  case pre => sol_symex; sol_close
  sol_symex
  intro σ R s t hreq
  by_cases hs : s.val + t.val < W
  · obtain ⟨T, hT⟩ := sum_uint hs
    refine snap_intro ?_
    upd_to (PrimTy.ofLit .uint 0 rfl); upd_sum T hT; upd_args R s T
    upd_result R s T with p hp; upd_sum T hT; upd_args R t T
    upd_result R t T with q hq
    exact absurd ((splitReq_iff σ R s t).2 ⟨hs, hT ▸ hp.2.1, hp.1, hq.1⟩) hreq
  · refine snap_intro ?_
    upd_to (PrimTy.ofLit .uint 0 rfl)
    refine fun (_ : PrimTy.uint.Denote) => (local_halts rfl ?_ : holds _ _)
    sol_close_eval
    exact if_neg fun h => hs h.2

/-! ## `splitTwo` halts only by a revert -/

/-- A sequence halts only by a revert where its parts do. -/
theorem revertOnly_cons {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (Stmt.run σ s).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have h : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e' => intro h e he; cases he; exact h _ rfl

/-- A declaration halts only by a revert. -/
theorem revertOnly_decl {C : Contract} {Γ : Ctx} (p : PrimTy) (x : Var) (v : Option (Val C Γ p))
    (σ : State C Γ) : (Stmt.run σ (.declLocal p x v)).RevertOnly :=
  match v with
  | none => TRes.RevertOnly.ok _
  | some v => (Val.evalT_revertOnly σ v).bind fun _ => TRes.RevertOnly.ok _

/-- A call halts only by a revert where its body does. -/
theorem revertOnly_call {C : Contract} {Γ ps rs Γ' Γf : Ctx} (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') {body : Prog C (rs ++ ps) Γf} (hb : ∀ σ, (Prog.run σ body).RevertOnly)
    (σ : State C Γ) : (Stmt.run σ (.call f args ret body)).RevertOnly :=
  (Args.evalT_revertOnly σ args).bind fun _ => (hb _).bind fun _ => TRes.RevertOnly.ok _

/-- `splitTwo` halts only by a revert: its two calls run `pendingPayment`. -/
theorem splitTwo_revertOnly (σ : State FeeSplit _) :
    (Prog.run σ (call_part% 2 splitCall)).RevertOnly := by
  have hp : ∀ τ, (Prog.run τ (call_part% 2 payCall)).RevertOnly := Prog.run_revertOnly _ rfl
  exact revertOnly_cons (revertOnly_decl _ _ _) (revertOnly_cons (revertOnly_decl _ _ _)
    (revertOnly_cons (revertOnly_call _ _ _ hp) (revertOnly_cons (revertOnly_decl _ _ _)
    (revertOnly_cons (revertOnly_decl _ _ _) (revertOnly_cons (revertOnly_call _ _ _ hp)
    (Prog.run_revertOnly _ rfl)))))) σ

/-- **`splitTwo` returns `totalReceived` or one unit less exactly where
`splitReq` holds, and reverts elsewhere**, at a call of any form. -/
theorem splitTwo_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 splitCall) splitReq splitEns noFrame := by
  refine anyRet (ret := call_part% 1 splitCall)
    ⟨FunContract.ofValid' splitTwo_normal, fun σ hq => ?_⟩ ret
  have h := FunContract.ofValid' splitTwo_revert σ hq
  have hr := splitTwo_revertOnly ((call_part% 1 splitCall).enterT σ).st
  revert h hr
  cases Prog.run ((call_part% 1 splitCall).enterT σ).st (call_part% 2 splitCall) with
  | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- The remainder `1` is reached: `splitTwo(1, 1, 1)` returns `0`. -/
theorem splitTwo_gap_reached : ⊨ᶠ dl!{ ⟨ uint z = splitTwo(1, 1, 1); ⟩ z == 0 } := by
  sol_symex; sol_close

/-! ## The port's obligations -/

/-- `pendingPayment`'s box obligation, recorded unknown by the port. -/
theorem pendingPayment_box : Fml.Valid pendingPayment_obligation := by
  unfold pendingPayment_obligation; sol_step
  total_contract .pure (pendingPayment_total _) <;> (sol_symex; sol_close)

/-- `splitTwo`'s box obligation, recorded unknown by the port. -/
theorem splitTwo_box : Fml.Valid splitTwo_obligation := by
  unfold splitTwo_obligation; sol_step
  total_contract .pure (splitTwo_total _) <;> (sol_symex; sol_close)

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``pendingPayment_total, ``pendingPayment_not_total, ``splitTwo_total,
      ``splitTwo_gap_reached, ``pendingPayment_box, ``splitTwo_box] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.FeeSplit
