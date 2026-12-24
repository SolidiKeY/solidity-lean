import Solidity.Examples.Benchmark.FixedPoint.RayMath
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of Aave's `rayMul` and `rayDiv`

The bodies are the port's (`Examples/Benchmark/FixedPoint/RayMath.lean`), `ensures` its two
half-up rounding clauses, and `requires` the exact condition under which the body returns.
`rayMul_total` and `rayDiv_total` hold at every call; `rayMul_obligation_valid` and
`rayDiv_obligation_valid` derive from them that the port's two obligations are valid (`⊨ᶠ`, not
the calculus's `⊢`, which the benchmark census records).

Both halves are proved on the typed run, not by `sol_symex; sol_close`: the closer exhausts its
heartbeats on `rayDiv`'s quotient leaf, and `TotalSpec.ofValid'` does not take these bodies
(`Prog.revOnly` refuses a declaration and an `if`).
-/

namespace Solidity.Examples.TotalSpecs.RayMath

open scoped Scoped
open Solidity.Examples.Benchmark.FixedPoint.RayMath
local instance : InContract := ⟨RayMath⟩

/-! ## The arithmetic, over `Nat` -/

/-- `q = (n + d / 2) / d` is `n / d` rounded half up. -/
theorem halfUp_bounds (n : Nat) {d : Nat} (hd : 0 < d) :
    (n + d / 2) / d * d ≤ n + d / 2 ∧ n + d / 2 - (n + d / 2) / d * d < d := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have h := Nat.mod_lt (n + d / 2) hd
  rwa [Nat.mod_eq_sub_div_mul] at h

/-- The guard `a <= (max - h) / b` says that `a * b + h` does not exceed
`max` (`h <= max`: truncated subtraction would lose it). -/
theorem guard_iff (a : Nat) {b h max : Nat} (hb : 0 < b) (hh : h ≤ max) :
    a ≤ (max - h) / b ↔ a * b + h ≤ max := by
  rw [Nat.le_div_iff_mul_le hb]
  omega

/-- `guard_iff` needs `h <= max`. -/
example : ¬ ((0 : Nat) ≤ (0 - 1) / 1 ↔ 0 * 1 + 1 ≤ 0) := by decide

/-! ## Checked `uint` operators, over `Nat` -/

abbrev U := PrimTy.uint.Denote

/-- `type(uint256).max`, `RAY` and `RAY / 2`: plain definitions, so that no
tactic below computes with their digits. -/
def maxN : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
def rayN : Nat := 1000000000000000000000000000
def halfN : Nat := 500000000000000000000000000

/-- A `uint` value as the natural number it is. -/
def nat (x : U) : Nat := x.1.toNat

theorem val_eq (x : U) : x.1 = (nat x : Int) := by
  have h := x.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  exact (Int.toNat_of_nonneg h.1).symm

theorem nat_le (x : U) : nat x ≤ maxN := by
  have h := x.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  have := val_eq x
  have hm : maxN + 1 = 2 ^ 256 := by decide
  omega

theorem ofNat_some {n : Nat} (h : n ≤ maxN) :
    ∃ v : U, PrimTy.uint.ofInt? (n : Int) = some v ∧ nat v = n := by
  have hm : maxN + 1 = 2 ^ 256 := by decide
  obtain ⟨v, hv, e⟩ := Decide.uint_ofInt?_some (n := (n : Int)) (by omega) (by omega)
  exact ⟨v, hv, by rw [nat, e]; rfl⟩

theorem ev_mul {x y : U} (h : nat x * nat y ≤ maxN) :
    ∃ z, BinOp.mul.evalT (p := .uint) rfl x y = some z ∧ nat z = nat x * nat y := by
  obtain ⟨v, hv, e⟩ := ofNat_some h
  refine ⟨v, ?_, e⟩
  show PrimTy.uint.ofInt? (x.1 * y.1) = _
  rw [val_eq x, val_eq y, ← Int.natCast_mul]; exact hv

theorem ev_add {x y : U} (h : nat x + nat y ≤ maxN) :
    ∃ z, BinOp.add.evalT (p := .uint) rfl x y = some z ∧ nat z = nat x + nat y := by
  obtain ⟨v, hv, e⟩ := ofNat_some h
  refine ⟨v, ?_, e⟩
  show PrimTy.uint.ofInt? (x.1 + y.1) = _
  rw [val_eq x, val_eq y, ← Int.natCast_add]; exact hv

theorem ev_sub {x y : U} (h : nat y ≤ nat x) :
    ∃ z, BinOp.sub.evalT (p := .uint) rfl x y = some z ∧ nat z = nat x - nat y := by
  obtain ⟨v, hv, e⟩ := ofNat_some (Nat.le_trans (Nat.sub_le _ (nat y)) (nat_le x))
  refine ⟨v, ?_, e⟩
  show PrimTy.uint.ofInt? (x.1 - y.1) = _
  rw [val_eq x, val_eq y, ← Int.ofNat_sub h]; exact hv

theorem ev_div {x y : U} (h : 0 < nat y) :
    ∃ z, BinOp.div.evalT (p := .uint) rfl x y = some z ∧ nat z = nat x / nat y := by
  obtain ⟨v, hv, e⟩ := ofNat_some (Nat.le_trans (Nat.div_le_self _ (nat y)) (nat_le x))
  refine ⟨v, ?_, e⟩
  have h0 : y.1 ≠ 0 := by rw [val_eq y]; omega
  show (if y.1 = 0 then none else some (x.1.tdiv y.1)).bind PrimTy.uint.ofInt? = _
  rw [if_neg h0, Option.bind_some, val_eq x, val_eq y, ← Int.ofNat_tdiv]; exact hv

theorem ev_le (x y : U) :
    BinOp.le.evalT (p := .uint) rfl x y = some (decide (nat x ≤ nat y)) := by
  show some (decide (x.1 ≤ y.1)) = _
  rw [val_eq x, val_eq y]; simp only [Int.ofNat_le]

theorem ev_lt (x y : U) :
    BinOp.lt.evalT (p := .uint) rfl x y = some (decide (nat x < nat y)) := by
  show some (decide (x.1 < y.1)) = _
  rw [val_eq x, val_eq y]; simp only [Int.ofNat_lt]

/-- The literal `n`, as a program and a formula read it. -/
abbrev lit (n : Int) (h : PrimTy.uint.inRange n = true) : U := PrimTy.uint.ofLit n h

theorem eq_zero_iff (x : U) (h) : x = lit 0 h ↔ nat x = 0 := by
  rw [Subtype.ext_iff, val_eq x]
  show ((nat x : Int) = 0) ↔ _
  omega

theorem ev_eq0 (x : U) (h) :
    BinOp.eqB.evalT (p := .uint) rfl x (lit 0 h) = some (decide (nat x = 0)) := by
  show some (decide (x.1 = 0)) = _
  rw [val_eq x]; simp only [Int.natCast_eq_zero]

theorem ev_ne0 (x : U) (h) :
    BinOp.neB.evalT (p := .uint) rfl x (lit 0 h) = some (!decide (nat x = 0)) := by
  show some (!decide (x.1 = 0)) = _
  rw [val_eq x]; simp only [Int.natCast_eq_zero]

theorem ev_or_false (h) : BinOp.or.evalT (p := .bool) h false false = some false := rfl

/-! ## `rayDiv` -/

def divCall : Fml RayMath [] := dl!{ [ uint z = rayDiv(a, b); ] true }

/-- `requires b != 0 && a <= (type(uint).max - b / 2) / RAY;` -/
def divReq : Fml RayMath [.val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2]{ se2 != 0 ∧
    se1 <= (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
      se2 / 2) / 1000000000000000000000000000 }

/-- The port's two clauses of `rayDiv`. -/
def divEns : Fml RayMath ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint])) :=
  cdlIn![uint se1, uint se2, old, oldNet, uint r]{
    r * se2 <= se1 * 1000000000000000000000000000 + se2 / 2 ∧
      se1 * 1000000000000000000000000000 + se2 / 2 - r * se2 < se2 }

/-- Unfolds runs and readings by the evaluators' equations only. -/
local macro "ray_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Prog.run, Prog.runR, TRun.seq, TRun.ite, TRun.require, TRun.declLocal,
    TRun.assignLocal, TRun.nil, Val.evalT, Simple.evalT, BinOp.shortT, State.push, TEnv.get,
    TRes.ofOpt, bind, Except.bind, pure, Except.pure, Except.map, CallRet.enterT, boolT,
    holds, Tm.denote, Op2.denote, Op0.denote, binopT, Option.bind_some, Option.bind_none,
    $ts,*])

/-- Entering a call of one `uint` return, whatever its target: at `0`. -/
theorem enter_uint {Γ Γ' ps : Ctx} (ret : CallRet Γ [.val .uint] Γ') (σ : State RayMath ps) :
    (ret.enterT σ).st = σ.push (t := .val .uint) (PrimTy.dflt .uint) := by
  cases ret with
  | val => rfl
  | rets bs => cases bs with | snoc bs _ _ => cases bs; rfl

abbrev maxU : U :=
  lit 115792089237316195423570985008687907853269984665640564039457584007913129639935 (by decide)
abbrev rayU : U := lit 1000000000000000000000000000 (by decide)
abbrev halfU : U := lit 500000000000000000000000000 (by decide)

/-- `rayDiv`'s bound on `a`, computed: neither step fails. -/
theorem div_bound (b : U) : ∃ h t u : U,
    BinOp.div.evalT (p := .uint) rfl b (lit 2 (by decide)) = some h ∧
    BinOp.sub.evalT (p := .uint) rfl maxU h = some t ∧
    BinOp.div.evalT (p := .uint) rfl t rayU = some u ∧
    nat h = nat b / 2 ∧ nat u = (maxN - nat b / 2) / rayN := by
  obtain ⟨h, e1, n1⟩ := ev_div (x := b) (y := lit 2 (by decide)) (by decide)
  obtain ⟨t, e2, n2⟩ := ev_sub (x := maxU) (y := h) (nat_le _)
  obtain ⟨u, e3, n3⟩ := ev_div (x := t) (y := rayU) (by decide)
  have n1 : nat h = nat b / 2 := n1
  exact ⟨h, t, u, e1, e2, e3, n1, by rw [n3, n2, n1]; rfl⟩

/-- `divReq` over `Nat`. -/
theorem divReq_iff (σ : State RayMath [.val .uint, .val .uint]) :
    holds σ divReq ↔ nat σ.env.1 ≠ 0 ∧ nat σ.env.2.1 ≤ (maxN - nat σ.env.1 / 2) / rayN := by
  obtain ⟨st, H, hp, ⟨b, a, ⟨⟩⟩, net, sb, tx⟩ := σ
  obtain ⟨h, t, u, e1, e2, e3, -, nu⟩ := div_bound b
  unfold divReq
  ray_simp [e1, e2, e3, ev_le, nu, Option.some.injEq, decide_eq_true_eq, eq_zero_iff, ne_eq]

theorem rayDiv_normal {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    FunContract ret (call_part% 2 divCall) divReq
      (.and divEns cdlIn![uint se1, uint se2, old, oldNet, uint r]{ true }) .diamond := by
  intro σ hq
  obtain ⟨h0, ha⟩ := (divReq_iff σ).1 hq
  rw [enter_uint]
  obtain ⟨st, H, hp, ⟨b, a, ⟨⟩⟩, net, sb, tx⟩ := σ
  have h0 : nat b ≠ 0 := h0
  have ha : nat a ≤ (maxN - nat b / 2) / rayN := ha
  obtain ⟨h, t, u, e1, e2, e3, nh, nu⟩ := div_bound b
  have hr : nat rayU = rayN := rfl
  have fit := (guard_iff (nat a) (b := rayN) (by decide)
    (Nat.le_trans (Nat.div_le_self _ 2) (nat_le b))).1 ha
  obtain ⟨m, e4, nm⟩ := ev_mul (x := a) (y := rayU) (by rw [hr]; omega)
  obtain ⟨n, e5, nn⟩ := ev_add (x := m) (y := h) (by rw [nm, nh, hr]; exact fit)
  obtain ⟨q, e6, nq⟩ := ev_div (x := n) (y := b) (by omega)
  have nn : nat n = nat a * rayN + nat b / 2 := by rw [nn, nm, nh, hr]
  obtain ⟨lo, hi⟩ := halfUp_bounds (nat a * rayN) (d := nat b) (by omega)
  rw [← nn, ← nq] at lo hi
  obtain ⟨k, e7, nk⟩ := ev_mul (x := q) (y := b) (Nat.le_trans lo (nat_le n))
  obtain ⟨d, e8, nd⟩ := ev_sub (x := n) (y := k) (by rw [nk]; exact lo)
  have v1 : decide (nat a ≤ nat u) = true := decide_eq_true (by rw [nu]; exact ha)
  have v0 : decide (nat b = 0) = false := decide_eq_false h0
  ray_simp [ev_ne0, v0, e1, e2, e3, ev_le, v1, e4, e5, e6, Bool.not_false, if_true]
  refine ⟨?_, nofun⟩
  let τ : State RayMath ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint])) :=
    ⟨st, H, hp, (q, net, st, b, a, ()), net, sb, tx⟩
  show holds τ divEns ∧ True
  unfold divEns
  ray_simp [τ, e1, e4, e5, e7, e8, ev_le, ev_lt]
  exact ⟨⟨congrArg some (decide_eq_true (by rw [nk]; exact lo)),
    congrArg some (decide_eq_true (by rw [nd, nk]; exact hi))⟩, trivial⟩

theorem rayDiv_reverts {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    RevertSpec ret (call_part% 2 divCall) divReq := by
  intro σ hq
  rw [divReq_iff] at hq
  refine ⟨.revert, ?_, .inl rfl⟩
  rw [enter_uint]
  obtain ⟨st, H, hp, ⟨b, a, ⟨⟩⟩, net, sb, tx⟩ := σ
  have hq : ¬ (nat b ≠ 0 ∧ nat a ≤ (maxN - nat b / 2) / rayN) := hq
  obtain ⟨h, t, u, e1, e2, e3, -, nu⟩ := div_bound b
  by_cases h0 : nat b = 0
  · have v0 : decide (nat b = 0) = true := decide_eq_true h0
    ray_simp [ev_ne0, v0, Bool.not_true, Bool.false_eq_true, if_false]
  · have v0 : decide (nat b = 0) = false := decide_eq_false h0
    have v1 : decide (nat a ≤ nat u) = false :=
      decide_eq_false (by rw [nu]; exact fun h => hq ⟨h0, h⟩)
    ray_simp [ev_ne0, v0, e1, e2, e3, ev_le, v1, Bool.not_false, if_true, Bool.false_eq_true,
      if_false]

/-- **`rayDiv`**, total, at every call: where `divReq` holds it returns
`a * RAY / b` rounded half up; elsewhere it reverts. -/
theorem rayDiv_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 divCall) divReq divEns
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{ true } :=
  ⟨rayDiv_normal ret, rayDiv_reverts ret⟩

/-! ## `rayMul` -/

def mulCall : Fml RayMath [] := dl!{ [ uint z = rayMul(a, b); ] true }

/-- `requires a == 0 || b == 0 || a <= (type(uint).max - RAY / 2) / b;` -/
def mulReq : Fml RayMath [.val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2]{ se1 == 0 ∨ se2 == 0 ∨
    se1 <= (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
      500000000000000000000000000) / se2 }

/-- The port's two clauses of `rayMul`. -/
def mulEns : Fml RayMath ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint])) :=
  cdlIn![uint se1, uint se2, old, oldNet, uint r]{
    r * 1000000000000000000000000000 <= se1 * se2 + 500000000000000000000000000 ∧
      se1 * se2 + 500000000000000000000000000 - r * 1000000000000000000000000000 <
        1000000000000000000000000000 }

/-- `rayMul`'s bound on `a` for a nonzero `b`, computed. -/
theorem mul_bound {b : U} (h0 : nat b ≠ 0) : ∃ t u : U,
    BinOp.sub.evalT (p := .uint) rfl maxU halfU = some t ∧
    BinOp.div.evalT (p := .uint) rfl t b = some u ∧ nat u = (maxN - halfN) / nat b := by
  obtain ⟨t, e1, n1⟩ := ev_sub (x := maxU) (y := halfU) (by decide)
  obtain ⟨u, e2, n2⟩ := ev_div (x := t) (y := b) (by omega)
  exact ⟨t, u, e1, e2, by rw [n2, n1]; rfl⟩

/-- `mulReq` over `Nat`: at `b = 0` the quotient fails and the second disjunct holds. -/
theorem mulReq_iff (σ : State RayMath [.val .uint, .val .uint]) :
    holds σ mulReq ↔ nat σ.env.2.1 = 0 ∨ nat σ.env.1 = 0 ∨
      nat σ.env.2.1 ≤ (maxN - halfN) / nat σ.env.1 := by
  obtain ⟨st, H, hp, ⟨b, a, ⟨⟩⟩, net, sb, tx⟩ := σ
  unfold mulReq
  by_cases h0 : nat b = 0
  · ray_simp [Option.some.injEq, eq_zero_iff, h0]
    grind
  · obtain ⟨t, u, e1, e2, nu⟩ := mul_bound h0
    ray_simp [e1, e2, ev_le, nu, Option.some.injEq, decide_eq_true_eq, eq_zero_iff, h0]
    grind

/-- The two clauses, from the result's `Nat` value. -/
theorem mulEns_of {st : Storage RayMath} {H : HTy} {hp : Heap H} {net : Ledger}
    {sb : U} {tx : TTx} {a b q : U} (fit : nat a * nat b + halfN ≤ maxN)
    (nq : nat q = (nat a * nat b + halfN) / rayN) :
    holds (⟨st, H, hp, (q, net, st, b, a, ()), net, sb, tx⟩ :
      State RayMath ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint]))) mulEns := by
  obtain ⟨m, e1, nm⟩ := ev_mul (x := a) (y := b) (by omega)
  obtain ⟨n, e2, nn⟩ := ev_add (x := m) (y := halfU) (by rw [nm]; exact fit)
  have nn : nat n = nat a * nat b + halfN := by rw [nn, nm]; rfl
  have hh : rayN / 2 = halfN := by decide
  obtain ⟨lo, hi⟩ := halfUp_bounds (nat a * nat b) (d := rayN) (by decide)
  rw [hh, ← nn] at lo hi
  rw [← nn] at nq
  rw [← nq] at lo hi
  obtain ⟨k, e3, nk⟩ := ev_mul (x := q) (y := rayU) (Nat.le_trans lo (nat_le n))
  have nk : nat k = nat q * rayN := nk
  obtain ⟨d, e4, nd⟩ := ev_sub (x := n) (y := k) (by rw [nk]; exact lo)
  unfold mulEns
  ray_simp [e1, e2, e3, e4, ev_le, ev_lt]
  exact ⟨congrArg some (decide_eq_true (by rw [nk]; exact lo)),
    congrArg some (decide_eq_true (by rw [nd, nk]; exact hi))⟩

theorem rayMul_normal {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    FunContract ret (call_part% 2 mulCall) mulReq
      (.and mulEns cdlIn![uint se1, uint se2, old, oldNet, uint r]{ true }) .diamond := by
  intro σ hq
  have hq := (mulReq_iff σ).1 hq
  rw [enter_uint]
  obtain ⟨st, H, hp, ⟨b, a, ⟨⟩⟩, net, sb, tx⟩ := σ
  have hq : nat a = 0 ∨ nat b = 0 ∨ nat a ≤ (maxN - halfN) / nat b := hq
  have small : halfN / rayN = 0 := by decide
  have hm : halfN ≤ maxN := by decide
  by_cases a0 : nat a = 0
  · have va : decide (nat a = 0) = true := decide_eq_true a0
    ray_simp [ev_eq0, va, if_true]
    refine ⟨?_, nofun⟩
    exact ⟨mulEns_of (q := lit 0 (by decide)) (by rw [a0]; omega)
      (by rw [a0, Nat.zero_mul, Nat.zero_add, small]; rfl), trivial⟩
  have va : decide (nat a = 0) = false := decide_eq_false a0
  by_cases b0 : nat b = 0
  · have vb : decide (nat b = 0) = true := decide_eq_true b0
    ray_simp [ev_eq0, va, vb, if_true, Bool.false_eq_true, if_false]
    refine ⟨?_, nofun⟩
    exact ⟨mulEns_of (q := lit 0 (by decide)) (by rw [b0]; omega)
      (by rw [b0, Nat.mul_zero, Nat.zero_add, small]; rfl), trivial⟩
  have vb : decide (nat b = 0) = false := decide_eq_false b0
  have ha : nat a ≤ (maxN - halfN) / nat b := by omega
  have fit := (guard_iff (nat a) (by omega) hm).1 ha
  obtain ⟨t, u, e1, e2, nu⟩ := mul_bound b0
  obtain ⟨m, e3, nm⟩ := ev_mul (x := a) (y := b) (by omega)
  obtain ⟨n, e4, nn⟩ := ev_add (x := m) (y := halfU) (by rw [nm]; exact fit)
  obtain ⟨q, e5, nq⟩ := ev_div (x := n) (y := rayU) (by decide)
  have v1 : decide (nat a ≤ nat u) = true := decide_eq_true (by rw [nu]; exact ha)
  ray_simp [ev_eq0, va, vb, ev_or_false, e1, e2, ev_le, v1, e3, e4, e5, if_true,
    Bool.false_eq_true, if_false]
  refine ⟨?_, nofun⟩
  exact ⟨mulEns_of (q := q) fit (by rw [nq, nn, nm]; rfl), trivial⟩

theorem rayMul_reverts {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    RevertSpec ret (call_part% 2 mulCall) mulReq := by
  intro σ hq
  rw [mulReq_iff] at hq
  refine ⟨.revert, ?_, .inl rfl⟩
  rw [enter_uint]
  obtain ⟨st, H, hp, ⟨b, a, ⟨⟩⟩, net, sb, tx⟩ := σ
  have hq : ¬ (nat a = 0 ∨ nat b = 0 ∨ nat a ≤ (maxN - halfN) / nat b) := hq
  obtain ⟨a0, hq⟩ := not_or.1 hq
  obtain ⟨b0, hq⟩ := not_or.1 hq
  obtain ⟨t, u, e1, e2, nu⟩ := mul_bound b0
  have va : decide (nat a = 0) = false := decide_eq_false a0
  have vb : decide (nat b = 0) = false := decide_eq_false b0
  have v1 : decide (nat a ≤ nat u) = false := decide_eq_false (by rw [nu]; exact hq)
  ray_simp [ev_eq0, va, vb, ev_or_false, e1, e2, ev_le, v1, Bool.false_eq_true, if_false]

/-- **`rayMul`**, total, at every call: where `mulReq` holds it returns
`a * b / RAY` rounded half up; elsewhere it reverts. -/
theorem rayMul_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 mulCall) mulReq mulEns
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{ true } :=
  ⟨rayMul_normal ret, rayMul_reverts ret⟩

/-! ## Uses -/

/-- Multiplying by one ray returns the argument where the bound holds, by `rayMul_total`. -/
theorem rayMul_one_ray : ⊨ᶠ dl!{
    a <= (115792089237316195423570985008687907853269984665640564039457584007913129639935 -
      500000000000000000000000000) / 1000000000000000000000000000 →
    ⟨ uint z = rayMul(a, 1000000000000000000000000000); ⟩ z == a } := by
  sol_step
  total_contract .pure (rayMul_total _)
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- The port's obligation of `rayDiv` is valid, by `rayDiv_total` at the box. -/
theorem rayDiv_obligation_valid : ⊨ᶠ rayDiv_obligation := by
  unfold rayDiv_obligation
  sol_step
  total_contract .pure (rayDiv_total _)
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- The port's obligation of `rayMul` is valid, by `rayMul_total` at the box. -/
theorem rayMul_obligation_valid : ⊨ᶠ rayMul_obligation := by
  unfold rayMul_obligation
  sol_step
  total_contract .pure (rayMul_total _)
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-! ## Control -/

/-- `requires b != 0` alone is no total specification of `rayDiv`: at
`a = type(uint256).max`, `b = 1` the bound fails and the body reverts. -/
theorem rayDiv_not_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    ¬ TotalSpec ret (call_part% 2 divCall) cdlIn![uint se1, uint se2]{ se2 != 0 } divEns
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{ true } := by
  let σ : State RayMath [.val .uint, .val .uint] :=
    ((State.init RayMath).push (t := .val .uint) maxU).push (t := .val .uint) (lit 1 (by decide))
  refine TotalSpec.not_of_reverts σ ?_ (rayDiv_reverts ret σ ?_)
  · ray_simp [σ, Option.some.injEq, eq_zero_iff]
    decide
  · rw [divReq_iff]
    show ¬ (nat (lit 1 (by decide)) ≠ 0 ∧ nat maxU ≤ (maxN - nat (lit 1 (by decide)) / 2) / rayN)
    decide

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.RayMath.rayMul_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rayMul_total

/-- info: 'Solidity.Examples.TotalSpecs.RayMath.rayDiv_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rayDiv_total

/-- info: 'Solidity.Examples.TotalSpecs.RayMath.rayMul_one_ray' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rayMul_one_ray

/-- info: 'Solidity.Examples.TotalSpecs.RayMath.rayMul_obligation_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rayMul_obligation_valid

/-- info: 'Solidity.Examples.TotalSpecs.RayMath.rayDiv_obligation_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rayDiv_obligation_valid

/-- info: 'Solidity.Examples.TotalSpecs.RayMath.rayDiv_not_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rayDiv_not_total

end Solidity.Examples.TotalSpecs.RayMath
