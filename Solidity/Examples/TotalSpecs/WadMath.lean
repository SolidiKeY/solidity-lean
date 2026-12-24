import Solidity.Examples.Benchmark.Algorithms.LeafKit
import Solidity.Examples.Benchmark.FixedPoint.WadMath
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of WAD multiplication and division with rounding

`Examples/Benchmark/FixedPoint/WadMath.lean` (Morpho Blue's `MathLib`) states
the rounding of its five functions as box clauses. Here each function has a
total specification (`TotalSpec`): where `requires` holds the call returns
with the port's clauses, elsewhere it reverts, so `requires` is exactly the
success condition. The functions are `pure` and the contract has no storage;
the frame formula is `true`.

For `mulDivDown` and `mulDivUp`, `sol_symex; sol_close` prove that the body
returns its quotient exactly where the quotient evaluates (`*_run`); the
port's clauses and the `requires` below follow in one state (`conseq`) from
integer facts about quotients (`down_bounds`, `up_bounds`, `le_div`), which
`sol_close` lacks for a symbolic divisor. The other three are one call each
and use their callee's total specification.

`requires` bounds `x * y` by `y = 0 ∨ x <= max / y` and the rounded-up sum by
`x * y <= max - (d - 1)`: neither overflows where the conjuncts before it hold.

The four obligations the port records as unknown are valid (`mulDivDown_box`,
`mulDivUp_box`, `wDivDown_box`, `wDivUp_box`), by the same specifications at
the box. `mulDivDown_needs_pos` and `mulDivUp_needs_sum` refute the
specifications without `d > 0` and without the bound on the sum.
-/

namespace Solidity.Examples.TotalSpecs.WadMath

open Solidity.Examples.Benchmark.FixedPoint.WadMath
open scoped Scoped

local instance : InContract := ⟨WadMath⟩

/-! ## Quotient bounds -/

/-- A quotient rounded down. -/
theorem down_bounds {n d : Int} (hd : 0 < d) : n / d * d ≤ n ∧ n - n / d * d < d := by
  have h := Int.lt_ediv_add_one_mul_self n hd
  rw [Int.add_mul, Int.one_mul] at h
  exact ⟨Int.ediv_mul_le n (Int.ne_of_gt hd), by omega⟩

/-- A quotient rounded up. -/
theorem up_bounds {n d : Int} (hd : 0 < d) :
    n ≤ (n + (d - 1)) / d * d ∧ ((n + (d - 1)) / d - 1) * d < n := by
  have h := down_bounds (n := n + (d - 1)) hd
  rw [Int.sub_mul, Int.one_mul]
  omega

/-- A product is within `m` where a factor is within the quotient. -/
theorem le_div {m x y : Int} (hm : 0 ≤ m) (hy : 0 < y) : x ≤ m.tdiv y ↔ x * y ≤ m := by
  rw [Int.tdiv_eq_ediv_of_nonneg hm, Int.le_ediv_iff_mul_le hy]

/-! ## Checked results read by their values -/

/-- A `uint256` value. -/
abbrev Word := Solidity.PrimTy.uint.Denote

theorem Word.bounds (v : Word) : 0 ≤ v.val ∧ v.val < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  of_decide_eq_true v.2

theorem Word.of {n : Int} (h : 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936) : ∃ v : Word, v.val = n :=
  have ⟨v, _, hv⟩ := Benchmark.Algorithms.uint_witness n h.1 h.2
  ⟨v, hv⟩

/-- An operation on a checked result returns where the result is in range. -/
theorem checked_bind {α : Type} {n : Int} {f : Word → Option α} {b : α} :
    (if 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936
      then some (CloseS.uintOf n) else none).bind f = some b ↔
    ∃ v : Word, v.val = n ∧ f v = some b := by
  constructor
  · intro h
    split at h
    · exact ⟨_, CloseS.uintOf_val ‹_›, h⟩
    · cases h
  · rintro ⟨v, rfl, h⟩
    rw [if_pos v.bounds, show CloseS.uintOf v.val = v from Subtype.ext (CloseS.uintOf_val v.bounds)]
    exact h

/-- The same of a quotient, whose divisor is not zero. -/
theorem div_bind {α : Type} {n d : Int} {f : Word → Option α} {b : α} :
    ((if d = 0 then none else some n).bind PrimTy.uint.ofInt?).bind f = some b ↔
      d ≠ 0 ∧ ∃ v : Word, v.val = n ∧ f v = some b := by
  by_cases h : d = 0
  · simp [h]
  · simp only [h, if_false, Option.bind_some, CloseS.ofInt?_uint, not_false_eq_true, true_and, ne_eq]
    exact checked_bind

/-- A checked result returns `b` where `b` is its value. -/
theorem checked_some {n : Int} {b : Word} :
    (if 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936
      then some (CloseS.uintOf n) else none) = some b ↔ b.val = n := by
  have h := checked_bind (n := n) (f := some) (b := b)
  rw [Option.bind_fun_some] at h
  exact h.trans ⟨fun ⟨_, h, e⟩ => Option.some.inj e ▸ h, fun h => ⟨b, h, rfl⟩⟩

/-- The same of a quotient. -/
theorem div_some {n d : Int} {b : Word} :
    @Eq (Option (BinOp.div.ret .uint).Denote)
      ((if d = 0 then none else some n).bind PrimTy.uint.ofInt?) (some b) ↔ d ≠ 0 ∧ b.val = n := by
  have h := div_bind (n := n) (d := d) (f := some) (b := b)
  rw [Option.bind_fun_some] at h
  exact h.trans <| and_congr_right fun _ =>
    ⟨fun ⟨_, h, e⟩ => Option.some.inj e ▸ h, fun h => ⟨b, h, rfl⟩⟩

/-- A comparison of the calculus holds where its proposition does. -/
theorem gt_true {p : Prop} [Decidable p] : @Eq (BinOp.gt.ret .uint).Denote (decide p) true ↔ p :=
  decide_eq_true_iff
@[inherit_doc gt_true]
theorem le_true {p : Prop} [Decidable p] : @Eq (BinOp.le.ret .uint).Denote (decide p) true ↔ p :=
  decide_eq_true_iff
@[inherit_doc gt_true]
theorem lt_true {p : Prop} [Decidable p] : @Eq (BinOp.lt.ret .uint).Denote (decide p) true ↔ p :=
  decide_eq_true_iff

/-- `sol_close_eval`, each checked operation then read by its value. -/
macro "read_values" : tactic => `(tactic|
  (sol_close_eval
   simp only [eq_comm (a := some (State.locV _ _ _)), Option.bind_assoc, checked_bind, checked_some,
     div_some]
   try simp only [← Option.bind_assoc, div_bind]
   simp only [Option.some.injEq, gt_true, le_true, lt_true]))

/-- A quotient by a nonnegative divisor fits where its dividend does. -/
theorem tdiv_fits {n d : Int} (hd : 0 ≤ d) (h : 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    0 ≤ n.tdiv d ∧ n.tdiv d < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  rw [Int.tdiv_eq_ediv_of_nonneg h.1]
  exact ⟨Int.ediv_nonneg h.1 hd, Int.lt_of_le_of_lt (Int.ediv_le_self _ h.1) h.2⟩

/-- `y = 0 ∨ x <= max / y` holds exactly where `x * y` does not overflow. -/
theorem prod_fits (x y : Word) :
    (¬y.val = 0 → y.val ≠ 0 ∧ ∃ v : Word, v.val = Int.tdiv 115792089237316195423570985008687907853269984665640564039457584007913129639935 y.val ∧ x.val ≤ v.val) ↔
      x.val * y.val < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  have hy := y.bounds
  by_cases h : y.val = 0
  · simp [h]
  · have hd := le_div (m := 115792089237316195423570985008687907853269984665640564039457584007913129639935) (x := x.val) (y := y.val) (by decide) (by omega)
    constructor
    · intro hf
      obtain ⟨_, v, hv, hx⟩ := hf h
      have := hd.1 (hv ▸ hx)
      omega
    · intro hf _
      obtain ⟨v, hv⟩ := Word.of (tdiv_fits hy.1 (n := 115792089237316195423570985008687907853269984665640564039457584007913129639935) (by decide))
      exact ⟨h, v, hv, hv ▸ hd.2 (by omega)⟩

/-- The rounded-down quotient returns exactly where its product fits. -/
theorem down_returns {n : Int} {d : Word} (hn : 0 ≤ n) :
    (0 < d.val ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936) ↔
      ∃ v : Word, v.val = n ∧ d.val ≠ 0 ∧ ∃ q : Word, q.val = v.val.tdiv d.val ∧
        q.val ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
  have hd := d.bounds
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨v, hv⟩ := Word.of ⟨hn, h1⟩
    obtain ⟨q, hq⟩ := Word.of (tdiv_fits hd.1 v.bounds)
    exact ⟨v, hv, by omega, q, hq, by have := q.bounds; omega⟩
  · rintro ⟨v, hv, h0, _⟩
    have := v.bounds
    omega

/-- The rounded-up quotient returns exactly where its sum fits. -/
theorem up_returns {n : Int} {d : Word} (hn : 0 ≤ n) :
    (0 < d.val ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧ ∃ v : Word, v.val = n ∧ ∃ e : Word, e.val = d.val - 1 ∧
        ∃ m : Word, m.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - e.val ∧ v.val ≤ m.val) ↔
      ∃ v : Word, v.val = n ∧ ∃ e : Word, e.val = d.val - 1 ∧ ∃ s : Word, s.val = v.val + e.val ∧
        d.val ≠ 0 ∧ ∃ q : Word, q.val = s.val.tdiv d.val ∧ q.val ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
  have hd := d.bounds
  constructor
  · rintro ⟨h0, h1, v, hv, e, he, m, hm, hle⟩
    obtain ⟨s, hs⟩ := Word.of (n := v.val + e.val) (by have := v.bounds; have := e.bounds; omega)
    obtain ⟨q, hq⟩ := Word.of (tdiv_fits hd.1 s.bounds)
    exact ⟨v, hv, e, he, s, hs, by omega, q, hq, by have := q.bounds; omega⟩
  · rintro ⟨v, hv, e, he, s, hs, h0, _⟩
    have := v.bounds
    have := e.bounds
    have := s.bounds
    obtain ⟨m, hm⟩ := Word.of (n := 115792089237316195423570985008687907853269984665640564039457584007913129639935 - e.val) (by omega)
    exact ⟨by omega, by omega, v, hv, e, he, m, hm, by omega⟩

/-- The port's clauses of a quotient rounded down. -/
theorem down_clauses {n : Int} {d r : Word}
    (h : ∃ v : Word, v.val = n ∧ d.val ≠ 0 ∧ r.val = v.val.tdiv d.val) :
    (∃ p : Word, p.val = r.val * d.val ∧ ∃ v : Word, v.val = n ∧ p.val ≤ v.val) ∧
      ∃ v : Word, v.val = n ∧ ∃ p : Word, p.val = r.val * d.val ∧
        ∃ s : Word, s.val = v.val - p.val ∧ s.val < d.val := by
  obtain ⟨v, hv, h0, hr⟩ := h
  have hd := d.bounds
  have hb := v.bounds
  rw [Int.tdiv_eq_ediv_of_nonneg hb.1] at hr
  have hq := down_bounds (n := v.val) (d := d.val) (by omega)
  rw [← hr] at hq
  obtain ⟨p, hp⟩ := Word.of (n := r.val * d.val) ⟨Int.mul_nonneg r.bounds.1 hd.1, by omega⟩
  obtain ⟨s, hs⟩ := Word.of (n := v.val - p.val) (by have := p.bounds; omega)
  exact ⟨⟨p, hp, v, hv, by omega⟩, v, hv, p, hp, s, hs, by omega⟩

/-- The port's clauses of a quotient rounded up. -/
theorem up_clauses {n : Int} {d r : Word}
    (h : ∃ v : Word, v.val = n ∧ ∃ e : Word, e.val = d.val - 1 ∧ ∃ s : Word, s.val = v.val + e.val ∧
      d.val ≠ 0 ∧ r.val = s.val.tdiv d.val) :
    (r.val = 0 → 0 = n) ∧ (0 < r.val →
      (∃ q : Word, q.val = r.val - 1 ∧ ∃ p : Word, p.val = q.val * d.val ∧
        ∃ v : Word, v.val = n ∧ p.val < v.val) ∧
      ∃ v : Word, v.val = n ∧ ∃ q : Word, q.val = r.val - 1 ∧ ∃ p : Word, p.val = q.val * d.val ∧
        ∃ s : Word, s.val = v.val - p.val ∧ s.val ≤ d.val) := by
  obtain ⟨v, hv, e, he, s, hs, h0, hr⟩ := h
  have hd := d.bounds
  have hb := v.bounds
  rw [Int.tdiv_eq_ediv_of_nonneg s.bounds.1, hs, he] at hr
  have hq := up_bounds (n := v.val) (d := d.val) (by omega)
  rw [← hr] at hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Int.zero_mul] at hq
    omega
  · obtain ⟨q, hq'⟩ := Word.of (n := r.val - 1) (by have := r.bounds; omega)
    rw [← hq'] at hq
    have hm : r.val * d.val = q.val * d.val + d.val := by
      rw [show r.val = q.val + 1 by omega, Int.add_mul, Int.one_mul]
    obtain ⟨p, hp⟩ := Word.of (n := q.val * d.val) ⟨Int.mul_nonneg q.bounds.1 hd.1, by omega⟩
    obtain ⟨t, ht⟩ := Word.of (n := v.val - p.val) (by have := p.bounds; omega)
    exact ⟨⟨q, hq', p, hp, v, hv, by omega⟩, v, hv, q, hq', p, hp, t, ht, by omega⟩

/-! ## Total specifications: consequence and returns -/

/-- Total specifications weaken `ensures`; `requires` only changes to an
equivalent formula, since it is exactly where the body returns. -/
theorem conseq {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req req' : Fml C ps} {ens ens' frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame) (hr : ∀ σ, holds σ req' ↔ holds σ req)
    (he : ∀ τ, holds τ ens → holds τ ens') : TotalSpec ret body req' ens' frame :=
  ⟨fun σ hσ => Modality.afterRunTR_imp (h.normal σ ((hr σ).1 hσ)) fun _ hτ => ⟨he _ hτ.1, hτ.2⟩,
    fun σ hσ => h.revert σ (mt (hr σ).2 hσ)⟩

/-- A total specification at one call that returns a value is one at every
such call: each enters the body with the return variable at its default. -/
theorem forall_val {C : Contract} {Γ₀ Γ₀' ps Γf : Ctx} {p : PrimTy} {ret₀ : CallRet Γ₀ [.val p] Γ₀'}
    {body : Prog C ([.val p] ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C ([.val p] ++ (Olds ++ ps))}
    (h : TotalSpec ret₀ body req ens frame) {Γ Γ' : Ctx} (ret : CallRet Γ [.val p] Γ') :
    TotalSpec ret body req ens frame := by
  have enter : ∀ {Γ Γ' : Ctx} (ret : CallRet Γ [.val p] Γ') (σ : State C ps),
      ret.enterT σ = (CallRet.val (Γ := []) p (.user "r") none).enterT σ := by
    intro Γ Γ' ret σ
    cases ret with
    | val => rfl
    | rets bs => cases bs with
      | snoc bs q x => cases bs; rfl
  have he : ret.enterT = ret₀.enterT := funext fun σ => (enter ret σ).trans (enter ret₀ σ).symm
  obtain ⟨hn, hr⟩ := h
  unfold FunContract at hn
  unfold RevertSpec at hr
  exact ⟨by unfold FunContract; rw [he]; exact hn, by unfold RevertSpec; rw [he]; exact hr⟩

/-! ## `mulDivDown` and `mulDivUp` -/

def downCall : Fml WadMath [] := dl!{ [ uint r = mulDivDown(x, y, d); ] true }
def upCall : Fml WadMath [] := dl!{ [ uint r = mulDivUp(x, y, d); ] true }

/-- `return (x * y) / d;` returns that quotient, exactly where it evaluates. -/
theorem mulDivDown_run :
    TotalSpec (call_part% 1 downCall) (call_part% 2 downCall)
      cdlIn![uint x, uint y, uint d]{ (x * y) / d <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ r = (x * y) / d }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ true } := by
  refine TotalSpec.ofValid' (args := call_part% 0 downCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `return (x * y + (d - 1)) / d;`, likewise. -/
theorem mulDivUp_run :
    TotalSpec (call_part% 1 upCall) (call_part% 2 upCall)
      cdlIn![uint x, uint y, uint d]{ (x * y + (d - 1)) / d <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ r = (x * y + (d - 1)) / d }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ true } := by
  refine TotalSpec.ofValid' (args := call_part% 0 upCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires d > 0 && x * y <= type(uint).max; ensures \result * d <= x * y;
ensures x * y - \result * d < d;`, a revert otherwise. -/
theorem mulDivDown_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 downCall)
      cdlIn![uint x, uint y, uint d]{ d > 0 ∧ (y = 0 ∨ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / y) }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ r * d <= x * y ∧ x * y - r * d < d }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ true } := by
  refine forall_val (conseq mulDivDown_run (fun σ => ?_) fun τ => ?_) ret
  · read_values
    rw [prod_fits]
    exact down_returns (Int.mul_nonneg (Word.bounds _).1 (Word.bounds _).1)
  · read_values
    exact down_clauses

/-- `requires d > 0 && x * y + (d - 1) <= type(uint).max;
ensures \result == 0 -> x * y == 0; ensures \result > 0 ->
(\result - 1) * d < x * y && x * y - (\result - 1) * d <= d;`, a revert
otherwise. -/
theorem mulDivUp_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 upCall)
      cdlIn![uint x, uint y, uint d]{
        d > 0 ∧ (y = 0 ∨ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / y) ∧ x * y <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (d - 1) }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{
        (r = 0 → x * y = 0) ∧ (r > 0 → (r - 1) * d < x * y ∧ x * y - (r - 1) * d <= d) }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ true } := by
  refine forall_val (conseq mulDivUp_run (fun σ => ?_) fun τ => ?_) ret
  · read_values
    rw [prod_fits]
    exact up_returns (Int.mul_nonneg (Word.bounds _).1 (Word.bounds _).1)
  · read_values
    exact up_clauses

/-! ## `wMulDown`, `wDivDown` and `wDivUp`

Each is one call: where `requires` holds by its callee's total specification
at the diamond (`total_contract`), elsewhere it reverts because the callee does. -/

/-- A body that is one call reverts where its callee's `requires` fails at
the arguments. -/
theorem revert_of_call {C : Contract} {Γ rs Γ' ps qs Γf ss : Ctx} {f : Name} {ret : CallRet Γ rs Γ'}
    {args : Args C (rs ++ ps) qs} {ret' : CallRet (rs ++ ps) ss Γf} {body : Prog C (ss ++ qs) Γf'}
    {req : Fml C ps} {req' : Fml C qs} (hc : RevertSpec ret' body req')
    (ha : ∀ σ : State C ps, ¬ holds σ req → ∃ a, args.evalT (ret.enterT σ).st = .ok a ∧
      ¬ holds ((ret.enterT σ).st.withEnv a) req') :
    RevertSpec ret (.cons (.call f args ret' body) .nil) req := by
  intro σ hσ
  obtain ⟨a, ha, hq⟩ := ha σ hσ
  obtain ⟨e, he, hr⟩ := hc.call_reverts f ha hq
  refine ⟨e, ?_, hr⟩
  show TRun.seq (Stmt.runR (.call f args ret' body)) _ _ = _
  unfold TRun.seq
  rw [show Stmt.runR (.call f args ret' body) _ = Stmt.run _ _ from rfl, he]

/-- The constant argument `1e18` is not zero, as `holds` reads the equation. -/
theorem wad_ne : ¬ some (⟨1000000000000000000, by decide⟩ : Word) = some ⟨0, by decide⟩ := by decide

def wMulCall : Fml WadMath [] := dl!{ [ uint r = wMulDown(x, y); ] true }
def wDownCall : Fml WadMath [] := dl!{ [ uint r = wDivDown(x, y); ] true }
def wUpCall : Fml WadMath [] := dl!{ [ uint r = wDivUp(x, y); ] true }

/-- `requires x * y <= type(uint).max; ensures \result * 1e18 <= x * y;
ensures x * y - \result * 1e18 < 1e18;`, a revert otherwise. -/
theorem wMulDown_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 wMulCall)
      cdlIn![uint x, uint y]{ y = 0 ∨ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / y }
      cdlIn![uint x, uint y, old, oldNet, uint r]{
        r * 1000000000000000000 <= x * y ∧ x * y - r * 1000000000000000000 < 1000000000000000000 }
      cdlIn![uint x, uint y, old, oldNet, uint r]{ true } := by
  refine forall_val (ret₀ := call_part% 1 wMulCall) ⟨FunContract.ofValid' (args := call_part% 0 wMulCall) ?_,
    revert_of_call (mulDivDown_total _).revert fun σ hσ => ⟨_, rfl, mt (fun h => ?_) hσ⟩⟩ ret
  · sol_step; sol_step
    total_contract .pure (mulDivDown_total _)
    all_goals (sol_symex; sol_close)
  · exact h.2

/-- `requires y > 0 && x * 1e18 <= type(uint).max; ensures \result * y <= x * 1e18;
ensures x * 1e18 - \result * y < y;`, a revert otherwise. -/
theorem wDivDown_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 wDownCall)
      cdlIn![uint x, uint y]{ y > 0 ∧ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / 1000000000000000000 }
      cdlIn![uint x, uint y, old, oldNet, uint r]{
        r * y <= x * 1000000000000000000 ∧ x * 1000000000000000000 - r * y < y }
      cdlIn![uint x, uint y, old, oldNet, uint r]{ true } := by
  refine forall_val (ret₀ := call_part% 1 wDownCall) ⟨FunContract.ofValid' (args := call_part% 0 wDownCall) ?_,
    revert_of_call (mulDivDown_total _).revert fun σ hσ => ⟨_, rfl, mt (fun h => ?_) hσ⟩⟩ ret
  · sol_step; sol_step
    total_contract .pure (mulDivDown_total _)
    all_goals (sol_symex; sol_close)
  · exact ⟨h.1, Classical.byContradiction fun n => h.2 ⟨wad_ne, n⟩⟩

/-- `requires y > 0 && x * 1e18 + (y - 1) <= type(uint).max;
ensures \result == 0 -> x * 1e18 == 0; ensures \result > 0 ->
(\result - 1) * y < x * 1e18 && x * 1e18 - (\result - 1) * y <= y;`, a revert
otherwise. -/
theorem wDivUp_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 wUpCall)
      cdlIn![uint x, uint y]{
        y > 0 ∧ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / 1000000000000000000 ∧
          x * 1000000000000000000 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (y - 1) }
      cdlIn![uint x, uint y, old, oldNet, uint r]{
        (r = 0 → x * 1000000000000000000 = 0) ∧
          (r > 0 → (r - 1) * y < x * 1000000000000000000 ∧ x * 1000000000000000000 - (r - 1) * y <= y) }
      cdlIn![uint x, uint y, old, oldNet, uint r]{ true } := by
  refine forall_val (ret₀ := call_part% 1 wUpCall) ⟨FunContract.ofValid' (args := call_part% 0 wUpCall) ?_,
    revert_of_call (mulDivUp_total _).revert fun σ hσ => ⟨_, rfl, mt (fun h => ?_) hσ⟩⟩ ret
  · sol_step; sol_step
    total_contract .pure (mulDivUp_total _)
    all_goals (sol_symex; sol_close)
  · exact ⟨h.1, Classical.byContradiction fun n => h.2.1 ⟨wad_ne, n⟩, h.2.2⟩

/-! ## The port's box obligations -/

/-- The port's box obligation of `mulDivDown`, from `mulDivDown_total` at the box
(`useTotalBoxC`), no `requires` owed. -/
theorem mulDivDown_box : ⊨ᶠ mulDivDown_obligation := by
  unfold mulDivDown_obligation
  sol_step
  total_contract .pure (mulDivDown_total _)
  all_goals (sol_symex; sol_close)

/-- The port's box obligation of `mulDivUp`, from `mulDivUp_total` at the box
(`useTotalBoxC`), no `requires` owed. -/
theorem mulDivUp_box : ⊨ᶠ mulDivUp_obligation := by
  unfold mulDivUp_obligation
  sol_step
  total_contract .pure (mulDivUp_total _)
  all_goals (sol_symex; sol_close)

/-- The port's box obligation of `wDivDown`, from `wDivDown_total` at the box
(`useTotalBoxC`), no `requires` owed. -/
theorem wDivDown_box : ⊨ᶠ wDivDown_obligation := by
  unfold wDivDown_obligation
  sol_step
  total_contract .pure (wDivDown_total _)
  all_goals (sol_symex; sol_close)

/-- The port's box obligation of `wDivUp`, from `wDivUp_total` at the box
(`useTotalBoxC`), no `requires` owed. -/
theorem wDivUp_box : ⊨ᶠ wDivUp_obligation := by
  unfold wDivUp_obligation
  sol_step
  total_contract .pure (wDivUp_total _)
  all_goals (sol_symex; sol_close)

/-! ## Controls -/

/-- The entry state of a call of `mulDivDown` or `mulDivUp`. -/
def entry (x y d : Word) : State WadMath [.val .uint, .val .uint, .val .uint] :=
  (((State.init WadMath).push (t := .val .uint) x).push (t := .val .uint) y).push (t := .val .uint) d

/-- Without `d > 0` the rounded-down specification is false: at `d = 0` the
division reverts. -/
theorem mulDivDown_needs_pos :
    ¬ TotalSpec (call_part% 1 downCall) (call_part% 2 downCall)
      cdlIn![uint x, uint y, uint d]{ y = 0 ∨ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / y }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ r * d <= x * y ∧ x * y - r * d < d }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ true } := by
  let σ := entry ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  refine TotalSpec.not_of_reverts σ ?_ ((mulDivDown_total _).revert σ ?_)
  · read_values
    rw [prod_fits]
    exact (by decide : (1 : Int) * 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
  · read_values
    exact fun h => absurd h (by decide : ¬ (0 : Int) < 0)

/-- Without the bound on the sum the rounded-up specification is false: at
`x = max`, `y = 1`, `d = 2` the product fits and `x * y + (d - 1)` overflows. -/
theorem mulDivUp_needs_sum :
    ¬ TotalSpec (call_part% 1 upCall) (call_part% 2 upCall)
      cdlIn![uint x, uint y, uint d]{ d > 0 ∧ (y = 0 ∨ x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / y) }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{
        (r = 0 → x * y = 0) ∧ (r > 0 → (r - 1) * d < x * y ∧ x * y - (r - 1) * d <= d) }
      cdlIn![uint x, uint y, uint d, old, oldNet, uint r]{ true } := by
  let σ := entry ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
  refine TotalSpec.not_of_reverts σ ?_ ((mulDivUp_total _).revert σ ?_)
  · read_values
    rw [prod_fits]
    exact (by decide : (0 : Int) < 2 ∧ (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int) * 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
  · read_values
    rintro - - ⟨v, hv, e, he, m, hm, hle⟩
    have hv : v.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 * 1 := hv
    have he : e.val = 2 - 1 := he
    omega

/-! ## Axioms

The other `*_total` theorems are used by the `*_box` ones. -/

/-- info: 'Solidity.Examples.TotalSpecs.WadMath.wMulDown_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wMulDown_total
/-- info: 'Solidity.Examples.TotalSpecs.WadMath.mulDivDown_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mulDivDown_box
/-- info: 'Solidity.Examples.TotalSpecs.WadMath.mulDivUp_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mulDivUp_box
/-- info: 'Solidity.Examples.TotalSpecs.WadMath.wDivDown_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wDivDown_box
/-- info: 'Solidity.Examples.TotalSpecs.WadMath.wDivUp_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wDivUp_box
/-- info: 'Solidity.Examples.TotalSpecs.WadMath.mulDivDown_needs_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mulDivDown_needs_pos
/-- info: 'Solidity.Examples.TotalSpecs.WadMath.mulDivUp_needs_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mulDivUp_needs_sum

end Solidity.Examples.TotalSpecs.WadMath
