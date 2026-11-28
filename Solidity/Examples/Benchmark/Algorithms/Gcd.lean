import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Euclid's algorithm

Source: Cormen et al., *Introduction to Algorithms*, 3rd edition (2009),
section 31.2, EUCLID. Adaptation: iterative remainder form over uint256.
The natural specification preserves exactly the positive common divisors;
together with gcd(0,0)=0 this characterizes gcd, without a false positivity
requirement on the all-zero input.
-/
namespace Solidity.Examples.Benchmark.Algorithms.Gcd

def Gcd : Contract := contract!{
  ensures \result == 0 <-> a == 0 && b == 0;
  ensures \forall uint d; d > 0 -> ((a % d == 0 && b % d == 0) <-> \result % d == 0);
  function gcd(uint a, uint b) public pure returns (uint) {
    uint x = a; uint y = b;
    /// @custom:key invariant (x == 0 && y == 0) == (a == 0 && b == 0)
    /// @custom:key invariant \forall uint d; d > 0 && a % d == 0 && b % d == 0 -> x % d == 0 && y % d == 0
    /// @custom:key invariant \forall uint d; d > 0 && x % d == 0 && y % d == 0 -> a % d == 0 && b % d == 0
    /// @custom:key decreases y
    while (y != 0) {
      uint r = x % y; x = y; y = r;
    }
    return x;
  }
}
local instance : InContract := ⟨Gcd⟩
open scoped Scoped
/-- The walk, with the step and exit leaves handed back (`LeafKit`). -/
def gcdLeaves : (Step : Prop) ×' (Exit : Prop) ×' (Step → Exit → ⊢ spec!{ gcd }) := by
  apply PSigma.mk; apply PSigma.mk; intro step exit
  sol_prove
  case leaf1 => sol_leaf_keep; exact step
  case leaf2 => sol_leaf_keep; exact exit

/-- A leaf evaluated (`sol_close_eval` alone: the contextual passes of
`sol_close` run past the heartbeats) and handed back as a `Prop`, so the
arithmetic gets its own declaration. -/
local macro "gcd_open" : tactic => `(tactic| (
  apply PSigma.mk; intro q; show Fml.Valid _
  sol_close_unwrap_th; intro σ; sol_close_eval; revert σ; exact q))
def stepOpen : (Q : Prop) ×' (Q → gcdLeaves.1) := by gcd_open
def exitOpen : (Q : Prop) ×' (Q → gcdLeaves.2.1) := by gcd_open

/-- Common divisors of `(x, y)` divide `x % y`, and back. -/
private theorem fwd {x y n : Int} (hx : x.tmod n = 0) (hy : y.tmod n = 0) :
    (x.tmod y).tmod n = 0 := by
  rw [Int.tmod_tmod_of_dvd _ (Int.dvd_of_tmod_eq_zero hy)]; exact hx
private theorem back {x y n : Int} (hy : y.tmod n = 0) (hr : (x.tmod y).tmod n = 0) :
    x.tmod n = 0 := by
  rwa [Int.tmod_tmod_of_dvd _ (Int.dvd_of_tmod_eq_zero hy)] at hr

/-- The evaluated shape of a defined `% n` (`wI`, `wE`) and of `&&` (`zI`, `zE`). -/
private theorem wI {n t M : Int} {C : Prop} (hn : 0 < n) (ht : t = 0) (c : C)
    (hM : 0 < M := by decide) :
    (n = 0 → False) ∧ (¬n = 0 → (0 ≤ t → t < M → C) ∧ ((0 ≤ t → ¬t < M) → False)) := by
  subst ht; exact ⟨by omega, fun _ => ⟨fun _ _ => c, fun h => h (Int.le_refl 0) hM⟩⟩
private theorem wE {n t M : Int} {C : Prop}
    (h : (n = 0 → False) ∧ (¬n = 0 → (0 ≤ t → t < M → C) ∧ ((0 ≤ t → ¬t < M) → False))) : C := by
  obtain ⟨a, b⟩ := h.2 h.1
  exact Classical.byContradiction fun hc => b fun h0 hM => hc (a h0 hM)
private theorem zI {P Q : Prop} (p : P) (q : Q) : (P → Q) ∧ (¬P → False) := ⟨fun _ => q, fun h => h p⟩
private theorem zE {P Q : Prop} (h : (P → Q) ∧ (¬P → False)) : P ∧ Q :=
  have p := Classical.byContradiction h.2; ⟨p, h.1 p⟩

/-- The step: `(x, y)` and `(y, x % y)` have the same common divisors. -/
theorem gcd_step : stepOpen.1 := by
  repeat intro _
  rename_i b _ _ i2 i3 _ hy _ _ _ _ _ _ _ _ _ _ _
  refine ⟨fun h => absurd h hy, ?_, fun n h0 h1 p1 p2 => ?_, fun n h0 h1 p1 p2 => ?_⟩
  · clear i2 i3; intro _ _
    by_cases hx : (b ⟨_, Idx.here.there⟩).val = 0 <;> simp_all
  · have hn : 0 < n := Classical.byContradiction p2
    obtain ⟨hx, h⟩ := zE (wE (i2 n h0 h1 p1 p2))
    have hy := (wE h).2
    exact wI hn hy (zI hy (wI hn (fwd hx hy) ⟨hy, fwd hx hy⟩))
  · have hn : 0 < n := Classical.byContradiction p2
    obtain ⟨hy, h⟩ := zE (wE (p1 hn))
    have hx := back hy (wE h).2.2
    exact i3 n h0 h1 (fun _ => wI hn hx (zI hx (wI hn hy ⟨hn, hx, hy⟩))) p2

/-- The exit: at `y == 0` the common divisors of `(x, y)` are the divisors of `x`. -/
theorem gcd_exit : exitOpen.1 := by
  repeat intro _
  rename_i b _ _ i2 i3 _ hy _ _ _ _ _
  refine ⟨?_, ?_, fun n h0 h1 hn => ⟨fun q1 q2 q3 q4 => ?_, fun r1 r2 => ?_⟩⟩
  · clear i2 i3; by_cases hx : (b ⟨_, Idx.here.there⟩).val = 0 <;> simp_all
  · clear i2 i3; by_cases hx : (b ⟨_, Idx.here.there⟩).val = 0 <;> simp_all
  · have ha := wE ⟨q1, q2⟩
    have hb := wE ⟨q3, q4⟩
    have hx := (zE (wE (i2 n h0 h1 (fun _ => wI hn ha (zI ha (wI hn hb ⟨hn, ha, hb⟩))) (· hn)))).1
    exact wI hn hx hx
  · have hx := wE ⟨r1, r2⟩
    have hyn : (b ⟨_, Idx.here⟩).val.tmod n = 0 := by rw [hy]; exact Int.zero_tmod _
    obtain ⟨ha, h⟩ := zE (wE (i3 n h0 h1 (fun _ => wI hn hx (zI hx (wI hn hyn ⟨hn, hx, hyn⟩))) (· hn)))
    exact and_assoc.mp ⟨wI hn ha ha, wI hn (wE h).2 (wE h).2⟩

/-- `gcd`: proved, both clauses. -/
theorem spec_gcd : ⊢ spec!{ gcd } := gcdLeaves.2.2 (stepOpen.2 gcd_step) (exitOpen.2 gcd_exit)

end Solidity.Examples.Benchmark.Algorithms.Gcd
