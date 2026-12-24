import Solidity.Examples.Benchmark.MathLib.MinMax
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of `max`, `min` and `clamp`

The functions are the port's (`Examples/Benchmark/MathLib/MinMax.lean`), each
with `requires true`: under the diamond every call returns, with the port's
`ensures` clauses (`max_total`, `min_total`, `clamp_total`).

The contract has no state variable, so no frame formula can name one and the
formula is `true`; `keepsStorage` says what the frame means, of the runs
themselves: each body leaves the storage and the ledger as they were.

Two uses, at the diamond, every call by its total specification:
`clampTwice` (a second `clamp` with the same bounds changes nothing) and
`clampMinMax` (`clamp` is `min` of `max` where `minValue <= maxValue`).

The port's clauses leave the result open where the interval is empty and
`x <= maxValue` (`portClauses_leaveOpen`), so `clampTwice` rests on
`clamp_range_total`, whose last clause gives `maxValue` there.  The clause
`minValue <= z` alone is refuted (`lowerBound_refuted`).
-/

namespace Solidity.Examples.TotalSpecs.MinMax

open Solidity.Examples.Benchmark.MathLib.MinMax
open scoped Scoped
local instance : InContract := ⟨MinMax⟩

def maxCall : Fml MinMax [] := dl!{ [ uint r = max(a, b); ] true }
def minCall : Fml MinMax [] := dl!{ [ uint r = min(a, b); ] true }
def clampCall : Fml MinMax [] := dl!{ [ uint r = clamp(x, lo, hi); ] true }

/-- A total specification of a body with one value return, proved for one
caller, holds for every caller: `TotalSpec` reads only the type returned. -/
theorem anyCaller {C : Contract} {Γ₁ Γ₂ ps Γf : Ctx} {p : PrimTy}
    {r₁ r₂ : Var} {t₁ : Option (Idx Γ₁ (.val p))} {t₂ : Option (Idx Γ₂ (.val p))}
    {body : Prog C ([.val p] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([.val p] ++ (Olds ++ ps))}
    (h : TotalSpec (.val p r₁ t₁) body req ens frame) :
    TotalSpec (.val p r₂ t₂) body req ens frame := ⟨h.normal, h.revert⟩

/-! ## The specifications -/

section Specs

variable {Γ : Ctx} {r : Var} {t : Option (Idx Γ (.val .uint))}

/-- `requires true; ensures \result >= a && \result >= b; ensures \result == a
|| \result == b;` of `function max(uint256 a, uint256 b)`, as normal behavior. -/
theorem max_total :
    TotalSpec (.val .uint r t) (call_part% 2 maxCall) cdlIn![uint a, uint b]{ true }
      cdlIn![uint a, uint b, old, oldNet, uint r]{ r >= a ∧ r >= b ∧ (r == a ∨ r == b) }
      cdlIn![uint a, uint b, old, oldNet, uint r]{ true } := by
  refine anyCaller (TotalSpec.ofValid' (args := call_part% 0 maxCall)
    (ret := call_part% 1 maxCall) ?_ ?_) <;> (sol_symex; sol_close)

/-- `requires true; ensures \result <= a && \result <= b; ensures \result == a
|| \result == b;` of `function min(uint256 a, uint256 b)`, as normal behavior. -/
theorem min_total :
    TotalSpec (.val .uint r t) (call_part% 2 minCall) cdlIn![uint a, uint b]{ true }
      cdlIn![uint a, uint b, old, oldNet, uint r]{ r <= a ∧ r <= b ∧ (r == a ∨ r == b) }
      cdlIn![uint a, uint b, old, oldNet, uint r]{ true } := by
  refine anyCaller (TotalSpec.ofValid' (args := call_part% 0 minCall)
    (ret := call_part% 1 minCall) ?_ ?_) <;> (sol_symex; sol_close)

/-- `requires true;` and the port's four `ensures` clauses of `function
clamp(uint256 x, uint256 minValue, uint256 maxValue) returns (uint256 z)`, as
normal behavior. -/
theorem clamp_total :
    TotalSpec (.val .uint r t) (call_part% 2 clampCall)
      cdlIn![uint x, uint minValue, uint maxValue]{ true }
      cdlIn![uint x, uint minValue, uint maxValue, old, oldNet, uint z]{
        (minValue <= maxValue → minValue <= z ∧ z <= maxValue) ∧
        (minValue <= x ∧ x <= maxValue → z == x) ∧
        (x < minValue ∧ minValue <= maxValue → z == minValue) ∧
        (maxValue < x → z == maxValue) }
      cdlIn![uint x, uint minValue, uint maxValue, old, oldNet, uint z]{ true } := by
  refine anyCaller (TotalSpec.ofValid' (args := call_part% 0 clampCall)
    (ret := call_part% 1 clampCall) ?_ ?_) <;> (sol_symex; sol_close)

/-- `clamp` again, by the port's first two clauses and `ensures maxValue <
minValue -> z == maxValue`, which the port does not state. -/
theorem clamp_range_total :
    TotalSpec (.val .uint r t) (call_part% 2 clampCall)
      cdlIn![uint x, uint minValue, uint maxValue]{ true }
      cdlIn![uint x, uint minValue, uint maxValue, old, oldNet, uint z]{
        (minValue <= maxValue → minValue <= z ∧ z <= maxValue) ∧
        (minValue <= x ∧ x <= maxValue → z == x) ∧
        (maxValue < minValue → z == maxValue) }
      cdlIn![uint x, uint minValue, uint maxValue, old, oldNet, uint z]{ true } := by
  refine anyCaller (TotalSpec.ofValid' (args := call_part% 0 clampCall)
    (ret := call_part% 1 clampCall) ?_ ?_) <;> (sol_symex; sol_close)

end Specs

/-- A run of a `pure` body keeps the whole storage and the ledger. -/
theorem pure_keeps {C : Contract} {ps Γf : Ctx} {P : Prog C ps Γf}
    (hw : Prog.within .pure P = true) (σ : State C ps) (o : Out C σ.H Γf)
    (h : Prog.run σ P = .ok o) : o.st.storage = σ.storage ∧ o.st.net = σ.net :=
  (Prog.run_frame P hw 0 h).1.keeps (by decide)

/-- The frame of the three functions: a run of the body of `max`, `min` or
`clamp` ends with the storage and the ledger it was entered with. -/
theorem keepsStorage :
    (∀ σ o, Prog.run σ (call_part% 2 maxCall) = .ok o →
      o.st.storage = σ.storage ∧ o.st.net = σ.net) ∧
    (∀ σ o, Prog.run σ (call_part% 2 minCall) = .ok o →
      o.st.storage = σ.storage ∧ o.st.net = σ.net) ∧
    (∀ σ o, Prog.run σ (call_part% 2 clampCall) = .ok o →
      o.st.storage = σ.storage ∧ o.st.net = σ.net) :=
  ⟨pure_keeps rfl, pure_keeps rfl, pure_keeps rfl⟩

/-! ## The uses -/

/-- `⟨ y = clamp(x, lo, hi); w = clamp(y, lo, hi); ⟩ w == y`, for all bounds,
an empty interval (`hi < lo`) included: both calls by `clamp_range_total`. -/
theorem clampTwice :
    ⊨ᶠ dl!{ ⟨ y = clamp(x, lo, hi); w = clamp(y, lo, hi); ⟩ w == y } := by
  total_contract .pure clamp_range_total
  · sol_symex; sol_close
  iterate 7 sol_step
  total_contract .pure clamp_range_total <;> (sol_symex; sol_merge; sol_close)

/-- `clampMinMax` from its last leaf, the three calls by `clamp_total`,
`max_total` and `min_total`.  The leaf is a declaration of its own
(`clampMinMaxLeaf`): with the calls before it, `sol_close` exceeds the
standard budget. -/
def clampMinMaxOpen : (P : Prop) ×' (P → ⊨ᶠ dl!{
    lo <= hi → ⟨ y = clamp(x, lo, hi); m = max(x, lo); w = min(m, hi); ⟩ w == y }) := by
  apply PSigma.mk
  intro leaf
  total_contract .pure clamp_total
  · sol_symex; sol_close
  iterate 7 sol_step
  total_contract .pure max_total
  · sol_symex; sol_close
  iterate 5 sol_step
  total_contract .pure min_total
  · sol_symex; sol_close
  · sol_symex; sol_merge; exact leaf

theorem clampMinMaxLeaf : clampMinMaxOpen.1 := by
  show Fml.Valid _
  sol_close

/-- `lo <= hi → ⟨ y = clamp(x, lo, hi); m = max(x, lo); w = min(m, hi); ⟩
w == y`: on a nonempty interval `clamp` is `min(max(x, lo), hi)`. -/
theorem clampMinMax : ⊨ᶠ dl!{
    lo <= hi → ⟨ y = clamp(x, lo, hi); m = max(x, lo); w = min(m, hi); ⟩ w == y } :=
  clampMinMaxOpen.2 clampMinMaxLeaf

/-! ## Controls -/

/-- `clamp(0, 5, 3)`, the frame it is entered with: `minValue > maxValue`. -/
def emptyInterval : State MinMax [.val .uint, .val .uint, .val .uint] :=
  { storage := .nil, H := [], heap := Heap.empty,
    env := (uintOfNat 3, uintOfNat 5, uintOfNat 0, ()) }

/-- `ensures minValue <= z;` without the premise `minValue <= maxValue` fails
from `emptyInterval`, already at the box: `clamp(0, 5, 3)` returns `3`. -/
theorem lowerBound_refuted {Γ : Ctx} {r : Var} {t : Option (Idx Γ (.val .uint))} :
    ¬ FunContract (.val .uint r t) (call_part% 2 clampCall)
      cdlIn![uint x, uint minValue, uint maxValue]{ true }
      cdlIn![uint x, uint minValue, uint maxValue, old, oldNet, uint z]{ minValue <= z } .box :=
  fun h => nomatch (h emptyInterval trivial).1

/-- …so no total specification has that `ensures`, whatever its frame. -/
theorem lowerBound_not_total {Γ : Ctx} {r : Var} {t : Option (Idx Γ (.val .uint))}
    (frame : Fml MinMax ([.val .uint] ++ (Olds ++ [.val .uint, .val .uint, .val .uint]))) :
    ¬ TotalSpec (.val .uint r t) (call_part% 2 clampCall)
      cdlIn![uint x, uint minValue, uint maxValue]{ true }
      cdlIn![uint x, uint minValue, uint maxValue, old, oldNet, uint z]{ minValue <= z } frame :=
  fun h => nomatch (h.normal emptyInterval trivial).1.1

/-- The port's four clauses at `clamp(0, 5, 3)` also accept the result `7`:
on an empty interval they do not determine `z`. -/
theorem portClauses_leaveOpen :
    ⊨ᶠ dl!{ x == 0 ∧ minValue == 5 ∧ maxValue == 3 ∧ z == 7 →
      (minValue <= maxValue → minValue <= z ∧ z <= maxValue) ∧
      (minValue <= x ∧ x <= maxValue → z == x) ∧
      (x < minValue ∧ minValue <= maxValue → z == minValue) ∧
      (maxValue < x → z == maxValue) } := by sol_close

/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @max_total; have := @min_total; have := @clamp_total; have := @clamp_range_total
  have := keepsStorage; have := clampTwice; have := clampMinMax; have := @lowerBound_refuted
  have := @lowerBound_not_total; have := portClauses_leaveOpen; trivial
/-- info: 'Solidity.Examples.TotalSpecs.MinMax.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.Examples.TotalSpecs.MinMax
