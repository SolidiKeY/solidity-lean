import Solidity.Examples.Benchmark.MathLib.Saturating
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Calls.Bitwise
import Solidity.Tools.Counterexample

/-!
# Total specifications of saturating addition and subtraction

`Math.saturatingAdd` and `Math.saturatingSub` (`Examples/Benchmark/MathLib/Saturating.lean`)
revert at no argument and return by the port's clauses (`saturatingAdd_total`,
`saturatingSub_total`, `requires true`; as in every diamond here, an exhausted run is allowed).
The frame formula keeps the ledger; the contract has no state variable, so no formula reads its
storage, and `body_storage` says of the runs that the storage is kept.

`saturatingAddTarget_valid` is the port's `saturatingAddTarget` from the total specification,
`saturatingAddTarget_proves` the same obligation as `⊢`.  `addSub_le` uses both specifications at
the diamond; `addSub_ne` refutes its equation.

`sol_symex; sol_close` closes `saturatingSub`'s leaf and exhausts its heartbeats on
`saturatingAdd`'s.  That leaf is proved here one update at a time (`word_steps`) from the word laws
of the branchless select `m ^ ((r ^ m) * s)`.
-/

namespace Solidity.Examples.TotalSpecs.Saturating

open Solidity.Examples.Benchmark.MathLib.Saturating
open Solidity.Examples.TotalSpecs.Support
open Semantics (uintBitwise)
open scoped Scoped

local instance : InContract := ⟨Saturating⟩

local notation "MAX" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)
local notation "WORD" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)

/-! ## Word laws -/

/-- `m ^ (r ^ m)` is `r`, at the maximal word `m`. -/
theorem max_xor_xor_max {r : Int} (hr : 0 ≤ r) :
    uintBitwise (· ^^^ ·) MAX (uintBitwise (· ^^^ ·) r MAX) = r := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  show ((_ ^^^ (n ^^^ _) : Nat) : Int) = _
  rw [Nat.xor_comm n, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- `m ^ 0` is `m`. -/
theorem max_xor_zero : uintBitwise (· ^^^ ·) MAX 0 = MAX :=
  Taclets.Calls.uintBitwise_xor_zero_right MAX (by decide)

/-- `r ^ m` is a word. -/
theorem xor_max_word {r : Int} (hr : 0 ≤ r) (hr' : r < WORD) :
    0 ≤ uintBitwise (· ^^^ ·) r MAX ∧ uintBitwise (· ^^^ ·) r MAX < WORD := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.xor_lt_two_pow (n := 256) (by omega)
    (by decide))⟩

/-- The wrapped sum is below `a` exactly when the sum overflows. -/
theorem wrap_lt_iff {a b : Int} (ha : 0 ≤ a) (ha' : a < WORD) (hb : 0 ≤ b) (hb' : b < WORD) :
    (a + b) % WORD < a ↔ WORD ≤ a + b := by
  omega

/-! ## One update at a time -/

section Steps

variable {C : Contract} {Γ Δ : Ctx} {m : Modality} {σ : State C Γ}

/-- An update read with the rest of the formula opaque. -/
theorem step_upd {U : Upd C Γ Δ} {φ : Fml C Δ}
    (h : ∀ ψ, φ = ψ → holds σ (.upd m U ψ)) : holds σ (.upd m U φ) := h φ rfl

/-- A declaration read with the rest of the formula opaque. -/
theorem step_bind {x : Var} {t : LTy} {φ : Fml C (t :: Γ)}
    (h : ∀ ψ, φ = ψ → holds σ (.bind m x t ψ)) : holds σ (.bind m x t φ) := h φ rfl

end Steps

open Lean.Parser.Tactic in
/-- The leaf's updates read one at a time by the closer's `close_rw_s` and the
facts `hs`, the rest of the formula held opaque meanwhile, then its post. -/
local macro "word_steps" "[" hs:simpLemma,* "]" : tactic => `(tactic| (
  repeat
    first | refine step_upd ?_ | refine step_bind ?_
    intro ψ hψ
    simp only [close_rw_s, decide_true, decide_false, cond_true, cond_false,
      exists_eq_left', $hs,*]
    repeat' first | (intro _; skip) | apply And.intro
    all_goals first | (subst hψ; done) | (subst hψ; skip) | omega
  simp only [close_rw_s, $hs,*]))

/-! ## The total specifications -/

/-- The calls the specifications take their bodies from. -/
def addCall : Fml Saturating [] := dl!{ [ uint r = saturatingAdd(a, b); ] true }
@[inherit_doc addCall]
def subCall : Fml Saturating [] := dl!{ [ uint r = saturatingSub(a, b); ] true }

/-- `saturatingAdd`'s leaf at the parameters `a` and `b`: where the sum overflows
the select is `m ^ 0`, elsewhere `m ^ (r ^ m)`. -/
local macro "saturatingAdd_leaf " x:ident y:ident " | " a:ident b:ident : tactic => `(tactic| (
  sol_close_unwrap
  intro σ $x $y _
  have ⟨ha, ha'⟩ : 0 ≤ ($a).val ∧ ($a).val < WORD := of_decide_eq_true ($a).2
  have ⟨hb, hb'⟩ : 0 ≤ ($b).val ∧ ($b).val < WORD := of_decide_eq_true ($b).2
  by_cases H : WORD ≤ ($a).val + ($b).val
  · have hs : ¬ ($a).val ≤ (($a).val + ($b).val) % WORD :=
      Int.not_le.2 ((wrap_lt_iff ha ha' hb hb').2 H)
    have hc : 0 ≤ (($a).val + ($b).val) % WORD ∧ (($a).val + ($b).val) % WORD < WORD := by omega
    word_steps [hs, hc, Int.mul_zero, Int.zero_emod, max_xor_zero]
    omega
  · have hc : (($a).val + ($b).val) % WORD = ($a).val + ($b).val :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hs : ($a).val ≤ ($a).val + ($b).val := by omega
    have h0 : 0 ≤ ($a).val + ($b).val ∧ ($a).val + ($b).val < WORD := by omega
    have hr := max_xor_xor_max (r := ($a).val + ($b).val) (by omega)
    have hy := xor_max_word (r := ($a).val + ($b).val) (by omega) (by omega)
    have hy' := Int.emod_eq_of_lt hy.1 hy.2
    word_steps [hc, hs, h0, hr, hy, hy', Int.mul_one]
    omega))

/-- `saturatingAdd`'s normal behaviour, at the call of `addCall`. -/
theorem saturatingAdd_normal :
    FunContract (call_part% 1 addCall) (call_part% 2 addCall)
      cdlIn![uint se1, uint se2]{ true }
      (.and cdlIn![uint se1, uint se2, old, oldNet, uint res]{
        (se1 <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          res = se1 + se2) ∧
        (se1 >
            115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          res =
            115792089237316195423570985008687907853269984665640564039457584007913129639935) }
        cdlIn![uint se1, uint se2, old, oldNet, uint res]{ ∀ uint k; net(k) = net(oldNet, k) })
      .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 addCall) ?_
  sol_symex
  saturatingAdd_leaf a b | a b

/-- `saturatingSub`'s normal behaviour, at the call of `subCall`. -/
theorem saturatingSub_normal :
    FunContract (call_part% 1 subCall) (call_part% 2 subCall)
      cdlIn![uint se1, uint se2]{ true }
      (.and cdlIn![uint se1, uint se2, old, oldNet, uint res]{
        (se1 >= se2 → res = se1 - se2) ∧ (se1 < se2 → res = 0) }
        cdlIn![uint se1, uint se2, old, oldNet, uint res]{ ∀ uint k; net(k) = net(oldNet, k) })
      .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 subCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures a <= max - b -> \result == a + b;
ensures a > max - b -> \result == max;` of `saturatingAdd(uint256 a, uint256 b)`, for a call that
returns one `uint` in any way: no argument reverts. -/
theorem saturatingAdd_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 addCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, uint res]{
        (se1 <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          res = se1 + se2) ∧
        (se1 >
            115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          res =
            115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      cdlIn![uint se1, uint se2, old, oldNet, uint res]{ ∀ uint k; net(k) = net(oldNet, k) } :=
  ⟨by cases ret with
    | val => exact saturatingAdd_normal
    | rets bs => cases bs with | snoc bs => cases bs; exact saturatingAdd_normal,
    fun _ h => absurd trivial h⟩

/-- `requires true; ensures a >= b -> \result == a - b; ensures a < b -> \result == 0;` of
`saturatingSub(uint256 a, uint256 b)`: no argument reverts. -/
theorem saturatingSub_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 subCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, uint res]{
        (se1 >= se2 → res = se1 - se2) ∧ (se1 < se2 → res = 0) }
      cdlIn![uint se1, uint se2, old, oldNet, uint res]{ ∀ uint k; net(k) = net(oldNet, k) } :=
  ⟨by cases ret with
    | val => exact saturatingSub_normal
    | rets bs => cases bs with | snoc bs => cases bs; exact saturatingSub_normal,
    fun _ h => absurd trivial h⟩

/-- The whole storage is kept by any run between frames of the contract, the two bodies' among
them: with no state variable it has one storage. -/
theorem body_storage {Γ Γ' : Ctx} (P : Prog Saturating Γ Γ') (σ : State Saturating Γ)
    {τ : State Saturating Γ'} (_ : Prog.runSt σ P = .ok τ) : τ.storage = σ.storage := by
  cases τ.storage; cases σ.storage; rfl

/-! ## Uses -/

/-- The port's unknown obligation, by `saturatingAdd_total` at the box. -/
theorem saturatingAddTarget_valid : ⊨ᶠ saturatingAddTarget := by
  unfold saturatingAddTarget
  sol_step
  total_contract .pure (saturatingAdd_total _)
  all_goals (sol_symex; sol_close)

/-- The port's obligation derived, the form a census `✓` entry needs. -/
theorem saturatingAddTarget_proves : ⊢ saturatingAddTarget := by
  unfold saturatingAddTarget
  sol_prove
  sol_leaf
  saturatingAdd_leaf a b | a b

/-- A total specification is of the body's run: it holds of a body with the same runs and
the same `ext`, such as the same function called later, its locals under other fresh names. -/
theorem total_of_run {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body body' : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame) (hx : body'.ext = body.ext)
    (hr : ∀ σ, Prog.run σ body' = Prog.run σ body) : TotalSpec ret body' req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · rw [hx, hr]; exact h.normal σ hq
  · rw [hr]; exact h.revert σ hq

/-- `⟨ c = saturatingAdd(x, y); z = saturatingSub(c, y); ⟩ z <= x`: neither call reverts, and
what is returned is never more than the start value `x`. -/
theorem addSub_le :
    ⊨ᶠ dl!{ ⟨ c = saturatingAdd(x, y); z = saturatingSub(c, y); ⟩ z <= x } := by
  total_contract .pure (saturatingAdd_total _)
  · sol_symex; sol_close
  · iterate 5 sol_step
    total_contract .pure
      (total_of_run (saturatingSub_total (.val .uint _ _)) (by rfl) fun _ => by rfl)
    all_goals (sol_symex; sol_spec_close)

/-! ## Control -/

/-- The run from `x = max`, `y = 1`: the sum saturates at `max`, and `max - 1` is returned. -/
theorem addSub_run :
    ((Prog.runSt (State.init Saturating) (sol{
        uint c = saturatingAdd(
          115792089237316195423570985008687907853269984665640564039457584007913129639935, 1);
        uint z = saturatingSub(c, 1);
      } : Prog Saturating [] [.val .uint, .val .uint])).map fun τ =>
      ((τ.env.1 : PrimTy.uint.Denote).val, (τ.env.2.1 : PrimTy.uint.Denote).val)).toOption =
      some (MAX - 1, MAX) := by
  decide +kernel

/-- …so the start value is not always returned: `z == x` in `addSub_le` is false there. -/
theorem addSub_ne :
    ¬ (⊨ᶠ dl!{ ⟨ c = saturatingAdd(x, y); z = saturatingSub(c, y); ⟩ z == x }) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom [])
    [(.user "x", .uint ⟨2 ^ 256 - 1, by decide +kernel⟩), (.user "y", .uint ⟨1, by decide⟩)]
    (State.init Saturating) (by decide +kernel)

open Lean Elab Command in run_elab do
  for decl in [``saturatingAdd_total, ``saturatingSub_total, ``body_storage,
      ``saturatingAddTarget_valid, ``saturatingAddTarget_proves, ``addSub_le, ``addSub_run,
      ``addSub_ne] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.Saturating
