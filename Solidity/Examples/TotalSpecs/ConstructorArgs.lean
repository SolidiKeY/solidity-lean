import Solidity.Examples.Benchmark.Inheritance.ConstructorArgs
import Solidity.Examples.Benchmark.Inheritance.UsingFor
import Solidity.Examples.TotalSpecs.Benchmarks
import Solidity.Examples.TotalSpecs.OZNonces
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specifications of a squaring constructor and a doubling library function

The functions of `Examples/Benchmark/Inheritance/ConstructorArgs.lean` and `UsingFor.lean`.
`BaseBase_constructor` and `getA` always return; `Base_constructor` (`m_a *= m_a;`) returns
exactly below `2^128`, `D_double` and `f` exactly below `2^255`, and revert elsewhere
(the diamond of a `TotalSpec` leaves exhaustion aside).
-/

namespace Solidity.Examples.TotalSpecs.ConstructorArgs

open scoped Scoped
open OZNonces (call_revertOnly cons_revertOnly holds_modal_cons_of holds_modal_mono)

namespace Derived

open Solidity.Examples.Benchmark.Inheritance.ConstructorArgs
local instance : InContract := ⟨Derived⟩

def baseBaseCall : Fml Derived [] := dl!{ [ BaseBase_constructor(n); ] true }
def baseCall : Fml Derived [] := dl!{ [ Base_constructor(); ] true }
def getACall : Fml Derived [] := dl!{ [ uint z = getA(); ] true }

/-- `requires true; ensures m_a == a;` of `BaseBase_constructor(uint256 a) { m_a = a; }`, for a
call in any context `Γ`. -/
theorem baseBase_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 baseBaseCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet]{ find(storage, m_a) = se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  let args : Args Derived Γ [.val .uint] :=
    .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))
  refine ⟨FunContract.ofValid' (args := args) ?_, fun σ h => absurd trivial h⟩
  sol_symex; sol_close

/-- `requires true; ensures \result == m_a; assignable \nothing;` of `getA() { return m_a; }`. -/
theorem getA_total :
    TotalSpec (call_part% 1 getACall) (call_part% 2 getACall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ res = find(storage, m_a) }
      cdlIn![old, oldNet, uint res]{ find(storage, m_a) = find(old, m_a) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 getACall) ?_ ?_ <;> (sol_symex; sol_close)

/-- A square fits in `uint256` exactly below `2^128`. -/
theorem square_fits {n : Int} (h : 0 ≤ n) :
    n < 340282366920938463463374607431768211456 ↔
      n * n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  constructor <;> intro hn
  · have := Int.mul_le_mul (Int.le_sub_one_of_lt hn) (Int.le_sub_one_of_lt hn) h (by decide)
    omega
  · refine Int.not_le.mp fun hle => ?_
    have := Int.mul_le_mul hle hle (by decide) h
    omega

/-- `square_fits` of a `uint`, as the closer instantiates it at a square. -/
theorem square_close (a : { n : Int // decide (0 ≤ n ∧
      n < 115792089237316195423570985008687907853269984665640564039457584007913129639936) = true }) :
    a.val < 340282366920938463463374607431768211456 ↔
      a.val * a.val <
        115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  square_fits (of_decide_eq_true a.2).1

section
local grind_pattern square_close => a.val * a.val

/-- `requires m_a < 2^128; ensures m_a == \old(m_a) * \old(m_a);`, a revert otherwise, of
`Base_constructor() { m_a *= m_a; }`. -/
theorem base_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 baseCall)
      cdlIn![]{ m_a < 340282366920938463463374607431768211456 }
      cdlIn![old, oldNet]{ find(storage, m_a) = find(old, m_a) * find(old, m_a) }
      cdlIn![old, oldNet]{ true } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) ?_ ?_ <;> (sol_symex; sol_close)

end

/-! ## The derived constructor -/

def ctorCall : Fml Derived [] := dl!{ [ constructor(); ] true }

/-- `⟨ BaseBase_constructor(7); ⟩ m_a == 7`, by `baseBase_total`. -/
theorem baseBase_seven : ⊨ᶠ dl!{ ⟨ BaseBase_constructor(7); ⟩ m_a == 7 } := by
  total_contract .nonpayable baseBase_total
  all_goals (sol_symex; sol_close)

/-- `m_a == 7 → ⟨ Base_constructor(); ⟩ m_a == 49`, by `base_total`. -/
theorem base_seven : ⊨ᶠ dl!{ m_a == 7 → ⟨ Base_constructor(); ⟩ m_a == 49 } := by
  total_contract .nonpayable base_total
  all_goals (sol_symex; sol_close)

/-- The constructor's body halts only by a revert (`Prog.revOnly` reads no calls and no storage
assignments). -/
theorem ctor_revertOnly (σ : State Derived []) :
    (Prog.run σ (call_part% 2 ctorCall)).RevertOnly := by
  have hnil {Γ : Ctx} := Prog.run_revertOnly (C := Derived) (Γ := Γ) .nil rfl
  refine cons_revertOnly (call_revertOnly _ _ _ (cons_revertOnly ?_ hnil))
    (cons_revertOnly (call_revertOnly _ _ _ fun σ => Prog.run_revertOnly _ rfl σ) hnil) σ
  exact fun σ => (Src.valueT_revertOnly σ _).bind fun _ => (Loc.resolveT_revertOnly σ _).bind
    fun _ => (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- **`Derived`'s constructor returns from every typed state, with `m_a == 49`**: its run ends,
neither reverting nor exhausted. Its two calls are taken by `baseBase_total` and `base_total`. -/
theorem ctor_returns (σ : State Derived []) :
    ∃ o, Prog.run σ (call_part% 2 ctorCall) = .ok o ∧ holds o.st cdlIn![]{ m_a == 49 } := by
  have h : holds σ (.modal .diamond (call_part% 2 ctorCall) .nil cdlIn![]{ m_a == 49 }) :=
    holds_modal_cons_of (holds_modal_mono (baseBase_seven σ) base_seven)
  have hr := ctor_revertOnly σ
  rw [holds_modal_iff] at h
  unfold Prog.runSt at h
  revert h hr
  cases Prog.run σ (call_part% 2 ctorCall) with
  | ok o => exact fun h _ => ⟨o, rfl, h.1⟩
  | error e => exact fun h hr => nomatch (hr e rfl).symm.trans h.1

/-! ## At the bound -/

/-- **Control**: `Base_constructor();` reverts from every state with `m_a == 2^128`. -/
theorem base_reverts (σ : State Derived [])
    (h : holds σ cdlIn![]{ m_a == 340282366920938463463374607431768211456 }) :
    ∃ e, Stmt.run σ (.call "Base_constructor" (call_part% 0 baseCall) (call_part% 1 baseCall)
      (call_part% 2 baseCall)) = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  have hn : ⊨ᶠ dl!{ m_a == 340282366920938463463374607431768211456 →
      ¬ m_a < 340282366920938463463374607431768211456 } := by sol_symex; sol_close
  exact base_total.revert.call_reverts _ rfl (hn σ h)

/-- …and there is such a state. -/
theorem exists_bound :
    ∃ σ : State Derived [], holds σ cdlIn![]{ m_a == 340282366920938463463374607431768211456 } :=
  have h : ⊨ᶠ dl!{ ⟨ m_a -= m_a; m_a += 340282366920938463463374607431768211456; ⟩
      m_a == 340282366920938463463374607431768211456 } := by sol_symex; sol_close
  Benchmarks.AlwaysReverts.exists_of_diamond rfl (State.init Derived) (h _)

end Derived

namespace UsingFor

open Solidity.Examples.Benchmark.Inheritance.UsingFor
local instance : InContract := ⟨C⟩

def doubleCall : Fml C [] := dl!{ [ uint z = D_double(n); ] true }
def fCall : Fml C [] := dl!{ [ uint z = f(n); ] true }

/-- `requires` of both functions: the argument is below `2^255`. -/
abbrev doubleReq : Fml C [.val .uint] :=
  cdlIn![uint se1]{
    se1 < 57896044618658097711785492504343953926634992332820282019728792003956564819968 }

/-- `ensures` of both functions: the result is twice the argument. -/
abbrev doubleEns : Fml C (.val .uint :: (Olds ++ [.val .uint])) :=
  cdlIn![uint se1, old, oldNet, uint res]{ res = 2 * se1 }

/-- `requires self < 2^255; ensures \result == 2 * self;`, a revert otherwise, of
`D_double(uint self) { return 2 * self; }`. -/
theorem double_total :
    TotalSpec (call_part% 1 doubleCall) (call_part% 2 doubleCall) doubleReq doubleEns .tt := by
  refine TotalSpec.ofValid' (args := call_part% 0 doubleCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires a < 2^255; ensures \result == 2 * a;`, a revert otherwise, of
`f(uint a) { return D_double(a); }`; the revert is `double_total`'s. -/
theorem f_total :
    TotalSpec (call_part% 1 fCall) (call_part% 2 fCall) doubleReq doubleEns .tt := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 fCall) ?_, fun σ h => ?_⟩
  · sol_symex; sol_close
  · obtain ⟨e, he, hr⟩ := double_total.revert.call_reverts "D_double"
      (args := .snoc .nil .uint (.fresh "se" 3) (.simple (.local (.there .here))))
      (σ := (CallRet.enterT (call_part% 1 fCall) σ).st) rfl h
    exact ⟨e, Taclets.LoopRun.run_cons_error he, hr⟩

def fBoundCall : Fml C [] := dl!{ [ uint z =
  f(57896044618658097711785492504343953926634992332820282019728792003956564819968); ] true }

/-- **Control**: `z = f(2^255);` reverts from every state of a caller whose one local is `z`. -/
theorem f_reverts (σ : State C [.val .uint]) :
    ∃ e, Stmt.run σ (.call "f" (call_part% 0 fBoundCall) (call_part% 1 fBoundCall)
      (call_part% 2 fBoundCall)) = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  have hf : RevertSpec (call_part% 1 fBoundCall) (call_part% 2 fBoundCall) _ :=
    fun σ h => f_total.revert σ h
  exact hf.call_reverts "f" (args := call_part% 0 fBoundCall) (σ := σ) rfl fun h =>
    absurd ((holds_eq ..).1 h) (fun h => nomatch h)

end UsingFor

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.baseBase_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.baseBase_total

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.getA_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.getA_total

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.square_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.square_fits

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.base_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.base_total

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.ctor_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.ctor_returns

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.base_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.base_reverts

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.Derived.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Derived.exists_bound

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.UsingFor.double_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UsingFor.double_total

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.UsingFor.f_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UsingFor.f_total

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorArgs.UsingFor.f_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UsingFor.f_reverts

end Solidity.Examples.TotalSpecs.ConstructorArgs
