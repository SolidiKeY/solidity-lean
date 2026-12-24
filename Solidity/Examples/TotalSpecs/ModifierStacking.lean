import Solidity.Examples.Benchmark.Inheritance.ModifierStacking
import Solidity.Examples.TotalSpecs.OZNonces
import Solidity.Examples.TotalSpecs.Ownable2Step
import Solidity.Examples.TotalSpecs.UniswapV2Library

/-!
# Total specification of a function with stacked modifiers

`f` of `Examples/Benchmark/Inheritance/ModifierStacking.lean`:
```solidity
modifier mod(uint256 x) { a += x; _; }
function f(uint256 x) public mod(2) mod(5) mod(x) returns (uint256) { return a; }
```

* `f_total`: `f(x)` returns `a + 7 + x` and leaves it in `a` where that sum is a `uint`
  (`fReq_iff`), and reverts elsewhere.
* `mod2_total`, `mod25_total`: the body up to `mod(2)`, and up to `mod(5)`, returns `a + 2`,
  `a + 7` in `a` where that partial sum fits, and reverts elsewhere.
* `partials_fit`, `partial_overflows`: the bound on the total stands for the three partial sums.
* `f_then_f`: two calls by specification at the diamond.
* `f_grows`: the box, owing no `requires`.
* `third_reverts`: the control, `mod(2)` and `mod(5)` pass and `mod(x)` reverts.

"Returns" is the diamond's: exhaustion aside.

Inlining binds each modifier's argument to a local, so the body is not `Prog.revOnly` and
`TotalSpec.ofValid'` does not take it: the statement kind it lacks is the declaration with an
initializer, `Stmt.declLocal p x (some v)`.  The revert half goes by `revertSpec_ofGuard`, the
whole body as the guard.
-/

namespace Solidity.Examples.TotalSpecs.ModifierStacking

open Solidity.Examples.Benchmark.Inheritance.ModifierStacking
open Ownable2Step (revertSpec_ofGuard run_cons_revertOnly declLocal_revertOnly)
open OZNonces (holds_modal_cons_of holds_modal_mono)
open UniswapV2Library (checked overflow range)
open scoped Scoped
local instance : InContract := ⟨C⟩

/-- The largest `uint`. -/
local notation "MAX" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)

def fCall : Fml C [] := dl!{ [ uint r = f(x); ] true }

/-! ## The specification -/

/-- `requires a + 7 + x <= type(uint).max;` -/
abbrev fReq : Fml C [.val .uint] := cdlIn![uint se1]{
  a + 7 + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- `ensures \result == \old(a) + 7 + x && a == \old(a) + 7 + x;` -/
abbrev fEns : Fml C [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint se1, old, oldNet, uint res]{
    res = find(old, a) + 7 + se1 ∧ find(storage, a) = find(old, a) + 7 + se1 }

/-- Where `fReq` holds, `f` returns with `fEns`. -/
theorem f_normal :
    FunContract (call_part% 1 fCall) (call_part% 2 fCall) fReq (.and fEns .tt) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 fCall) ?_
  sol_symex; sol_close

/-- Where `fReq` fails, `f` reverts. -/
theorem f_reverts : RevertSpec (call_part% 1 fCall) (call_part% 2 fCall) fReq := by
  refine revertSpec_ofGuard (args := call_part% 0 fCall) (call_part% 2 fCall) ?_ ?_ fun _ _ h => h
  · sol_symex; sol_close
  · exact run_cons_revertOnly (declLocal_revertOnly _ _) <|
      run_cons_revertOnly (Stmt.run_revertOnly _ rfl) <|
      run_cons_revertOnly (declLocal_revertOnly _ _) <|
      run_cons_revertOnly (Stmt.run_revertOnly _ rfl) <|
      run_cons_revertOnly (declLocal_revertOnly _ _) <| Prog.run_revertOnly _ rfl

/-- **`f`** returns `\old(a) + 7 + x`, left in `a`, where that sum fits, and reverts elsewhere.
The frame formula is `true`: `a` is the contract's only state variable. -/
theorem f_total : TotalSpec (call_part% 1 fCall) (call_part% 2 fCall) fReq fEns .tt :=
  ⟨f_normal, f_reverts⟩

/-! ## One bound is enough -/

/-- The value of `a` in the storage, as a clause reads it. -/
def aOf {Γ : Ctx} (σ : State C Γ) : PrimTy.uint.Denote :=
  (Storage.obs σ.storage).word (.ref (.ofRoot "a" rfl))

/-- `fReq` on the integers: exactly that `a + 7 + x` fits. -/
theorem fReq_iff (σ : State C [.val .uint]) :
    holds σ fReq ↔ (aOf σ).1 + 7 + σ.env.1.1 ≤ MAX := by
  have ha : Tm.denote σ (.app2 .find (.app0 .storage) (.app0 (.root "a" rfl)) :
      Tm C _ (.val .uint)) = some (aOf σ) := rfl
  generalize aOf σ = v at ha ⊢
  obtain ⟨st, H, hp, ⟨x, ⟨⟩⟩, nt, sb, tx⟩ := σ
  have rv := range v; have rx := range x
  by_cases h : v.1 + 7 ≤ MAX
  · by_cases h' : v.1 + 7 + x.1 ≤ MAX
    · eval_fml [ha, checked (n := v.1 + 7) (by omega) h, checked (by omega) h', h']
    · eval_fml [ha, checked (n := v.1 + 7) (by omega) h, overflow h', h']
  · eval_fml [ha, overflow h]
    omega

/-- The first `n` statements of a program. -/
def firstStmts : Nat → {Γ Δ : Ctx} → Prog C Γ Δ → Σ Θ, Prog C Γ Θ
  | n + 1, _, _, .cons s P => ⟨_, .cons s (firstStmts n P).2⟩
  | _, Γ, _, _ => ⟨Γ, .nil⟩

/-- `mod(2)` of `f`'s body: `uint256 x = 2; a += x;`. -/
abbrev mods2 := (firstStmts 2 (call_part% 2 fCall)).2

/-- `mod(2) mod(5)` of `f`'s body: `uint256 x = 2; a += x;`, then the same with `5`. -/
abbrev mods25 := (firstStmts 4 (call_part% 2 fCall)).2

/-- `mod(2)` leaves `a + 2` in `a` where it fits, and reverts elsewhere. -/
theorem mod2_total : TotalSpec (call_part% 1 fCall) mods2
    cdlIn![uint se1]{
      a + 2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
    cdlIn![uint se1, old, oldNet, uint res]{ find(storage, a) = find(old, a) + 2 } .tt := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 fCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 fCall) mods2 ?_ ?_ fun _ _ h => h⟩
  · simp only [firstStmts]; sol_symex; sol_close
  · simp only [firstStmts]; sol_symex; sol_close
  · exact run_cons_revertOnly (declLocal_revertOnly _ _) <| Prog.run_revertOnly _ rfl

/-- `mod(2) mod(5)` leaves `a + 7` in `a` where it fits, and reverts elsewhere. -/
theorem mod25_total : TotalSpec (call_part% 1 fCall) mods25
    cdlIn![uint se1]{
      a + 7 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
    cdlIn![uint se1, old, oldNet, uint res]{ find(storage, a) = find(old, a) + 7 } .tt := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 fCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 fCall) mods25 ?_ ?_ fun _ _ h => h⟩
  · simp only [firstStmts]; sol_symex; sol_close
  · simp only [firstStmts]; sol_symex; sol_close
  · exact run_cons_revertOnly (declLocal_revertOnly _ _) <|
      run_cons_revertOnly (Stmt.run_revertOnly _ rfl) <|
      run_cons_revertOnly (declLocal_revertOnly _ _) <| Prog.run_revertOnly _ rfl

/-- The partial sums, from `a` and `x`: what `mod2_total`, `mod25_total` and `f_total` leave
in `a`. -/
def partials (a x : Int) : List Int := [a + 2, a + 2 + 5, a + 2 + 5 + x]

/-- Where `fReq` holds, no partial sum overflows. -/
theorem partials_fit {σ : State C [.val .uint]} (h : holds σ fReq) :
    ∀ n ∈ partials (aOf σ).1 σ.env.1.1, (PrimTy.uint.ofInt? n).isSome := by
  rw [fReq_iff] at h
  have ra := range (aOf σ); have rx := range σ.env.1
  simp only [partials, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> rw [(checked (by omega) (by omega)).1] <;> rfl

/-- Where `fReq` fails, a partial sum overflows. -/
theorem partial_overflows {σ : State C [.val .uint]} (h : ¬ holds σ fReq) :
    ∃ n ∈ partials (aOf σ).1 σ.env.1.1, PrimTy.uint.ofInt? n = none := by
  rw [fReq_iff] at h
  exact ⟨(aOf σ).1 + 2 + 5 + σ.env.1.1, by simp [partials], (overflow (by omega)).1⟩

/-! ## Uses -/

/-- The first call of `f_then_f`: it leaves room for the second. -/
theorem f_first : ⊨ᶠ dl!{ ∀ uint c; ∀ uint x; ∀ uint y; ∀ uint r; ∀ uint s;
    ((c == a ∧ a + 14 + x + y <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      ⟨ r = f(x); ⟩ (a == c + 7 + x ∧ r == a ∧ a + 7 + y <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935)) } := by
  total_contract .nonpayable ⟨f_total.normal, f_total.revert⟩
  all_goals (sol_symex; sol_close)

/-- The second call of `f_then_f`. -/
theorem f_second : ⊨ᶠ dl!{ ∀ uint c; ∀ uint x; ∀ uint y; ∀ uint r; ∀ uint s;
    ((a == c + 7 + x ∧ r == a ∧ a + 7 + y <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      ⟨ s = f(y); ⟩ (a == c + 14 + x + y ∧ r == c + 7 + x ∧ s == a)) } := by
  total_contract .nonpayable ⟨f_total.normal, f_total.revert⟩
  all_goals (sol_symex; sol_close)

/-- `r = f(x); s = f(y);` returns where `a + 14 + x + y` fits, and leaves that sum in `a`:
both calls by `f_total` at the diamond. -/
theorem f_then_f : ⊨ᶠ dl!{ ∀ uint c; ∀ uint x; ∀ uint y; ∀ uint r; ∀ uint s;
    ((c == a ∧ a + 14 + x + y <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      ⟨ r = f(x); s = f(y); ⟩ (a == c + 14 + x + y ∧ r == c + 7 + x ∧ s == a)) } :=
  fun σ c x y r s h => holds_modal_cons_of <| holds_modal_mono (f_first σ c x y r s h) fun τ hτ =>
    f_second (τ.withEnv ()) τ.env.2.2.2.2.1 τ.env.2.2.2.1 τ.env.2.2.1 τ.env.2.1 τ.env.1 hτ

/-- `c == a → [ r = f(x); ] c + 7 <= a`: a returning call adds at least `7`, whatever `a` and
`x`; no `requires` is owed, since `f` reverts where it fails. -/
theorem f_grows : ⊨ᶠ dl!{ c == a → [ r = f(x); ] c + 7 <= a } := by
  total_contract .nonpayable ⟨f_total.normal, f_total.revert⟩
  all_goals (sol_symex; sol_close)

/-! ## Control -/

/-- A state before `r = f(x);`: the initial storage, `a == 0`, and the largest `uint` in `x`. -/
def start : State C [.val .uint, .val .uint] :=
  ((State.init C).push (t := .val .uint) ⟨MAX, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩

/-- `f`'s frame there: `x` alone. -/
def frame : State C [.val .uint] := start.withEnv (start.env.2.1, ())

/-- The call `r = f(x)`, with the arguments, return and body of `fCall`. -/
abbrev callF : Stmt C [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .call "f" (call_part% 0 fCall) (call_part% 1 fCall) (call_part% 2 fCall)

/-- **Control**: from `start`, `mod(2)` and `mod(5)` pass and leave `a` increased by `7`, but
`mod(x)` overflows, so the call reverts and returns no state, none with `a` increased by `7`. -/
theorem third_reverts :
    (∃ o, Prog.run ((call_part% 1 fCall).enterT frame).st mods25 = .ok o ∧
      (aOf o.st).1 = (aOf start).1 + 7) ∧
    (∃ e, Stmt.run start callF = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d)) ∧
    ¬ ∃ o, Stmt.run start callF = .ok o ∧ (aOf o.st).1 = (aOf start).1 + 7 := by
  have hr : ∃ e, Stmt.run start callF = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) :=
    f_total.revert.call_reverts "f" (a := (start.env.2.1, ())) rfl
      (fun h => absurd ((fReq_iff frame).1 h) (by decide))
  refine ⟨?_, hr, fun ⟨o, ho, _⟩ => ?_⟩
  · have h : (Prog.run ((call_part% 1 fCall).enterT frame).st mods25).toOption.map
        (fun o => (aOf o.st).1) = some ((aOf start).1 + 7) := by decide +kernel
    revert h
    cases Prog.run ((call_part% 1 fCall).enterT frame).st mods25 with
    | ok o => exact fun h => ⟨o, rfl, Option.some.inj h⟩
    | error e => exact nofun
  · obtain ⟨e, he, _⟩ := hr
    rw [he] at ho
    cases ho

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.f_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_total

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.mod2_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mod2_total

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.mod25_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mod25_total

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.fReq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fReq_iff

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.partials_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partials_fit

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.partial_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_overflows

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.f_then_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_then_f

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.f_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_grows

/-- info: 'Solidity.Examples.TotalSpecs.ModifierStacking.third_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms third_reverts

end Solidity.Examples.TotalSpecs.ModifierStacking
