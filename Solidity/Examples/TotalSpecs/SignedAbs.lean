import Solidity.Calculus.ExactRun
import Solidity.Examples.Benchmark.MathLib.SignedAbs
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of checked negation and `SignedMath.abs`

The functions are the port's (`Examples/Benchmark/MathLib/SignedAbs.lean`).

* `neg` returns `-n` exactly where `n` is not `type(int256).min` (`neg_total`)
  and reverts there (`neg_min_reverts`); `requires true` is refuted
  (`neg_true_not_total`).
* `abs` returns from every state (`abs_total`), and its result is the
  mathematical `|n|` (`abs_natural`), `2^255` at the minimum (`abs_min`).
* Two negations return the start value exactly off the minimum
  (`neg_neg`, `neg_neg_iff`).

A clause compares two terms of one type, so the `ensures` of `abs_total` does
not relate the `uint` result to the `int` argument: it compares each with
literals only, and `|n|` is stated of the run. Missing: a comparison of an
`int` and a `uint` in clauses. (A formula with a cast under a modality is not
a clause.) Neither can a formula equate `storage` and `old`, and this contract
has no state variable to read, so the frame formulas are `true`. The contract
has one storage (`storage_eq`), and `neg_run` and `abs_natural` state
`τ.storage = σ.storage` of the run.
-/

namespace Solidity.Examples.TotalSpecs.SignedAbs

open scoped Scoped
open Solidity.Examples.Benchmark.MathLib.SignedAbs (SignedAbs AbsNaturalSpec)

local instance : InContract := ⟨SignedAbs⟩

def negCall : Fml SignedAbs [] := dl!{ ∀ int n; [ int r = neg(n); ] true }
def absCall : Fml SignedAbs [] := dl!{ ∀ int n; [ uint r = abs(n); ] true }

/-- `type(int256).min`, as the formulas below write it. -/
def intMin : Int := -57896044618658097711785492504343953926634992332820282019728792003956564819968

example : intMin = -2 ^ 255 := by decide +kernel

/-- The contract has no state variable: it has one storage. -/
theorem storage_eq (s t : Storage SignedAbs) : s = t := by
  cases s; cases t; rfl

/-! ## Negation -/

theorem neg_total_call :
    TotalSpec (call_part% 1 negCall) (call_part% 2 negCall)
      cdlIn![int se1]{
        ¬ se1 = -57896044618658097711785492504343953926634992332820282019728792003956564819968 }
      cdlIn![int se1, old, oldNet, int se2]{ se2 = 0 - se1 }
      cdlIn![int se1, old, oldNet, int se2]{ true } := by
  refine TotalSpec.ofValid' (args := call_part% 0 negCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires n != type(int256).min; ensures \result == -n;`, a revert
otherwise, of `function neg(int256 n) { return -n; }`, for a call in any
context `Γ` whose result goes to any local. The frame formula is `true`:
there is one storage (`storage_eq`), and `neg_run` keeps it. -/
theorem neg_total {Γ : Ctx} (r : Var) (res : Option (Idx Γ (.val .int))) :
    TotalSpec (.val .int r res) (call_part% 2 negCall)
      cdlIn![int se1]{
        ¬ se1 = -57896044618658097711785492504343953926634992332820282019728792003956564819968 }
      cdlIn![int se1, old, oldNet, int se2]{ se2 = 0 - se1 }
      cdlIn![int se1, old, oldNet, int se2]{ true } :=
  ⟨neg_total_call.normal, neg_total_call.revert⟩

/-- The `requires` of `neg_total` says that the parameter is not the minimum. -/
theorem requires_iff (σ : State SignedAbs [.val .int]) :
    holds σ cdlIn![int se1]{
        ¬ se1 = -57896044618658097711785492504343953926634992332820282019728792003956564819968 } ↔
      σ.env.1.1 ≠ intMin :=
  not_congr ⟨fun h => congrArg Subtype.val (Option.some.inj h),
    fun h => congrArg some (Subtype.ext h)⟩

/-- **`neg(type(int256).min)` has no successful run**, from any state of any
caller: the call reverts. -/
theorem neg_min_reverts {Γ : Ctx} (f : Name) (r : Var) (res : Option (Idx Γ (.val .int)))
    {args : Args SignedAbs Γ [.val .int]} {σ : State SignedAbs Γ}
    {a : TEnv SignedAbs σ.H [.val .int]} (ha : args.evalT σ = .ok a) (hm : a.1.1 = intMin) :
    ∃ e, Stmt.run σ (.call f args (.val .int r res) (call_part% 2 negCall)) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) :=
  (neg_total r res).revert.call_reverts f ha fun h => (requires_iff _).1 h hm

/-- Control: with `requires true` the specification of `neg` is not total,
whatever it ensures. -/
theorem neg_true_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 negCall) (call_part% 2 negCall) cdlIn![int se1]{ true } ens frame := by
  let σ : State SignedAbs [.val .int] :=
    (State.init SignedAbs).push (t := .val .int) ⟨intMin, by decide⟩
  exact TotalSpec.not_of_reverts σ trivial
    (neg_total_call.revert σ fun h => (requires_iff σ).1 h rfl)

/-! ## Two negations -/

theorem neg_first : ⊨ᶠ dl!{ ∀ int n; ∀ int r;
    (¬ n = -57896044618658097711785492504343953926634992332820282019728792003956564819968 →
      ⟨ r = neg(n); ⟩ (r = 0 - n ∧
        ¬ n = -57896044618658097711785492504343953926634992332820282019728792003956564819968)) } := by
  total_contract .pure (neg_total _ _)
  all_goals (sol_symex; sol_close)

theorem neg_second : ⊨ᶠ dl!{ ∀ int n; ∀ int r;
    ((r = 0 - n ∧
        ¬ n = -57896044618658097711785492504343953926634992332820282019728792003956564819968) →
      ⟨ r = neg(r); ⟩ r = n) } := by
  total_contract .pure (neg_total _ _)
  all_goals (sol_symex; sol_close)

/-- `n != type(int256).min → ⟨ r = neg(n); r = neg(r); ⟩ r == n`, each call
by `neg_total` at the diamond. -/
theorem neg_neg : ⊨ᶠ dl!{ ∀ int n; ∀ int r;
    (¬ n = -57896044618658097711785492504343953926634992332820282019728792003956564819968 →
      ⟨ r = neg(n); r = neg(r); ⟩ r = n) } := by
  intro σ n r hn
  refine (holds_modal_cons_iff ..).mpr ?_
  exact Modality.afterRunTR_imp ((holds_modal_cons_iff ..).mp (neg_first σ n r hn)) fun τ hτ =>
    neg_second { τ with env := () } τ.env.2.1 τ.env.1 hτ.1

/-- The condition of `neg_neg` is exact. -/
theorem neg_neg_iff (σ : State SignedAbs []) (n r : PrimTy.int.Denote) :
    holds ((σ.push (t := .val .int) n).push (t := .val .int) r)
        cdlIn![int n, int r]{ ⟨ r = neg(n); r = neg(r); ⟩ r = n } ↔ n.1 ≠ intMin := by
  refine ⟨fun h hm => ?_, fun hn => neg_neg σ n r ?_⟩
  · have h := (holds_modal_cons_iff ..).mp h
    obtain ⟨e, he, hr⟩ := neg_min_reverts "neg" _ _
      (args := call_part% 0 dl!{ ∀ int n; ∀ int r; [ r = neg(n); ] true })
      (σ := (σ.push (t := .val .int) n).push (t := .val .int) r) rfl hm
    unfold Stmt.runSt at h
    rw [he] at h
    rcases hr with rfl | ⟨_, rfl⟩ <;> nomatch h.1
  · exact fun h => hn (congrArg Subtype.val (Option.some.inj h))

/-! ## Absolute value -/

/-- `abs(n)` returns from every state. Its `ensures` compares the result and `n`
with literals only: at most `2^255`, `0` exactly at `0`, `2^255` exactly at the minimum. -/
theorem abs_total :
    TotalSpec (call_part% 1 absCall) (call_part% 2 absCall)
      cdlIn![int se1]{ true }
      cdlIn![int se1, old, oldNet, uint se2]{
        se2 <= 57896044618658097711785492504343953926634992332820282019728792003956564819968 ∧
        (se2 = 0 ↔ se1 = 0) ∧
        (se2 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 ↔
          se1 = -57896044618658097711785492504343953926634992332820282019728792003956564819968) }
      cdlIn![int se1, old, oldNet, uint se2]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 absCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

private theorem runSt_step {Γ Γ₁ Γ₂ : Ctx} {σ : State SignedAbs Γ} {τ : State SignedAbs Γ₁}
    {s : Stmt SignedAbs Γ Γ₁} {P : Prog SignedAbs Γ₁ Γ₂} (h : Stmt.runSt σ s = .ok τ) :
    Prog.runSt σ (.cons s P) = Prog.runSt τ P := by
  rw [Prog.runSt_cons, h]; rfl

private theorem runSt_decl {Γ : Ctx} {σ : State SignedAbs Γ} {p : PrimTy} {x : Var}
    {e : Val SignedAbs Γ p} {v : p.Denote} (h : e.evalT σ = .ok v) :
    Stmt.runSt σ (.declLocal p x (some e)) = .ok (σ.push (t := .val p) v) := by
  rw [Stmt.runSt_declLocal, h]; rfl

private theorem int_ofInt?_some {n : Int} (h0 : -2 ^ 255 ≤ n) (h1 : n < 2 ^ 255) :
    ∃ v : PrimTy.int.Denote, PrimTy.int.ofInt? n = some v ∧ v.1 = n := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
    (Decide.ofInt?_isSome (p := .int) rfl (n := n)
      (by simp only [PrimTy.lo]; omega) (by simp only [PrimTy.hi]; omega))
  exact ⟨v, hv, Decide.ofInt?_ival hv⟩

private theorem word_some (n : Int) : ∃ v : PrimTy.uint.Denote,
    PrimTy.uint.ofInt? (n % Semantics.uintBound) = some v ∧ v.1 = n % 2 ^ 256 := by
  rw [show Semantics.uintBound = 2 ^ 256 by decide +kernel]
  exact Decide.uint_ofInt?_some (Int.emod_nonneg _ (by decide +kernel))
    (Int.emod_lt_of_pos _ (by decide +kernel))

/-- `neg`'s body returns `-n` with the storage it was entered with, from every
state off the minimum. -/
theorem neg_run (σ : State SignedAbs [.val .int]) (hn : σ.env.1.1 ≠ intMin) : ∃ τ,
    Prog.runSt ((call_part% 1 negCall).enterT σ).st (call_part% 2 negCall) = .ok τ ∧
      τ.env.1.1 = -σ.env.1.1 ∧ τ.storage = σ.storage := by
  have hr := Decide.int_val_bounds σ.env.1
  unfold intMin at hn
  obtain ⟨z, hz, hv⟩ := int_ofInt?_some (n := -σ.env.1.1) (by omega) (by omega)
  exact ⟨_, runSt_step ((Stmt.runSt_assignLocal ..).trans
    (congrArg (Except.map _) (congrArg TRes.ofOpt hz))), hv, rfl⟩

/-- The run of `abs`'s body over its operators' values: `r` is what the
conditional leaves (`n`, or `-n` in two's complement), `v` its word. -/
private theorem abs_run (σ : State SignedAbs [.val .int]) (r : PrimTy.int.Denote)
    (v : PrimTy.uint.Denote) (hc : UnOp.evalT .toUint (p := .int) rfl r = some v)
    (hb : if 0 ≤ σ.env.1.1 then r = σ.env.1 else ∃ w z,
      UnOp.evalT .toUint (p := .int) rfl σ.env.1 = some w ∧
      BinOp.evalT .subW (p := .uint) rfl ⟨0, by decide⟩ w = some z ∧
      UnOp.evalT .toInt (p := .uint) rfl z = some r) : ∃ τ,
    Prog.runSt ((call_part% 1 absCall).enterT σ).st (call_part% 2 absCall) = .ok τ ∧
      (τ.drop (call_part% 2 absCall).ext).env.1 = v ∧ τ.storage = σ.storage := by
  let σ₀ := ((call_part% 1 absCall).enterT σ).st
  let σ₁ := σ₀.push (t := .val .int) (PrimTy.dflt .int)
  refine ⟨_, (runSt_step (τ := σ₁) rfl).trans
    ((runSt_step (τ := σ₀.push (t := .val .int) r) ?_).trans
      (runSt_step (runSt_decl (congrArg TRes.ofOpt hc)))), rfl, rfl⟩
  rw [Stmt.runSt_ite]
  show (if boolT (decide (0 ≤ σ.env.1.1)) then _ else _) = _
  split at hb
  next h => rw [decide_eq_true h, hb]; rfl
  next h =>
    obtain ⟨w, z, hw, hz, hr⟩ := hb
    rw [decide_eq_false h]
    refine (congrArg (Except.map _) ((runSt_step (σ := σ₁) (τ := σ₁.push (t := .val .uint) w)
      (runSt_decl ?_)).trans (runSt_step (runSt_decl (v := r) ?_)))).trans rfl
    · exact congrArg TRes.ofOpt hw
    show (TRes.ofOpt (BinOp.evalT .subW (p := .uint) rfl ⟨0, by decide⟩ w)).bind
      (fun z => TRes.ofOpt (UnOp.evalT .toInt (p := .uint) rfl z)) = _
    rw [hz]; exact congrArg TRes.ofOpt hr

/-- **The result of `abs` is the mathematical `|n|`**, for every `n`: from
every state its body returns, with the port's `AbsNaturalSpec` and the storage
it was entered with. -/
theorem abs_natural (σ : State SignedAbs [.val .int]) : ∃ τ,
    Prog.runSt ((call_part% 1 absCall).enterT σ).st (call_part% 2 absCall) = .ok τ ∧
      AbsNaturalSpec σ.env.1.1 (τ.drop (call_part% 2 absCall).ext).env.1.1 ∧
      τ.storage = σ.storage := by
  have hr := Decide.int_val_bounds σ.env.1
  by_cases h : 0 ≤ σ.env.1.1
  · obtain ⟨v, hv, e⟩ := word_some σ.env.1.1
    obtain ⟨τ, hτ, hτv, hs⟩ := abs_run σ σ.env.1 v hv (by rw [if_pos h])
    refine ⟨τ, hτ, ?_, hs⟩
    rw [hτv, AbsNaturalSpec, if_pos h]
    omega
  · obtain ⟨w, hw, ew⟩ := word_some σ.env.1.1
    obtain ⟨z, hz, ez⟩ := word_some (0 - w.1)
    obtain ⟨r, hr', er⟩ := int_ofInt?_some
      (n := if z.1 < Semantics.intBound then z.1 else z.1 - Semantics.uintBound)
      (by simp only [CloseS.uintBound_eq, CloseS.intBound_eq]; split <;> omega)
      (by simp only [CloseS.uintBound_eq, CloseS.intBound_eq]; split <;> omega)
    obtain ⟨v, hv, e⟩ := word_some r.1
    obtain ⟨τ, hτ, hτv, hs⟩ := abs_run σ r v hv (by rw [if_neg h]; exact ⟨w, z, hw, hz, hr'⟩)
    refine ⟨τ, hτ, ?_, hs⟩
    rw [hτv, AbsNaturalSpec, if_neg h]
    simp only [CloseS.uintBound_eq, CloseS.intBound_eq] at er
    split at er <;> omega

/-- `abs(type(int256).min)` is `2^255`, from every state. -/
theorem abs_min (σ : State SignedAbs [.val .int]) (hm : σ.env.1.1 = intMin) : ∃ τ,
    Prog.runSt ((call_part% 1 absCall).enterT σ).st (call_part% 2 absCall) = .ok τ ∧
      (τ.drop (call_part% 2 absCall).ext).env.1.1 = 2 ^ 255 := by
  obtain ⟨τ, hτ, h, -⟩ := abs_natural σ
  refine ⟨τ, hτ, h.trans ?_⟩
  rw [hm]; decide +kernel

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.storage_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms storage_eq

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.neg_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_total

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.requires_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requires_iff

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.neg_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_run

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.neg_min_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_min_reverts

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.neg_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_true_not_total

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.neg_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_neg

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.neg_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_neg_iff

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.abs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_total

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.abs_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_natural

/-- info: 'Solidity.Examples.TotalSpecs.SignedAbs.abs_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_min

end Solidity.Examples.TotalSpecs.SignedAbs
