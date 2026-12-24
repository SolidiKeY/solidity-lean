import Solidity.Examples.Benchmark.SolcVerify.StructMapping
import Solidity.Examples.Benchmark.SolcVerify.CaseAnalysisSimple
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specifications of a struct copy with an assert, and of a case split

`f` of `Examples/Benchmark/SolcVerify/StructMapping.lean`, and `correct` and `wrongdefault` of
`Examples/Benchmark/SolcVerify/CaseAnalysisSimple.lean`, each with `requires true`.

* `StructMapping.f_returns`: `f(y, v)` returns from every typed state, so its assert never fails;
  `f_total`: `smap[y].x` is `v`, the other entries keep `x`.
* `StructMapping.storage_write_keeps_memory`, `memory_write_keeps_storage`, and `_loaded` of each:
  the memory struct and the stored one are independent copies.
* `StructMappingControl`: the assert against `v + 1`, unchecked, panics.
* `CaseAnalysisSimple.correct_total`: the three cases, `y` kept where `x == 0`.
* `CaseAnalysisSimple.wrongdefault_total`: `y` is `-1` in every case; `wrongdefault_port_iff`: the
  port's obligation fails exactly where `x > 0` and `msg.value == 0`, which it assumes;
  `wrongdefault_clauses`: of its two clauses only `\old(x) > 0 -> y == 1` fails.

`TotalSpec.ofValid'` takes none of the three bodies (`*_not_revOnly`): `Stmt.revOnly` leaves out
the memory declaration, the memory and storage assignments, `assert` and `if`.  The exceptional
half of `requires true` is empty, so only the normal half is owed.  `f_total` cannot be used at a
call yet (`f_not_within`).
-/

namespace Solidity.Examples.TotalSpecs.StructAssertCases

open scoped Scoped

/-- A sequence neither diverges nor is exhausted if its first statement and its rest are not. -/
theorem cons_ends {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (s.run σ).Ends) (hP : ∀ σ, (Prog.run σ P).Ends) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).Ends := by
  cases h : s.run σ with
  | ok o => rw [Prog.run_cons_ok h]; exact (hP o.st).map _
  | error e =>
    have he := hs σ
    rw [h] at he
    rw [Taclets.LoopRun.run_cons_error h]
    exact ⟨fun h' => he.1 (by cases h'; rfl), fun h' => he.2 (by cases h'; rfl)⟩

/-- An `if` neither diverges nor is exhausted if its branches are not. -/
theorem ite_ends {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {thn : Prog C Γ Γ₁}
    {els : Prog C Γ Γ₂} (ht : ∀ σ, (Prog.run σ thn).Ends) (he : ∀ σ, (Prog.run σ els).Ends)
    (σ : State C Γ) : (Stmt.run σ (.ite c thn els)).Ends := by
  refine (Val.evalT_ends σ c).bind fun v => ?_
  split
  · exact (ht σ).map _
  · exact (he σ).map _

/-- A call neither diverges nor is exhausted if its body is not. -/
theorem call_ends {C : Contract} {Γ Γ' ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} (h : ∀ σ, (Prog.run σ body).Ends)
    (σ : State C Γ) : (Stmt.run σ (.call f args ret body)).Ends := by
  show (TRun.call args ret body.ext body.runR σ).Ends
  rw [TRun.call_eq]
  exact (Args.evalT_revertOnly σ args).ends.bind fun _ => (h _).bind fun _ => .ok _

/-- A diamond over a run that is not exhausted: the run returns, with its postcondition. -/
theorem ok_of_diamond {α : Type} {p : α → Prop} {r : TRes α}
    (h : Modality.diamond.afterRunTR p r) (hr : r.Ends) : ∃ a, r = .ok a ∧ p a := by
  cases r with
  | ok a => exact ⟨a, rfl, h.1⟩
  | error e => exact absurd (congrArg Except.error h.1) hr.2

/-! ## `StructMapping` -/

namespace StructMapping

open Solidity.Examples.Benchmark.SolcVerify.StructMapping
local instance : InContract := ⟨C⟩

def fCall : Fml C [] := dl!{ [ f(y, v); ] true }

theorem f_not_revOnly : (call_part% 2 fCall).revOnly = false := rfl

/-- `requires true; ensures smap[y].x == v; assignable smap[y].x;` of `function f(uint y, uint v)
{ smap[y] = S(v); S memory smem = S(v); assert(smap[y].x == smem.x); }`. -/
theorem f_total :
    TotalSpec (call_part% 1 fCall) (call_part% 2 fCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet]{ find(storage, smap[se1].x) = se2 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        ∀ uint k; (k != se1 → find(storage, smap[k].x) = find(old, smap[k].x)) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 fCall) ?_, fun _ h => absurd trivial h⟩
  sol_prove

/-- `f`'s body neither diverges nor is exhausted: no statement of it can. -/
theorem f_ends (σ : State C [.val .uint, .val .uint]) :
    (Prog.run σ (call_part% 2 fCall)).Ends := by
  refine cons_ends ?_ (cons_ends ?_ (cons_ends ?_ (cons_ends ?_
    (cons_ends ?_ (cons_ends ?_ (cons_ends ?_ (P := .nil) fun _ => TRes.Ends.ok _)))))) σ
  · exact fun _ => .ok _
  · exact fun σ => (MSrc.mvalT_ends σ _).bind fun _ => (MLoc.addrT_ends σ _).bind fun _ =>
      (TRes.Ends.ofOpt _).bind fun _ => .ok _
  · exact fun σ => (MPath.mvalT_ends σ _).bind fun _ => (Loc.resolveT_ends σ _).bind fun _ =>
      (TRes.Ends.ofOpt _).bind fun _ => .ok _
  · exact fun _ => .ok _
  · exact fun σ => (MSrc.mvalT_ends σ _).bind fun _ => (MLoc.addrT_ends σ _).bind fun _ =>
      (TRes.Ends.ofOpt _).bind fun _ => .ok _
  · exact fun σ => (MRhs.evalT_ends σ _).bind fun _ => .ok _
  · refine fun σ => (Val.evalT_ends σ _).bind fun _ => ?_
    split
    · exact .ok _
    · exact ⟨nofun, nofun⟩

/-- **`f(y, v)` returns from every typed state**: its assert never fails, and it does not
revert, diverge or run out of resources either. -/
theorem f_returns (σ : State C [.val .uint, .val .uint]) :
    ∃ o, Prog.run σ (call_part% 2 fCall) = .ok o := by
  obtain ⟨a, ha, -⟩ := ok_of_diamond (f_total.normal σ trivial) ((f_ends σ).map _)
  cases h : Prog.run σ (call_part% 2 fCall) with
  | ok o => exact ⟨o, rfl⟩
  | error e =>
    have ha : (Prog.run σ (call_part% 2 fCall)).map _ = _ := ha
    rw [h] at ha
    exact nomatch ha

/-- `f_total` has no use at a call: `useTotalC` and `useTotalBoxC` ask `Prog.within`, which an
allocating body fails. -/
theorem f_not_within (μ : Mutability) : Prog.within μ (call_part% 2 fCall) = false := by
  cases μ <;> rfl

/-- A later write to the stored struct leaves the memory struct. -/
theorem storage_write_keeps_memory : ⊨ᶠ dl!{ ∀ uint y; ∀ uint v; ∀ uint w;
    ⟨ smap[y] = S(v); S memory smem = S(v); smap[y].x = w; ⟩
      (smem.x == v && smap[y].x == w) } := by
  sol_prove

/-- A later write to the memory struct leaves the stored struct. -/
theorem memory_write_keeps_storage : ⊨ᶠ dl!{ ∀ uint y; ∀ uint v; ∀ uint w;
    ⟨ smap[y] = S(v); S memory smem = S(v); smem.x = w; ⟩
      (smap[y].x == v && smem.x == w) } := by
  sol_prove

/-- …and so where the memory struct is loaded from the stored one. -/
theorem storage_write_keeps_memory_loaded : ⊨ᶠ dl!{ ∀ uint y; ∀ uint v; ∀ uint w;
    ⟨ smap[y] = S(v); S memory smem = smap[y]; smap[y].x = w; ⟩
      (smem.x == v && smap[y].x == w) } := by
  sol_prove

theorem memory_write_keeps_storage_loaded : ⊨ᶠ dl!{ ∀ uint y; ∀ uint v; ∀ uint w;
    ⟨ smap[y] = S(v); S memory smem = smap[y]; smem.x = w; ⟩
      (smap[y].x == v && smem.x == w) } := by
  sol_prove

end StructMapping

/-! ## Control: a wrong assert -/

namespace StructMappingControl

/-- `StructMapping`'s contract, its assert against `v + 1`. -/
def CPlus : Contract := contract!{
  struct S {
    uint x;
  }
  mapping (uint => S) smap;
  function f(uint y, uint v) public {
    smap[y] = S(v);
    S memory smem = S(v);
    unchecked { assert(smap[y].x == v + 1); }
  }
}
local instance : InContract := ⟨CPlus⟩

def fCall : Fml CPlus [] := dl!{ [ f(y, v); ] true }

/-- `f`'s frame at the arguments `y`, `v`, from the initial state. -/
def entry (y v : PrimTy.uint.Denote) : State CPlus [.val .uint, .val .uint] :=
  ((State.init CPlus).push (t := .val .uint) y).push (t := .val .uint) v

/-- The largest `uint`. -/
local notation "MAX" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)

/-- `f(3, 7)` panics. -/
theorem f_panics : (Prog.run (entry ⟨3, by decide⟩ ⟨7, by decide⟩) (call_part% 2 fCall)).halt? =
    some .panic := by
  decide +kernel

/-- …and so does `f(3, type(uint).max)`: `v + 1` wraps to `0` and does not revert. -/
theorem f_panics_at_max : (Prog.run (entry ⟨3, by decide⟩ ⟨MAX, by decide⟩)
    (call_part% 2 fCall)).halt? = some .panic := by
  decide +kernel

end StructMappingControl

/-! ## `CaseAnalysisSimple` -/

namespace CaseAnalysisSimple

open Solidity.Examples.Benchmark.SolcVerify.CaseAnalysisSimple
local instance : InContract := ⟨CaseAnalysisSimple⟩

def correctCall : Fml CaseAnalysisSimple [] := dl!{ [ correct(); ] true }
def wrongCall : Fml CaseAnalysisSimple [] := dl!{ [ wrongdefault(); ] true }

theorem correct_not_revOnly : (call_part% 2 correctCall).revOnly = false := rfl
theorem wrongdefault_not_revOnly : (call_part% 2 wrongCall).revOnly = false := rfl

/-- `requires true; ensures \old(x) > 0 ==> y == 1; ensures \old(x) < 0 ==> y == -1;
ensures \old(x) == 0 ==> y == \old(y); assignable y;` of `function correct()
{ if (x > 0) { y = 1; } else if (x < 0) { y = -1; } }`. -/
theorem correct_total :
    TotalSpec (call_part% 1 correctCall) (call_part% 2 correctCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet]{
        (find(old, x) > 0 → find(storage, y) = 1) ∧
          (find(old, x) < 0 → find(storage, y) = -1) ∧
          (find(old, x) = 0 → find(storage, y) = find(old, y)) }
      cdlIn![old, oldNet]{ find(storage, x) = find(old, x) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 correctCall) ?_, fun _ h => absurd trivial h⟩
  sol_prove

/-- A use at the diamond: `correct();` returns and keeps `y` where `x == 0`. -/
theorem correct_call : ⊨ᶠ dl!{ ∀ int c; ((x == 0 ∧ y == c) →
    ⟨ correct(); ⟩ (y == c && x == 0)) } := by
  have h {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 correctCall) _ _ _ :=
    ⟨correct_total.normal, correct_total.revert⟩
  total_contract .nonpayable h
  all_goals (sol_symex; sol_close)

/-- `requires true; ensures y == -1; assignable y;` of `function wrongdefault()
{ if (x > 0) { y = 1; } y = -1; }`. -/
theorem wrongdefault_total :
    TotalSpec (call_part% 1 wrongCall) (call_part% 2 wrongCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet]{ find(storage, y) = -1 }
      cdlIn![old, oldNet]{ find(storage, x) = find(old, x) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 wrongCall) ?_, fun _ h => absurd trivial h⟩
  sol_prove

/-- The port's clauses one by one: `\old(x) > 0 -> y == 1` fails exactly where `x > 0`, and
`\old(x) < 0 -> y == -1` never does. -/
theorem wrongdefault_clauses : ⊨ᶠ dl!{ { old := storage } ⟨ wrongdefault(); ⟩
    ((find(old, x) > 0 → ¬ (find(old, x) > 0 → find(storage, y) = 1)) ∧
      (¬ find(old, x) > 0 → (find(old, x) > 0 → find(storage, y) = 1)) ∧
      (find(old, x) < 0 → find(storage, y) = -1)) } := by
  sol_prove

/-- Where `x > 0`, `wrongdefault();` ends (exhaustion aside) with the port's clauses false. -/
theorem wrongdefault_fails : ⊨ᶠ dl!{ x > 0 → { old := storage } ⟨ wrongdefault(); ⟩
    ¬ ((find(old, x) > 0 → find(storage, y) = 1) ∧
      (find(old, x) < 0 → find(storage, y) = -1)) } := by
  sol_prove

/-- Where `x > 0` fails, the port's obligation holds. -/
theorem wrongdefault_meets :
    ⊨ᶠ Fml.imp cdlIn![]{ ¬ x > 0 } spec!{ wrongdefault } := by
  sol_prove

/-- The ranges the port's obligation assumes hold of every state. -/
theorem ranges : ⊨ᶠ cdlIn![]{
    (-57896044618658097711785492504343953926634992332820282019728792003956564819968 <= x ∧
      x <= 57896044618658097711785492504343953926634992332820282019728792003956564819967) ∧
    (-57896044618658097711785492504343953926634992332820282019728792003956564819968 <= y ∧
      y <= 57896044618658097711785492504343953926634992332820282019728792003956564819967) } := by
  sol_prove

/-- `wrongdefault`'s body neither diverges nor is exhausted: no statement of it can. -/
theorem wrongdefault_ends (σ : State CaseAnalysisSimple []) :
    (Prog.run σ (call_part% 2 wrongCall)).Ends := by
  have ha (l r) (σ : State CaseAnalysisSimple []) :
      (Stmt.run σ (.assign (T := .prim .int) l r)).Ends :=
    (Src.valueT_ends σ r).bind fun _ => (Loc.resolveT_ends σ l).bind fun _ =>
      (TRes.Ends.ofOpt _).bind fun _ => .ok _
  exact cons_ends
    (ite_ends (els := .nil) (cons_ends (ha _ _) (P := .nil) fun _ => .ok _) fun _ => .ok _)
    (cons_ends (ha _ _) (P := .nil) fun _ => .ok _) σ

/-- **For which `x` the port's clauses fail**: the obligation `spec!{ wrongdefault }` holds at a
state exactly if `x > 0` does not, or `msg.value` is not `0`, which it assumes. -/
theorem wrongdefault_port_iff (σ : State CaseAnalysisSimple []) :
    holds σ spec!{ wrongdefault } ↔
      (holds σ cdlIn![]{ msg.value = 0 } → ¬ holds σ cdlIn![]{ x > 0 }) := by
  constructor
  · intro h h0 hx
    have h1 := Upd.afterT.of_lands (h ⟨(ranges σ).1, (ranges σ).2, h0⟩)
      (Upd.lands_decl (Upd.lands_nil σ) _ (v := σ.storage) rfl)
    have h2 := Upd.afterT.of_lands (wrongdefault_fails σ hx)
      (Upd.lands_decl (Upd.lands_nil σ) _ (v := σ.storage) rfl)
    obtain ⟨τ, hr, hτ⟩ := ok_of_diamond ((holds_modal_iff ..).1 h2)
      (((cons_ends (call_ends wrongdefault_ends) (P := .nil) (fun _ => .ok _) _).map _).bind
        fun _ => .ok _)
    have h1 := (holds_modal_iff ..).1 h1
    erw [hr] at h1
    exact hτ h1.1
  · intro h hr
    by_cases hx : holds σ cdlIn![]{ x > 0 }
    · exact absurd hx (h hr.2.2)
    · exact wrongdefault_meets σ hx hr

end CaseAnalysisSimple

/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMapping.f_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMapping.f_total
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMapping.f_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMapping.f_returns
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMapping.storage_write_keeps_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMapping.storage_write_keeps_memory
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMapping.memory_write_keeps_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMapping.memory_write_keeps_storage
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMapping.storage_write_keeps_memory_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMapping.storage_write_keeps_memory_loaded
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMapping.memory_write_keeps_storage_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMapping.memory_write_keeps_storage_loaded
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.StructMappingControl.f_panics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StructMappingControl.f_panics
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.CaseAnalysisSimple.correct_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CaseAnalysisSimple.correct_total
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.CaseAnalysisSimple.wrongdefault_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CaseAnalysisSimple.wrongdefault_total
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.CaseAnalysisSimple.wrongdefault_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CaseAnalysisSimple.wrongdefault_clauses
/-- info: 'Solidity.Examples.TotalSpecs.StructAssertCases.CaseAnalysisSimple.wrongdefault_port_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CaseAnalysisSimple.wrongdefault_port_iff

end Solidity.Examples.TotalSpecs.StructAssertCases
