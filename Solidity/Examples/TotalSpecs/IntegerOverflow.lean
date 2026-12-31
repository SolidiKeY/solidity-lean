import Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimal
import Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimalFixed
import Solidity.Examples.TotalSpecs.OZNonces
import Solidity.Examples.TotalSpecs.Ownable2Step

/-!
# SWC-101 subtraction: the fixed `run` reverts exactly where the vulnerable one wraps

Total specifications on the pair `Examples/Benchmark/Swc/IntegerOverflowMinimal{,Fixed}.lean`.
A run starts in the callee's frame (`input` its only local), from any storage.

* `Fixed.sub_total`, `Fixed.run_total`: `requires b <= a` and `requires input <= count`, a
  revert otherwise.
* `Vulnerable.run_returns`: `run` returns from every state, `count` reduced modulo `2^256`.
* `Vulnerable.run_not_total`: so `requires input <= count` is part of no total specification of it.
* `agree_or_wrap`: the two versions compared, from equal `count` and `input`.
* `Vulnerable.port_run`: the port's run from `count = 1` with input `2`, from `run_returns`.
-/

namespace Solidity.Examples.TotalSpecs.IntegerOverflow

open scoped Scoped

/-- The value of `count`, the only state variable of both contracts. -/
def countOf : SFields [("count", .prim .uint)] → Int
  | .cons (.prim c) .nil => c.1

/-- `count` is the whole storage. -/
theorem countOf_inj : {s t : SFields [("count", .prim .uint)]} → countOf s = countOf t → s = t
  | .cons (.prim _) .nil, .cons (.prim _) .nil, h => by cases Subtype.ext h; rfl

/-- `count` is a `uint256`. -/
theorem countOf_bounds : (s : SFields [("count", .prim .uint)]) →
    0 ≤ countOf s ∧ countOf s < 2 ^ 256
  | .cons (.prim c) .nil => uint_bounds c

namespace Fixed

open Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimalFixed
local instance : InContract := ⟨IntegerOverflowMinimal⟩

def subCall : Fml IntegerOverflowMinimal [] := dl!{ [ uint r = sub(x, y); ] true }
def runCall : Fml IntegerOverflowMinimal [] := dl!{ [ run(n); ] true }

/-- The body of `run`. -/
abbrev runBody := call_part% 2 runCall

/-- `requires b <= a; ensures \result == a - b; assignable \nothing;`, a revert otherwise, of
`function sub(uint256 a, uint256 b) { require(b <= a); return a - b; }`. -/
theorem sub_total :
    TotalSpec (call_part% 1 subCall) (call_part% 2 subCall)
      cdlIn![uint se1, uint se2]{ se2 <= se1 }
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{ r = se1 - se2 }
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{
        find(storage, count) = find(old, count) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 subCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `run`'s body halts only by a revert (`Prog.revOnly` reads no calls). -/
theorem run_revertOnly (σ : State IntegerOverflowMinimal [.val .uint]) :
    (Prog.run σ runBody).RevertOnly := by
  refine OZNonces.cons_revertOnly ?_
    (OZNonces.cons_revertOnly (OZNonces.call_revertOnly _ _ _
        fun σ => Prog.run_revertOnly _ rfl σ)
      (OZNonces.cons_revertOnly ?_ fun σ => Prog.run_revertOnly .nil rfl σ)) σ
  · exact fun _ => TRes.RevertOnly.ok _
  · exact fun σ => (Src.valueT_revertOnly σ _).bind fun _ => (Loc.resolveT_revertOnly σ _).bind
      fun _ => (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- `requires input <= count; ensures count == \old(count) - input;`, a revert otherwise, of
`function run(uint256 input) { count = sub(count, input); }`. -/
theorem run_total :
    TotalSpec (call_part% 1 runCall) runBody
      cdlIn![uint se1]{ se1 <= count }
      cdlIn![uint se1, old, oldNet]{ find(storage, count) = find(old, count) - se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 runCall) ?_,
    Ownable2Step.revertSpec_ofGuard (args := call_part% 0 runCall) runBody ?_
      run_revertOnly fun _ _ h => h⟩ <;> (sol_symex; sol_close)

/-- `requires input <= count`, read on the state. -/
theorem req_iff (σ : State IntegerOverflowMinimal [.val .uint]) :
    holds σ cdlIn![uint se1]{ se1 <= count } ↔ σ.env.1.1 ≤ countOf σ.storage := by
  obtain ⟨st, H, heap, ⟨i, u⟩, net, sb, tx⟩ := σ
  match st with
  | .cons (.prim c) .nil =>
  constructor
  · intro h
    exact of_decide_eq_true (Option.some.inj h)
  · intro h
    exact congrArg some (decide_eq_true h)

/-- Where `count < input` the run reverts, by `run_total`. -/
theorem run_reverts (σ : State IntegerOverflowMinimal [.val .uint])
    (h : countOf σ.storage < σ.env.1.1) : Prog.run σ runBody = .error .revert := by
  obtain ⟨e, he, _⟩ := run_total.revert σ (mt (req_iff σ).1 (by omega))
  have he : Prog.run σ runBody = .error e := he
  rw [he, run_revertOnly σ e he]

/-- Where `input <= count` the run returns, with `count` the old one minus the `input` it was
entered with.  Run directly: the `ensures` of `run_total` reads the parameter as the callee
leaves it, so by itself it does not name the entry value. -/
theorem run_returns (σ : State IntegerOverflowMinimal [.val .uint])
    (h : σ.env.1.1 ≤ countOf σ.storage) : ∃ o, Prog.run σ runBody = .ok o ∧
      countOf o.st.storage = countOf σ.storage - σ.env.1.1 := by
  obtain ⟨st, H, heap, ⟨i, u⟩, net, sb, tx⟩ := σ
  match st with
  | .cons (.prim c) .nil =>
  have h : i.1 ≤ c.1 := h
  obtain ⟨w, hv, hw⟩ := Decide.uint_ofInt?_some (n := c.1 - i.1) (by omega) (by
    have := uint_bounds c
    have := uint_bounds i
    omega)
  -- the frame of `sub`, its result variable holding `r`
  let τ (r : PrimTy.uint.Denote) :
      State IntegerOverflowMinimal [.val .uint, .val .uint, .val .uint] :=
    ⟨.cons (.prim c) .nil, H, heap, (r, i, c, ()), net, sb, tx⟩
  have hs : Prog.run (τ (PrimTy.dflt .uint)) (call_part% 2 subCall) =
      .ok ⟨τ w, List.prefix_refl _⟩ := by
    refine (Prog.run_cons_ok (o := ⟨τ _, List.prefix_refl _⟩) ?_).trans
      ((congrArg (Except.map _) (Prog.run_cons_ok (σ := τ (PrimTy.dflt .uint))
        (o := ⟨τ w, List.prefix_refl _⟩) ?_)).trans rfl)
    · show (if decide (i.1 ≤ c.1) then _ else _) = _
      rw [decide_eq_true h]
      rfl
    · show TRes.ofOpt (PrimTy.uint.ofInt? (c.1 - i.1)) >>= _ = _
      rw [hv]
      rfl
  -- the frame of `run`: `count` holds `s`, the call's result `r`
  let ρ (s r : PrimTy.uint.Denote) :
      State IntegerOverflowMinimal [.val .uint, .val .uint] :=
    ⟨.cons (.prim s) .nil, H, heap, (r, i, u), net, sb, tx⟩
  refine ⟨⟨ρ w w, List.prefix_refl _⟩, ?_, hw⟩
  let σ : State IntegerOverflowMinimal [.val .uint] :=
    ⟨.cons (.prim c) .nil, H, heap, (i, u), net, sb, tx⟩
  refine (Prog.run_cons_ok (σ := σ)
    (o := ⟨ρ c (PrimTy.dflt .uint), List.prefix_refl _⟩) ?_).trans
    ((congrArg (Except.map _) (Prog.run_cons_ok (σ := ρ c (PrimTy.dflt .uint))
      (o := ⟨ρ c w, List.prefix_refl _⟩) ?_)).trans rfl)
  · rfl
  · exact congrArg (· >>=
      fun o' : Out IntegerOverflowMinimal H [.val .uint, .val .uint, .val .uint] =>
      pure (⟨o'.st.withEnv (o'.st.env.1, (TEnv.wk o'.ext _ (ρ c w).env).2), o'.ext⟩ :
        Out IntegerOverflowMinimal H [.val .uint, .val .uint])) hs

end Fixed

namespace Vulnerable

open Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimal
local instance : InContract := ⟨IntegerOverflowMinimal⟩

def runCall : Fml IntegerOverflowMinimal [] := dl!{ [ run(n); ] true }

/-- The body of `run`. -/
abbrev runBody := call_part% 2 runCall

/-- **The vulnerable `run` always returns**, with `count` the old one minus `input`, modulo
`2^256`. -/
theorem run_returns (σ : State IntegerOverflowMinimal [.val .uint]) :
    ∃ o, Prog.run σ runBody = .ok o ∧
      countOf o.st.storage = (countOf σ.storage - σ.env.1.1) % 2 ^ 256 := by
  obtain ⟨st, H, heap, ⟨i, u⟩, net, sb, tx⟩ := σ
  match st with
  | .cons (.prim c) .nil =>
  let w : PrimTy.uint.Denote := ⟨(c.1 - i.1) % Semantics.uintBound, Decide.wrap_inRange _⟩
  have hw : w.1 = (c.1 - i.1) % 2 ^ 256 := by
    show _ % Semantics.uintBound = _
    rw [show Semantics.uintBound = 2 ^ 256 by unfold Semantics.uintBound; omega]
  have hv : PrimTy.uint.ofInt? ((c.1 - i.1) % Semantics.uintBound) = some w :=
    dif_pos (Decide.wrap_inRange _)
  let σ : State IntegerOverflowMinimal [.val .uint] :=
    ⟨.cons (.prim c) .nil, H, heap, ⟨i, u⟩, net, sb, tx⟩
  let o : Out IntegerOverflowMinimal σ.H [.val .uint] :=
    ⟨σ.withStorage (.cons (.prim w) .nil), List.prefix_refl _⟩
  refine ⟨o, ?_, hw⟩
  exact Prog.run_cons_ok (σ := σ) (o := o) (P := .nil) (by
    show ((TRes.ofOpt (PrimTy.uint.ofInt? ((c.1 - i.1) % Semantics.uintBound)) >>= fun v =>
      pure (SVal.prim v)) >>= _) = _
    rw [hv]
    rfl)

/-- The port's initial store, `count = 1` (private there). -/
def initialStore : Storage IntegerOverflowMinimal := .cons (.prim (uintOfNat 1)) .nil

/-- **No total specification of the vulnerable `run` has `requires input <= count`**, whatever
it ensures: from `count = 1` with input `2` `requires` fails, and the run returns. -/
theorem run_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 runCall) runBody
      cdlIn![uint se1]{ se1 <= count } ens frame := by
  intro ht
  let τ : State IntegerOverflowMinimal [.val .uint] :=
    (State.ofStorage initialStore).push (t := .val .uint) (uintOfNat 2)
  obtain ⟨e, he, _⟩ := ht.revert τ fun h => by
    have h : (uintOfNat 2).1 ≤ (uintOfNat 1).1 := of_decide_eq_true (Option.some.inj h)
    exact absurd h (by decide)
  obtain ⟨o, ho, _⟩ := run_returns τ
  exact nomatch ho.symm.trans he

/-- …in particular none with the clause of `Fixed.run_total`. -/
theorem run_not_total_clause {frame} :
    ¬ TotalSpec (call_part% 1 runCall) runBody
      cdlIn![uint se1]{ se1 <= count }
      cdlIn![uint se1, old, oldNet]{ find(storage, count) = find(old, count) - se1 } frame :=
  run_not_total

/-- The call `run(e);` from any context returns as `run_returns` says, its argument read as `a`. -/
theorem call_returns {Γ : Ctx} (σ : State IntegerOverflowMinimal Γ)
    {args : Args IntegerOverflowMinimal Γ [.val .uint]} {a : TEnv IntegerOverflowMinimal σ.H _}
    (ha : args.evalT σ = .ok a) :
    ∃ o, Stmt.run σ (.call "run" args .none runBody) = .ok o ∧
      countOf o.st.storage = (countOf σ.storage - a.1.1) % 2 ^ 256 := by
  obtain ⟨o, ho, hc⟩ := run_returns (σ.withEnv a)
  refine ⟨⟨o.st.withEnv (TEnv.wk o.ext Γ σ.env), o.ext⟩, ?_, hc⟩
  show TRun.call args _ _ _ σ = _
  rw [TRun.call_eq, ha]
  exact congrArg (· >>= fun o' : Out IntegerOverflowMinimal σ.H [.val .uint] =>
    pure (⟨o'.st.withEnv (TEnv.wk o'.ext Γ σ.env), o'.ext⟩ : Out _ _ Γ)) ho

/-- **The port's run**, from `run_returns`: from `count = 1`, `run(2)` returns with
`count = 2^256 - 1`. -/
theorem port_run :
    ((Prog.run (State.ofStorage initialStore)
      (sol{ run(2); uint c = count; })).toOption.map
        fun o => o.st.env.1.1) = some (2 ^ 256 - 1) := by
  obtain ⟨o, ho, hc⟩ := call_returns (State.ofStorage initialStore)
    (args := .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 2 rfl))) (a := (uintOfNat 2, ())) rfl
  have ho : Stmt.run (State.ofStorage initialStore) _ = .ok o := ho
  obtain ⟨⟨st, H, heap, u, net, sb, tx⟩, ext⟩ := o
  match st with
  | .cons (.prim c) .nil =>
  have hr := Prog.run_cons_ok (P := (sol{ uint c = count; } : Prog IntegerOverflowMinimal [] _)) ho
  refine (congrArg (fun r => (Except.toOption r).map fun o => o.st.env.1.1) hr).trans ?_
  have hc : c.1 = ((uintOfNat 1).1 - (uintOfNat 2).1) % 2 ^ 256 := hc
  rw [uintOfNat_val (by omega), uintOfNat_val (by omega)] at hc
  exact congrArg some (by omega : c.1 = 2 ^ 256 - 1)

end Vulnerable

section Comparison
open Solidity.Examples.Benchmark.Swc

/-- **The two versions compared**, from equal `count` and `input` (`σ` the fixed one's state, `τ`
the vulnerable one's).  Where `input <= count` both return with one storage; otherwise the fixed
one reverts and the vulnerable one returns with a greater `count`. -/
theorem agree_or_wrap (σ : State IntegerOverflowMinimalFixed.IntegerOverflowMinimal [.val .uint])
    (τ : State IntegerOverflowMinimal.IntegerOverflowMinimal [.val .uint])
    (hc : countOf σ.storage = countOf τ.storage) (hi : σ.env.1.1 = τ.env.1.1) :
    (σ.env.1.1 ≤ countOf σ.storage → ∃ o o',
      Prog.run σ Fixed.runBody = .ok o ∧ Prog.run τ Vulnerable.runBody = .ok o' ∧
        @Eq (SFields [("count", .prim .uint)]) o.st.storage o'.st.storage) ∧
    (countOf σ.storage < σ.env.1.1 →
      Prog.run σ Fixed.runBody = .error .revert ∧
        ∃ o', Prog.run τ Vulnerable.runBody = .ok o' ∧
          countOf τ.storage < countOf o'.st.storage) := by
  obtain ⟨o', ho', hw⟩ := Vulnerable.run_returns τ
  have hσ := countOf_bounds σ.storage
  have hτ := uint_bounds σ.env.1
  refine ⟨fun h => ?_, fun h => ⟨Fixed.run_reverts σ h, o', ho', by omega⟩⟩
  obtain ⟨o, ho, hs⟩ := Fixed.run_returns σ h
  exact ⟨o, o', ho, ho', countOf_inj (by omega)⟩

end Comparison

/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Fixed.sub_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.sub_total
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Fixed.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.run_total
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Fixed.run_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.run_reverts
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Fixed.run_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.run_returns
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Vulnerable.run_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.run_returns
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Vulnerable.run_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.run_not_total
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Vulnerable.run_not_total_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.run_not_total_clause
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Vulnerable.call_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.call_returns
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.Vulnerable.port_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.port_run
/-- info: 'Solidity.Examples.TotalSpecs.IntegerOverflow.agree_or_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agree_or_wrap

end Solidity.Examples.TotalSpecs.IntegerOverflow
