import Solidity.Source.AssumptionV2.DispatchTraversal

/-! Constant-getter dispatch controls. These are local execution claims, not
aggregate Source provenance or a proof of lowerLoopsCorrect. -/
namespace Solidity.Examples.Source.DispatchTraversal.Getter
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- Invert the operational edge only after actual dispatch has supplied it. -/
private theorem selected {E} (G : Glob E) (program : Program G.prog)
    (n F path calls input d ps r) (before : State E []) (ri : RInit E) (child : Config E)
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (picked : G.pickGetter F input = some (d, ps, r))
    (constant : G.prog.consts d = some ri)
    (edge : DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child) :
    child = Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2) := by
  cases edge with
  | named _ _ _ _ _ _ _ _ _ _ _ named nonempty =>
    rcases skipped with absent | empty
    · simp [named] at absent
    · simp [nonempty] at empty
  | getter _ _ _ _ _ d' ps' r' _ ri' _ getter _ _ _ found =>
    have same := Option.some.inj (getter.symm.trans picked)
    cases same
    rw [constant] at found
    cases found
    rfl
  | emptyBody _ _ _ _ _ _ _ _ _ getter => simp [picked] at getter
  | calldataBody _ _ _ _ _ _ _ _ _ _ getter => simp [picked] at getter

/-- Solidity `uint public constant x = e`: an actual refusal selects precisely
`e`, at predecessor fuel and getter path, with reset locals and the same store.
No payment, length or value-type assumptions are needed: execution proves them. -/
theorem refusal_child {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d ps r) (before : State E []) (ri : RInit E) receipt
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (picked : G.pickGetter F input = some (d, ps, r))
    (constant : G.prog.consts d = some ri)
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ∃ child, DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child = Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2) ∧
      child.fuel + 1 = n+1 ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, propagated⟩ := dispatch_origin G program plan n F path calls input before receipt refused
  exact ⟨child, edge, selected G program n F path calls input d ps r before ri child
    skipped picked constant edge, edge.fuel, propagated⟩

/-- Solidity getter payment is rejected before any expression callback executes,
even if the input is too short or the getter type is unsupported. -/
theorem payment_rejected {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps r) (before : State E [])
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val ≠ 0) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.revert [])), before) := by
  simp [DispatchStep.run, absent, picked, payment, AM.halt]
  rfl

/-- Solidity getter calldata shorter than `4 + 32 * ps.length` reverts before
value-type validation, constant lookup or recursive evaluation. -/
theorem short_calldata {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps r) (before : State E [])
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val = 0)
    (short : input.length < 4 + 32 * ps.length) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.revert [])), before) := by
  simp [DispatchStep.run, absent, picked, payment, short, AM.halt]
  rfl

/-- Solidity getters with a non-value parameter or return type are a primitive
unsupported-type error, not an assumption refusal in the constant expression. -/
theorem unsupported_type {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps r) (before : State E [])
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val = 0)
    (length : ¬ input.length < 4 + 32 * ps.length)
    (types : (r :: ps).all STy.isValueTy = false) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.stuck "getter of this type is not modelled")), before) := by
  simp [DispatchStep.run, absent, picked, payment, length, types, AM.halt]
  rfl

/-- At the exact calldata boundary, a constant getter runs its expression.
A refusal is propagated unchanged, including the child's final global state;
outer locals are restored by `AM.sub`. No type agreement is assumed because
encoding and its type check occur only after a successful child. -/
theorem expression_refusal {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d ps r) (before : State E []) (ri : RInit E) receipt
    (after : State E [])
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val = 0)
    (length : input.length = 4 + 32 * ps.length)
    (types : (r :: ps).all STy.isValueTy = true)
    (constant : G.prog.consts d = some ri)
    (child : ((family G program plan n).expression F true (path ++ [1]) calls ri.e).run
      (L0 E, before.2) = (.error (.refused receipt), after)) :
    (Config.of (n+1) (.dispatch F path calls input) before).run G program plan =
      (.error (.refused receipt), (before.1, after.2)) := by
  change (DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
    path input).run before = _
  simp only [DispatchStep.run, absent, picked, payment, ne_eq, not_true_eq_false, ↓reduceIte,
    length, Nat.lt_irrefl, types, Bool.not_true, pure_bind, constant]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [AM.run_bind]
  simp only [ExceptT.run] at child
  simp only [AM.sub, Family.dispatchCalls, ExceptT.run, ExceptT.mk, child]

/-- A nonconstant Solidity getter can only use legacy storage primitives here;
it cannot manufacture or propagate a recursive constant-expression refusal. -/
theorem nonconstant_no_refusal {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps r)
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r))
    (constant : G.prog.consts d = none) :
    RefusalInvariant (fun _ => False) (DispatchStep.run G F n callbacks path input) := by
  simp only [DispatchStep.run, absent, picked, constant]
  repeat' first
    | contradiction
    | exact RefusalInvariant.lift _
    | exact RefusalInvariant.halt _
    | exact RefusalInvariant.pure _
    | refine RefusalInvariant.bind ?_ (fun _ => ?_)
    | split

/-- A four-byte selector for a one-argument Solidity array getter is short. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G) (n F path d)
    (before : State E []) (absent : G.pickFn F [1, 2, 3, 4] = none)
    (picked : G.pickGetter F [1, 2, 3, 4] = some (d, [.int IntTy.u256], .bool))
    (payment : F.value.val = 0) :
    (DispatchStep.run G F n callbacks path [1, 2, 3, 4]).run before =
      (.error (.source (.revert [])), before) :=
  short_calldata G callbacks n F path _ d [.int IntTy.u256] .bool before absent picked payment (by decide)

/-- Four bytes suffice for a zero-argument Solidity scalar constant getter:
the actual family expression, rather than a constructed edge, refuses. -/
example {E} (G : Glob E) (program : Program G.prog) plan (n F path calls d)
    (before : State E []) (ri : RInit E) receipt (after : State E [])
    (absent : G.pickFn F [1, 2, 3, 4] = none)
    (picked : G.pickGetter F [1, 2, 3, 4] = some (d, [], .bool))
    (payment : F.value.val = 0) (constant : G.prog.consts d = some ri)
    (child : ((family G program plan n).expression F true (path ++ [1]) calls ri.e).run
      (L0 E, before.2) = (.error (.refused receipt), after)) :
    (Config.of (n+1) (.dispatch F path calls [1, 2, 3, 4]) before).run G program plan =
      (.error (.refused receipt), (before.1, after.2)) :=
  expression_refusal G program plan n F path calls _ d [] .bool before ri receipt after
    absent picked payment rfl rfl constant child

/-- Solidity nonconstant getters execute the storage path/read/encoding branch.
A missing constant initializer does not invoke the expression callback; ordinary
storage failures remain primitive Source errors, as `nonconstant_no_refusal` proves. -/
theorem nonconstant_storage {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps r τ)
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val = 0)
    (length : ¬ input.length < 4 + 32 * ps.length)
    (types : (r :: ps).all STy.isValueTy = true)
    (constant : G.prog.consts d = none) (storageType : d.varTy E = some τ) :
    DispatchStep.run G F n callbacks path input = (do
      let (p, ρ) ← AM.lift (getterPath F n (input.drop 4) τ d.path 0)
      let v ← AM.lift (readAt F p ρ)
      AM.lift (encodeVals F n false (.cons (.val v) .nil))) := by
  simp only [DispatchStep.run, absent, picked, payment, ne_eq, not_true_eq_false,
    ↓reduceIte, length, types, Bool.not_true, Bool.false_eq_true, pure_bind,
    constant, storageType]

/-- Solidity constant getters actually enter the expression at predecessor fuel:
with one dispatch step available, the zero-fuel child times out. This remains a
primitive Source timeout, distinct from an assumption-refusal receipt. -/
theorem expression_timeout {E} (G : Glob E) (program : Program G.prog) plan
    (F path calls input d ps r) (before : State E []) (ri : RInit E)
    (absent : G.pickFn F input = none)
    (picked : G.pickGetter F input = some (d, ps, r)) (payment : F.value.val = 0)
    (length : ¬ input.length < 4 + 32 * ps.length)
    (types : (r :: ps).all STy.isValueTy = true)
    (constant : G.prog.consts d = some ri) :
    (Config.of 1 (.dispatch F path calls input) before).run G program plan =
      (.error (.source .timeout), before) := by
  change (DispatchStep.run G F 0 ((family G program plan 0).dispatchCalls G program F calls)
    path input).run before = _
  simp only [DispatchStep.run, absent, picked, payment, ne_eq, not_true_eq_false,
    ↓reduceIte, length, types, Bool.not_true, Bool.false_eq_true, pure_bind, constant]
  rw [AM.run_bind]
  rfl

end Solidity.Examples.Source.DispatchTraversal.Getter
