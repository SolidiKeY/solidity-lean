import Solidity.Source.AssumptionV2.DispatchTraversal

/-! Calldata-local special dispatch controls only. These establish local child
extraction, not aggregate provenance or `lowerLoopsCorrect`. -/
namespace Solidity.Examples.Source.DispatchTraversal.CalldataSpecial
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- The actual zero-initialization prefix allocates one empty memory byte array,
retaining every other component of the state. Two units of fuel are necessary. -/
theorem allocation {E} (n : Nat) (before : State E []) :
    (AM.lift (zeroVals (n+2) [.bytes .memory])).run before =
      (.ok (.cons (.memRef rfl before.2.heap.next) .nil),
        (before.1, {before.2 with heap :=
          (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := rfl

/-- Exact modifier invocation, full post-allocation state and unchanged receipt. -/
def ChildResult {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (path : List Nat) (calls : List Decl) (input : Bytes)
    (d : Decl) (before : State E []) (receipt : Refusal E) (body : RBody E)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata]) : Prop :=
    ∃ child, child.Refused G program plan receipt ∧
      child = Config.of (n+2) (.modifiers F true body (program.body d body found) body.mods
        (locals ▸ ((Vals.cons (.memRef rfl before.2.heap.next) .nil : Vals E.layout [.bytes .memory])).onto
          (((Vals.cons (.cdRef rfl 0 input.length) .nil : Vals E.layout [.bytes .calldata])).onto (L0 E)))
        ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d]))
        (before.1, {before.2 with heap :=
          (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1}) ∧
      child.fuel + 1 = n+3 ∧ child.before.2.heap.next ≠ before.2.heap.next

/-- Special selection and actual lookup exclude all other recursive children.
The allocation equation is computed rather than supplied as a premise. -/
theorem selected_child {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) receipt (body : RBody E)
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ChildResult G program plan n F path calls input d before receipt body found locals := by
  obtain ⟨child, edge, childRefused⟩ :=
    dispatch_origin G program plan (n+2) F path calls input before receipt refused
  have fuel := edge.fuel
  suffices exactChild : child = Config.of (n+2)
      (.modifiers F true body (program.body d body found) body.mods
        (locals ▸ ((Vals.cons (.memRef rfl before.2.heap.next) .nil : Vals E.layout [.bytes .memory])).onto
          (((Vals.cons (.cdRef rfl 0 input.length) .nil : Vals E.layout [.bytes .calldata])).onto (L0 E)))
        ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d]))
      (before.1, {before.2 with heap :=
        (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1}) by
    refine ⟨child, childRefused, exactChild, fuel, ?_⟩
    rw [exactChild]
    exact Nat.succ_ne_self _
  cases edge with
  | named _ _ _ _ _ _ _ _ _ _ _ picked nonempty =>
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty
  | getter _ _ _ _ _ _ _ _ _ _ _ picked => simp [getter] at picked
  | emptyBody _ _ _ _ _ chosen _ b _ _ selected _ lookup empty =>
    have same := Option.some.inj (selected.symm.trans special)
    subst chosen
    have sameBody := Option.some.inj (lookup.symm.trans found)
    subst b
    simp [locals] at empty
  | calldataBody _ _ _ _ _ chosen _ middle b _ _ selected _ lookup _ ls out allocated =>
    have same := Option.some.inj (selected.symm.trans special)
    subst chosen
    have sameBody := Option.some.inj (lookup.symm.trans found)
    subst b
    rw [allocation] at allocated
    cases allocated
    rfl

/-- Actual dispatch with calldata locals: receive empty. -/
theorem receive_empty {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) receipt (body : RBody E)
    (receive : E.special F.contract .receive = some d)
    (getter : G.pickGetter F [] = none)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls []) before).Refused G program plan receipt) :
    ChildResult G program plan n F path calls [] d before receipt body found locals :=
  selected_child G program plan n F path calls [] d before receipt body
    (.inr rfl) getter (by simp [selectedSpecial, receive]) found locals refused

/-- Actual dispatch with calldata locals: fallback empty. -/
theorem fallback_empty {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) receipt (body : RBody E)
    (receive : E.special F.contract .receive = none)
    (fallback : E.special F.contract .fallback = some d)
    (getter : G.pickGetter F [] = none)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls []) before).Refused G program plan receipt) :
    ChildResult G program plan n F path calls [] d before receipt body found locals :=
  selected_child G program plan n F path calls [] d before receipt body
    (.inr rfl) getter (by simp [selectedSpecial, receive, fallback]) found locals refused

/-- Actual dispatch with calldata locals: fallback nonempty. -/
theorem fallback_nonempty {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) receipt (body : RBody E)
    (nonempty : input.isEmpty = false)
    (picked : G.pickFn F input = none)
    (fallback : E.special F.contract .fallback = some d)
    (getter : G.pickGetter F input = none)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (refused : (Config.of (n+3) (.dispatch F path calls input) before).Refused G program plan receipt) :
    ChildResult G program plan n F path calls input d before receipt body found locals :=
  selected_child G program plan n F path calls input d before receipt body
    (.inl picked) getter (by simp [selectedSpecial, nonempty, fallback]) found locals refused

/-- No fuel for zeroVal: allocation times out without changing any state. -/
theorem allocation_zero {E} (before : State E []) :
    (AM.lift (zeroVals 0 [.bytes .memory])).run before =
      (.error (.source .timeout), before) := rfl

/-- One unit reaches zeroData but cannot allocate; the full state is unchanged. -/
theorem allocation_one {E} (before : State E []) :
    (AM.lift (zeroVals 1 [.bytes .memory])).run before =
      (.error (.source .timeout), before) := rfl

/-- Actual dispatch cannot propagate a refusal through either insufficient
allocation-fuel boundary; it returns Source timeout with the full original state. -/
theorem allocation_timeout {E} (G : Glob E) (F : Fr) (n : Nat)
    (callbacks : DispatchCalls G) (path input) (d : Decl) (body : RBody E)
    (before : State E [])
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body)
    (locals : body.locals = [.bytes .memory, .bytes .calldata])
    (low : n = 0 ∨ n = 1) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source .timeout), before) := by
  simp only [selectedSpecial] at special
  simp only [DispatchStep.run]
  split
  · rename_i chosen picked nonempty
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty
  · simp only [getter, special, payment, Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rename_i b lookup
      have same := Option.some.inj (lookup.symm.trans found)
      subst b
      simp only [locals, List.cons_ne_nil, ↓reduceDIte]
      rcases low with rfl | rfl <;> rfl
    · rename_i missing
      simp [found] at missing

/-- Unsupported nonempty special locals fail before allocation or callbacks.
This covers every unsupported shape, retaining the complete state and Source
failure rather than manufacturing an assumption-refusal receipt. -/
theorem unsupported_locals {E} (G : Glob E) (F : Fr) (n : Nat)
    (callbacks : DispatchCalls G) (path input) (d : Decl) (body : RBody E)
    (before : State E [])
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body)
    (nonempty : body.locals ≠ [])
    (unsupported : body.locals ≠ [.bytes .memory, .bytes .calldata]) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.stuck "fallback with this signature is not modelled")), before) := by
  simp only [selectedSpecial] at special
  simp only [DispatchStep.run]
  split
  · rename_i chosen picked nonempty
    rcases skipped with absent | empty
    · simp [picked] at absent
    · simp [nonempty] at empty
  · simp only [getter, special, payment, Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rename_i b lookup
      have same := Option.some.inj (lookup.symm.trans found)
      subst b
      simp only [nonempty, unsupported, ↓reduceDIte]
      rfl
    · rename_i missing
      simp [found] at missing

end Solidity.Examples.Source.DispatchTraversal.CalldataSpecial
