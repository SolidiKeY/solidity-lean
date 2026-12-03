import Solidity.Source.AssumptionV2.DispatchTraversal

/-! Actual empty-local receive and fallback dispatch, exact refusal children,
and primitive rejection boundaries. -/

namespace Solidity.Examples.Source.DispatchTraversal.EmptySpecial
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- `receive() external payable {}` and empty-local fallback enter the exact
modifier callback, without an initialization action or intermediate update. -/
theorem empty_run {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (body : RBody E)
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body) (locals : body.locals = []) :
    DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls) path input =
      (do let _ ← (family G program plan n).modifiers F true body
            (program.body d body found) body.mods (locals ▸ L0 E)
            ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])
          pure []) := by
  cases picked : G.pickFn F input <;> cases empty : input.isEmpty
  all_goals try (solve | rcases skipped with h | h <;> simp_all)
  all_goals
    have chosen := special
    unfold selectedSpecial at chosen
    simp only [empty, Bool.false_eq_true, ↓reduceIte] at chosen
    simp only [DispatchStep.run, picked, empty, Bool.false_eq_true, ↓reduceIte,
      getter, chosen, payment, pure_bind, Family.dispatchCalls, Family.bodyCall]
    split
    · rename_i b hb
      have same : b = body := Option.some.inj (hb.symm.trans found)
      subst b
      simp only [dif_pos locals]
    · rename_i hb
      simp [found] at hb

/-- Actual recursive refusal from an empty-local special body retains the
receipt, full initial state, lookup proof, local initialization and both paths. -/
theorem empty_refusal {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls input d) (before : State E []) (body : RBody E) receipt
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body) (locals : body.locals = [])
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  obtain ⟨child, edge, childRefused⟩ :=
    dispatch_origin G program plan n F path calls input before receipt refused
  have selected : child = Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before := by
    cases edge with
    | named => simp_all
    | getter => simp_all
    | emptyBody _ _ _ _ _ d' _ body' _ _ special' _ found' _ =>
      have sameDecl : d' = d := Option.some.inj (special'.symm.trans special)
      subst d'
      have sameBody : body' = body := Option.some.inj (found'.symm.trans found)
      subst body'
      rfl
    | calldataBody _ _ _ _ _ d' _ _ body' _ _ special' _ found' nonempty' _ _ _ =>
      have sameDecl : d' = d := Option.some.inj (special'.symm.trans special)
      subst d'
      have sameBody : body' = body := Option.some.inj (found'.symm.trans found)
      subst body'
      exact False.elim (nonempty' locals)
  subst child
  exact ⟨edge, childRefused, rfl, rfl⟩

/-- Empty calldata selects receive even when fallback is also installed. -/
theorem receive_priority {E : Env} (F : Fr) (receive fallback : Decl)
    (present : E.special F.contract .receive = some receive)
    (other : E.special F.contract .fallback = some fallback) :
    selectedSpecial (E := E) F [] = some receive := by
  simp [selectedSpecial, present]

/-- Empty calldata selects fallback when receive is absent. -/
theorem empty_fallback {E : Env} (F : Fr) (fallback : Decl)
    (absent : E.special F.contract .receive = none)
    (present : E.special F.contract .fallback = some fallback) :
    selectedSpecial (E := E) F [] = some fallback := by
  simp [selectedSpecial, absent, present]

/-- Nonempty calldata selects fallback regardless of receive availability. -/
theorem nonempty_fallback {E : Env} (F : Fr) (fallback : Decl) (input : Bytes)
    (nonempty : input.isEmpty = false)
    (present : E.special F.contract .fallback = some fallback) :
    selectedSpecial (E := E) F input = some fallback := by
  simp [selectedSpecial, nonempty, present]

/-- A nonpayable special function rejects value before any body callback. -/
theorem payment_rejection {E} (G : Glob E) (F : Fr) n (callbacks : DispatchCalls G)
    path input d (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (rejected : (F.value.val ≠ 0 && !d.specialPayable) = true) :
    DispatchStep.run G F n callbacks path input = AM.halt (.revert []) := by
  cases picked : G.pickFn F input <;> cases empty : input.isEmpty
  all_goals try (solve | rcases skipped with h | h <;> simp_all)
  all_goals
    have chosen := special
    unfold selectedSpecial at chosen
    simp only [empty, Bool.false_eq_true, ↓reduceIte] at chosen
    simp only [DispatchStep.run, picked, empty, Bool.false_eq_true, ↓reduceIte,
      getter, chosen, rejected]
    simp [AM.halt]

/-- A selected special declaration without a body is a primitive stuck result. -/
theorem absent_body {E} (G : Glob E) (F : Fr) n (callbacks : DispatchCalls G)
    path input d (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (absent : G.prog.body d = none) :
    DispatchStep.run G F n callbacks path input =
      AM.halt (.stuck "special function without a body") := by
  cases picked : G.pickFn F input <;> cases empty : input.isEmpty
  all_goals try (solve | rcases skipped with h | h <;> simp_all)
  all_goals
    have chosen := special
    unfold selectedSpecial at chosen
    simp only [empty, Bool.false_eq_true, ↓reduceIte] at chosen
    simp only [DispatchStep.run, picked, empty, Bool.false_eq_true, ↓reduceIte,
      getter, chosen, payment, pure_bind]
    split
    · rename_i b hb
      simp [absent] at hb
    · rfl

/-- Unsupported local shapes stop before recursion; calldata locals are a
separate supported branch, excluded explicitly here rather than rejected. -/
theorem local_boundary {E} (G : Glob E) (F : Fr) n (callbacks : DispatchCalls G)
    path input d (body : RBody E)
    (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none)
    (special : selectedSpecial (E := E) F input = some d)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body) (nonempty : body.locals ≠ [])
    (unsupported : body.locals ≠ [.bytes .memory, .bytes .calldata]) :
    DispatchStep.run G F n callbacks path input =
      AM.halt (.stuck "fallback with this signature is not modelled") := by
  cases picked : G.pickFn F input <;> cases empty : input.isEmpty
  all_goals try (solve | rcases skipped with h | h <;> simp_all)
  all_goals
    have chosen := special
    unfold selectedSpecial at chosen
    simp only [empty, Bool.false_eq_true, ↓reduceIte] at chosen
    simp only [DispatchStep.run, picked, empty, Bool.false_eq_true, ↓reduceIte,
      getter, chosen, payment, pure_bind]
    split
    · rename_i b hb
      have same : b = body := Option.some.inj (hb.symm.trans found)
      subst b
      simp only [dif_neg nonempty, dif_neg unsupported]
    · rename_i hb
      simp [found] at hb

/-- Primitive rejection never creates or propagates a recursive receipt. -/
theorem primitive_not_refused {E} (G : Glob E) (F : Fr) n (callbacks : DispatchCalls G)
    path input why (primitive : DispatchStep.run G F n callbacks path input = AM.halt why)
    (before : State E []) receipt :
    ((DispatchStep.run G F n callbacks path input).run before).1 ≠ .error (.refused receipt) := by
  rw [primitive]
  intro impossible
  cases impossible

section SelectedRuns
variable {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) (path : List Nat)
    (calls : List Decl) (d : Decl) (body : RBody E)
    (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
    (found : G.prog.body d = some body) (locals : body.locals = [])
include payment

/-- Empty calldata actually enters the receive body, independently of named selection. -/
theorem receive_run (getter : G.pickGetter F [] = none)
    (receive : E.special F.contract .receive = some d) :
    DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls) path [] =
      (do let _ ← (family G program plan n).modifiers F true body
            (program.body d body found) body.mods (locals ▸ L0 E)
            ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])
          pure []) := by
  exact empty_run G program plan n F path calls [] d body (.inr rfl) getter
    (by simp [selectedSpecial, receive]) payment found locals

/-- Without receive, empty calldata actually enters fallback. -/
theorem empty_fallback_run (getter : G.pickGetter F [] = none)
    (receive : E.special F.contract .receive = none)
    (fallback : E.special F.contract .fallback = some d) :
    DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls) path [] =
      (do let _ ← (family G program plan n).modifiers F true body
            (program.body d body found) body.mods (locals ▸ L0 E)
            ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])
          pure []) := by
  exact empty_run G program plan n F path calls [] d body (.inr rfl) getter
    (empty_fallback F d receive fallback) payment found locals

/-- Unmatched nonempty calldata actually enters fallback with empty locals. -/
theorem nonempty_fallback_run (input : Bytes) (nonempty : input.isEmpty = false)
    (picked : G.pickFn F input = none) (getter : G.pickGetter F input = none)
    (fallback : E.special F.contract .fallback = some d) :
    DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls) path input =
      (do let _ ← (family G program plan n).modifiers F true body
            (program.body d body found) body.mods (locals ▸ L0 E)
            ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])
          pure []) := by
  exact empty_run G program plan n F path calls input d body (.inl picked) getter
    (nonempty_fallback F d input nonempty fallback) payment found locals

/-- Receive priority also fixes the actual recursive refusal child when fallback is installed. -/
theorem receive_refusal (getter : G.pickGetter F [] = none)
    (receive : E.special F.contract .receive = some d) (fallback : Decl)
    (also : E.special F.contract .fallback = some fallback)
    (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls []) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  exact empty_refusal G program plan n F path calls [] d before body receipt (.inr rfl) getter
    (receive_priority F d fallback receive also) payment found locals refused

/-- Empty-input fallback propagates the unchanged receipt from its exact modifier child. -/
theorem empty_fallback_refusal (getter : G.pickGetter F [] = none)
    (receive : E.special F.contract .receive = none)
    (fallback : E.special F.contract .fallback = some d)
    (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls []) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls []) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  exact empty_refusal G program plan n F path calls [] d before body receipt (.inr rfl) getter
    (empty_fallback F d receive fallback) payment found locals refused

/-- Nonempty-input fallback propagates the unchanged receipt from its exact modifier child. -/
theorem nonempty_fallback_refusal (input : Bytes) (nonempty : input.isEmpty = false)
    (picked : G.pickFn F input = none) (getter : G.pickGetter F input = none)
    (fallback : E.special F.contract .fallback = some d)
    (before : State E []) receipt
    (refused : (Config.of (n+1) (.dispatch F path calls input) before).Refused G program plan receipt) :
    let child := Config.of n (.modifiers F true body (program.body d body found) body.mods
      (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before
    DispatchEdge G program (Config.of (n+1) (.dispatch F path calls input) before) child ∧
      child.Refused G program plan receipt ∧ child.fuel + 1 = n+1 ∧ child.before = before := by
  exact empty_refusal G program plan n F path calls input d before body receipt (.inl picked) getter
    (nonempty_fallback F d input nonempty fallback) payment found locals refused

end SelectedRuns

end Solidity.Examples.Source.DispatchTraversal.EmptySpecial
