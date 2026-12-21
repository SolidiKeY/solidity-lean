import Solidity.Source.AssumptionV2.DispatchTraversal

/-! Forward propagation through actual dispatch prefixes, retaining the entire receipt. -/
namespace Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

private theorem match_refuses {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    (match action.run before with
     | (.ok value, after) => (next value).run after
     | (.error why, after) => (.error why, after)).1 = .error (.refused receipt) := by
  rcases step : action.run before with ⟨result, after⟩
  rw [step] at refused
  change result = _ at refused
  cases refused
  rfl

private theorem sub_refuses {E Γ Δ α} (locals : Locals E.layout Δ) (action : AM E Δ α)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run (locals, before.2)).1 = .error (.refused receipt)) :
    ((AM.sub locals action).run before).1 = .error (.refused receipt) := by
  rcases before with ⟨outer, state⟩
  rcases step : action.run (locals, state) with ⟨result, next, after⟩
  simp only [AM.sub, ExceptT.run, ExceptT.mk] at step refused ⊢
  rw [step] at refused ⊢
  change result = _ at refused
  cases refused
  rfl

/-- Each selected dispatch child returns its identical refusal to its parent.
The edge fixes predecessor fuel, selection, admission and exact child state. -/
theorem dispatch_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : DispatchEdge G program parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | named n F path calls input d ps rs before middle values picked nonempty signature payment length decoded =>
    change ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
      path input).run before).1 = _
    simp only [DispatchStep.run, Family.dispatchCalls, picked, nonempty, signature,
      if_neg payment, if_neg length, pure_bind, AM.run_bind, decoded]
    exact match_refuses _ _ middle receipt (sub_refuses _ _ middle receipt refused)
  | getter n F path calls input d ps r before ri skipped picked payment length valueTypes constant =>
    change ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
      path input).run before).1 = _
    rcases skipped with absent | empty
    · simp only [DispatchStep.run, Family.dispatchCalls, absent, picked, if_neg payment,
        if_neg length, if_neg valueTypes, constant, pure_bind, AM.run_bind]
      exact match_refuses _ _ before receipt (sub_refuses _ _ before receipt refused)
    · cases named : G.pickFn F input <;>
        simp only [DispatchStep.run, Family.dispatchCalls, named, empty, picked, if_neg payment,
          if_neg length, if_neg valueTypes, constant, pure_bind, AM.run_bind] <;>
        exact match_refuses _ _ before receipt (sub_refuses _ _ before receipt refused)
  | emptyBody n F path calls input d before body skipped getter special payment found locals =>
    change ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
      path input).run before).1 = _
    unfold selectedSpecial at special
    rcases skipped with absent | empty
    all_goals
      first
      | simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, absent, getter, special,
          if_neg payment, pure_bind]
      | simp only [empty, ↓reduceIte] at special
        cases named : G.pickFn F input <;>
          simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, named, empty, ↓reduceIte,
            getter, special, if_neg payment, pure_bind]
    all_goals
      split
      · rename_i actual foundActual
        have same : actual = body := Option.some.inj (foundActual.symm.trans found)
        subst actual
        simp only [dif_pos locals, AM.run_bind]
        exact match_refuses _ _ before receipt refused
      · rename_i missing
        simp [found] at missing
  | calldataBody n F path calls input d before middle body skipped getter special payment found
      nonempty locals out allocated =>
    change ((DispatchStep.run G F n ((family G program plan n).dispatchCalls G program F calls)
      path input).run before).1 = _
    unfold selectedSpecial at special
    rcases skipped with absent | empty
    all_goals
      first
      | simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, absent, getter, special,
          if_neg payment, pure_bind]
      | simp only [empty, ↓reduceIte] at special
        cases named : G.pickFn F input <;>
          simp only [DispatchStep.run, Family.dispatchCalls, Family.bodyCall, named, empty, ↓reduceIte,
            getter, special, if_neg payment]
    all_goals
      split
      · rename_i actual foundActual
        have same : actual = body := Option.some.inj (foundActual.symm.trans found)
        subst actual
        simp only [dif_neg nonempty, dif_pos locals, pure_bind, AM.run_bind, allocated]
        exact match_refuses _ _ middle receipt refused
      · rename_i missing
        simp [found] at missing

/-- Forward refusal propagation for the named route with its actual evaluator prefix. -/
theorem dispatch_named_refusal {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan)
    (n F path calls input d ps rs) (before middle : State E []) (values : Vals E.layout ps)
      (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
      (signature : d.fnSig E = some (ps, rs))
      (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
      (length : ¬ input.length < 4 + 32 * ps.length)
      (decoded : (AM.lift (decodeArgs (input.drop 4) ps 0)).run before = (.ok values, middle))
    (receipt : Refusal E)
    (refused : ((Config.of n (.internal F true (path ++ [0]) calls d values rs) (L0 E, middle.2))).Refused G program plan receipt) :
    ((Config.of (n+1) (.dispatch F path calls input) before)).Refused G program plan receipt := by
  apply dispatch_refusal_propagates (child := (Config.of n (.internal F true (path ++ [0]) calls d values rs) (L0 E, middle.2))) _ refused
  exact .named n F path calls input d ps rs before middle values picked nonempty signature payment length decoded

/-- Forward refusal propagation for the getter route with its actual evaluator prefix. -/
theorem dispatch_getter_refusal {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan)
    (n F path calls input d ps r) (before : State E []) (ri : RInit E)
      (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
      (picked : G.pickGetter F input = some (d, ps, r))
      (payment : ¬ F.value.val ≠ 0) (length : ¬ input.length < 4 + 32 * ps.length)
      (valueTypes : ¬ (!((r :: ps).all STy.isValueTy)) = true)
      (constant : G.prog.consts d = some ri)
    (receipt : Refusal E)
    (refused : ((Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2))).Refused G program plan receipt) :
    ((Config.of (n+1) (.dispatch F path calls input) before)).Refused G program plan receipt := by
  apply dispatch_refusal_propagates (child := (Config.of n (.expression F true (path ++ [1]) calls ri.e) (L0 E, before.2))) _ refused
  exact .getter n F path calls input d ps r before ri skipped picked payment length valueTypes constant

/-- Forward refusal propagation for the emptyBody route with its actual evaluator prefix. -/
theorem dispatch_empty_body_refusal {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan)
    (n F path calls input d) (before : State E []) (body : RBody E)
      (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
      (getter : G.pickGetter F input = none) (special : selectedSpecial (E := E) F input = some d)
      (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
      (found : G.prog.body d = some body) (locals : body.locals = [])
    (receipt : Refusal E)
    (refused : ((Config.of n (.modifiers F true body (program.body d body found) body.mods
          (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before)).Refused G program plan receipt) :
    ((Config.of (n+1) (.dispatch F path calls input) before)).Refused G program plan receipt := by
  apply dispatch_refusal_propagates (child := (Config.of n (.modifiers F true body (program.body d body found) body.mods
          (locals ▸ L0 E) ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) before)) _ refused
  exact .emptyBody n F path calls input d before body skipped getter special payment found locals

/-- Forward refusal propagation for the calldataBody route with its actual evaluator prefix. -/
theorem dispatch_calldata_body_refusal {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan)
    (n F path calls input d) (before middle : State E []) (body : RBody E)
      (skipped : G.pickFn F input = none ∨ input.isEmpty = true)
      (getter : G.pickGetter F input = none) (special : selectedSpecial (E := E) F input = some d)
      (payment : ¬ (F.value.val ≠ 0 && !d.specialPayable) = true)
      (found : G.prog.body d = some body) (nonempty : ¬ body.locals = [])
      (locals : body.locals = [.bytes .memory, .bytes .calldata])
      (out : Vals E.layout [.bytes .memory])
      (allocated : (AM.lift (zeroVals n [.bytes .memory])).run before = (.ok out, middle))
    (receipt : Refusal E)
    (refused : ((Config.of n (.modifiers F true body (program.body d body found) body.mods
          (locals ▸ out.onto ((Vals.cons (.cdRef rfl 0 input.length) .nil).onto (L0 E)))
          ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) middle)).Refused G program plan receipt) :
    ((Config.of (n+1) (.dispatch F path calls input) before)).Refused G program plan receipt := by
  apply dispatch_refusal_propagates (child := (Config.of n (.modifiers F true body (program.body d body found) body.mods
          (locals ▸ out.onto ((Vals.cons (.cdRef rfl 0 input.length) .nil).onto (L0 E)))
          ((path ++ [2]) ++ [0]) ((path ++ [2]) ++ [1]) (calls ++ [d])) middle)) _ refused
  exact .calldataBody n F path calls input d before middle body skipped getter special payment found nonempty locals out allocated

end Solidity.Source.AssumptionV2.Traversal
