import Solidity.Source.AssumptionV2.LoopTraversal
import Solidity.Source.AssumptionV2.Traversal
import Solidity.Source.AssumptionV2.ModifierTraversal
import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure
import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Expression
import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Dispatch
import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment
import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Statement

/-! Child-to-parent propagation from selected evaluator edges and exact child refusal. -/
namespace Solidity.Source.AssumptionV2.Traversal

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

private theorem bind_refuses_first {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  exact match_refuses action next before receipt refused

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

/-- A real selected condition, body, post or recurrence refusal is returned by
 the parent iteration with the same receipt before any later action. -/
theorem loop_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : LoopEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | condition n F known path calls nps ph expression post body locals before =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      (.some expression) post body locals).run before).1 = _
    unfold ForStep.run
    apply bind_refuses_first
    exact sub_refuses locals _ before receipt refused
  | body n F known path calls nps ph cond post body locals next before after guard =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      cond post body locals).run before).1 = _
    cases guard with
    | absent =>
      simp only [ForStep.run, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact bind_refuses_first _ _ _ _ refused
    | present e v next middle after go evaluation lookup =>
      simp only [ForStep.run, AM.run_bind, evaluation, lookup, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      apply match_refuses
      exact refused
  | post n F known path calls nps ph cond expression body locals guarded next before middle after guard progress =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      cond (.some expression) body locals).run before).1 = _
    cases guard <;> cases progress <;>
      simp only [ForStep.run, AM.run_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, *] <;>
      apply match_refuses <;>
      exact sub_refuses next _ after receipt refused
  | recurrence n F known path calls nps ph cond post body locals guarded next final before middle after last guard progress posted =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      cond post body locals).run before).1 = _
    cases guard <;> cases progress <;> cases posted <;>
      simp only [ForStep.run, AM.run_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, *] <;>
      exact refused

/-- A successfully entered typed internal child exports a refusal before
 any return conversion, with the original dispatched frame and receipt. -/
theorem internal_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : InternalEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | body n F known path calls d values rs before after b rv found initialized frame =>
      change ((InternalStep.run G F n known ((family G program plan n).bodyCall G program calls)
        path d values rs).run before).1 = _
      unfold InternalStep.run
      split
      · rename_i missing
        rw [found] at missing
        cases missing
      · rename_i actual foundActual
        have same : actual = b := Option.some.inj (foundActual.symm.trans found)
        subst actual
        simp only [AM.run_bind, initialized, dif_pos frame]
        apply match_refuses
        exact refused

/-- The selected operand propagates refusal in the actual pipeline order. -/
theorem pair_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : PairEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((ArgumentStep.pair G.pipeline ((family G program plan _).arguments _ _ _) _ _ _).run _).1 = _
  all_goals
    simp only [Config.of, ArgumentStep.pair, Family.arguments, AM.run_bind, *]
    exact match_refuses _ _ _ _ refused

/-- Ordinary arguments propagate only along the actually visited head or tail. -/
theorem args_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ArgsEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((ArgumentStep.args ((family G program plan _).arguments _ _ _) _ _).run _).1 = _
  all_goals
    simp only [Config.of, ArgumentStep.args, Family.arguments, AM.run_bind, *]
    exact match_refuses _ _ _ _ refused

/-- Reversed arguments preserve the successful tail prefix before visiting the head. -/
theorem reversed_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ReversedEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((ArgumentStep.reversed ((family G program plan _).arguments _ _ _) _ _).run _).1 = _
  all_goals
    simp only [Config.of, ArgumentStep.reversed, Family.arguments, AM.run_bind, *]
    exact match_refuses _ _ _ _ refused

/-- A converted tail is visited only after both expression and conversion succeed. -/
theorem converted_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ConvertedEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((ArgumentStep.converted _ _ ((family G program plan _).arguments _ _ _) _ _).run _).1 = _
  all_goals
    simp only [Config.of, ArgumentStep.converted, Family.arguments, AM.run_bind, *]
    exact match_refuses _ _ _ _ refused

/-- Builtins return refusal from the argument traversal selected by their actual order. -/
theorem builtin_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : BuiltinEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((BuiltinStep.run G _ _ ((family G program plan _).arguments _ _ _) _ _ _ _).run _).1 = _
  all_goals
    simp only [Config.of, BuiltinStep.run, Family.arguments, Bool.false_eq_true, ↓reduceIte, AM.run_bind, *]
    exact match_refuses _ _ _ _ refused

/-- Location children propagate after the exact required projection prefix. -/
theorem location_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : LocationEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((ArgumentStep.location _ _ ((family G program plan _).arguments _ _ _) _ _).run _).1 = _
  all_goals
    simp only [Config.of, ArgumentStep.location, Family.arguments, AM.run_bind, *]
    exact match_refuses _ _ _ _ refused

-- The matching Source normalization is private; this equality only reassociates its unchanged action.
private theorem payment_normalize {E Γ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) :
    PaymentStep.run ((family G program plan n).expressionCalls F known calls) path a v = (do
      let x ← paymentAddress G program plan n F known (path ++ [0]) calls a
      let w ← paymentValue G program plan n F known (path ++ [1]) calls v
      let (out, _) ← AM.sub (L0 E) ((family G program plan n).address F (path ++ [2]) calls x
        ⟨w.toNat % 2^256, Nat.mod_lt _ (by decide)⟩ [] false)
      pure out) := by
  have congrBind {α β} (action : AM E Γ α) (left right : α → AM E Γ β)
      (same : ∀ value, left value = right value) : (action >>= left) = (action >>= right) :=
    congrArg (fun next => action >>= next) (funext same)
  simp only [PaymentStep.run, Family.expressionCalls, Family.arguments,
    paymentAddress, paymentValue, bind_assoc, pure_bind]
  apply congrBind
  intro addressResult
  apply congrBind
  intro addressVal
  cases addressVal <;> try contradiction
  case address x =>
    simp only [pure_bind]
    apply congrBind
    intro valueResult
    apply congrBind
    intro valueVal
    cases valueVal <;> try contradiction
    case int w bound => simp only [pure_bind]

/-- Payment preserves the address/value order and enters the selected empty scope. -/
theorem payment_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : PaymentEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | address n F known path calls a v before =>
    change ((PaymentStep.run ((family G program plan n).expressionCalls F known calls)
      path a v).run before).1 = _
    unfold PaymentStep.run
    apply bind_refuses_first
    exact refused
  | value n F known path calls a v before middle x prior =>
    change ((PaymentStep.run ((family G program plan n).expressionCalls F known calls)
      path a v).run before).1 = _
    rw [payment_normalize]
    simp only [AM.run_bind, prior]
    apply match_refuses
    exact bind_refuses_first _ _ _ _ refused
  | call n F known path calls a v before middle after x w first second =>
    change ((PaymentStep.run ((family G program plan n).expressionCalls F known calls)
      path a v).run before).1 = _
    rw [payment_normalize]
    simp only [AM.run_bind, first, second]
    apply match_refuses
    exact sub_refuses _ _ _ _ refused

private theorem attempt_refuses {E Γ α} (action : AM E Γ α) before receipt
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((AM.attempt action).run before).1 = .error (.refused receipt) := by
  rcases step : action.run before with ⟨result, after⟩
  rw [step] at refused
  change result = _ at refused
  cases refused
  simp only [ExceptT.run] at step
  simp only [AM.attempt, ExceptT.run, ExceptT.mk, step]

private theorem frame_refuses {E Γ α} {plan before entered} (action : AM E Γ α) receipt
    (entry : FrameEntry plan before entered)
    (refused : (action.run entered).1 = .error (.refused receipt)) :
    ((AM.frame plan action).run before).1 = .error (.refused receipt) := by
  cases entry with
  | plain => exact refused
  | planned points before checked framed entered first pushed second =>
    simp only [AM.frame, AM.run_bind, first, pushed]
    apply match_refuses
    apply attempt_refuses
    simp only [AM.run_bind, second]
    exact match_refuses _ _ _ _ refused

/-- Entered dispatch refusal passes both resource checks and bypasses ordinary cleanup. -/
theorem entry_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : EntryEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | dispatch n path calls a sender value input static contract depth saved before cleared entered clear frame =>
    change ((EntryStep.run plan (fun p f data => (family G program plan n).dispatch f p calls data)
      path a sender value input static contract depth saved).run before).1 = _
    simp only [EntryStep.run, AM.run_bind, clear]
    apply match_refuses
    apply attempt_refuses
    exact frame_refuses _ _ frame refused

/-- Modifier arguments and selected bodies propagate refusal before ordinary frame restoration. -/
theorem modifier_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ModifierEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | body n F known b decorated locals bodyPath modsPath calls before =>
    change ((ModifierStep.run G F program ((family G program plan n).modifierCalls F known calls)
      b decorated [] locals bodyPath modsPath calls).run before).1 = _
    exact bind_refuses_first _ _ _ _ refused
  | arguments n F known b decorated m rest locals bodyPath modsPath calls before =>
    change ((ModifierStep.run G F program ((family G program plan n).modifierCalls F known calls)
      b decorated (m :: rest) locals bodyPath modsPath calls).run before).1 = _
    apply bind_refuses_first
    exact sub_refuses _ _ _ _ refused
  | selected n F known b decorated m rest locals bodyPath modsPath calls before afterArgs afterRead entered vs l1 mb found parameters saved arguments readFrame install =>
    change ((ModifierStep.run G F program ((family G program plan n).modifierCalls F known calls)
      b decorated (m :: rest) locals bodyPath modsPath calls).run before).1 = _
    simp only [ModifierStep.run, Family.modifierCalls, AM.run_bind, arguments]
    split
    · rename_i missing
      rw [found] at missing
      cases missing
    · rename_i actual foundActual
      have same : actual = mb := Option.some.inj (foundActual.symm.trans found)
      subst actual
      simp only [dif_pos parameters, AM.run_bind, readFrame, install]
      apply match_refuses
      exact attempt_refuses _ _ _ refused

private theorem preflight_refuses {E Γ α} {plan before entered} (action : AM E Γ α) receipt
    (entry : PreflightEntry plan before entered)
    (refused : (action.run entered).1 = .error (.refused receipt)) :
    ((AM.preflight plan action).run before).1 = .error (.refused receipt) := by
  cases entry with
  | plain => exact refused
  | planned points before entered checked =>
    simp only [AM.preflight, AM.run_bind, checked]
    exact refused

/-- Library refusal crosses the witnessed preflight, ABI, heap and resource-frame prefixes. -/
theorem library_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : LibraryEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | @call ps n F path calls d values rs before checked encoded marked cleared entered input saved preflight depth boundary encoding mark clear frame =>
    change ((LibraryStep.run G F n plan
      (fun p f known decl _ vals result => (family G program plan n).internal f known p calls decl vals result)
      path d values rs).run before).1 = _
    unfold LibraryStep.run
    apply preflight_refuses _ _ preflight
    simp only [depth, boundary, Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rename_i known
      simp only [libraryInput, known, ↓reduceIte, AM.run_bind] at encoding
      rcases step : (AM.lift (encodeVals F n false values.toR)).run checked with ⟨result, after⟩
      rw [step] at encoding
      cases result with
      | error why => cases encoding
      | ok raw =>
        change ((Except.ok (G.selector (sigOf E.layout d.name ps) ++ raw) : Except (Halt E) Solidity.Roadmap.Bytes), after) = (.ok input, encoded) at encoding
        obtain ⟨inputEq, stateEq⟩ := Prod.mk.inj encoding
        have inputEq := Except.ok.inj inputEq
        subst input
        subst encoded
        simp only [AM.run_bind, step, mark, clear]
        apply match_refuses
        apply attempt_refuses
        exact frame_refuses _ _ frame refused
    · rename_i known
      simp only [libraryInput, known, ↓reduceIte] at encoding
      change ((Except.ok [] : Except (Halt E) Solidity.Roadmap.Bytes), checked) = (.ok input, encoded) at encoding
      obtain ⟨inputEq, stateEq⟩ := Prod.mk.inj encoding
      have inputEq := Except.ok.inj inputEq
      subst input
      subst encoded
      simp only [AM.run_bind, mark, clear]
      apply match_refuses
      apply attempt_refuses
      exact frame_refuses _ _ frame refused

/-- Actual address children propagate after the selected transfer or debit/event prefix. -/
theorem address_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : AddressEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | «instance» n F path calls a value input static contract saved before checked looked marked entered preflight depth allowed lookup mark transfer =>
    change ((AddressStep.run G F plan ((family G program plan n).addressCalls calls)
      path a value input static).run before).1 = _
    unfold AddressStep.run
    apply preflight_refuses _ _ preflight
    simp only [depth, allowed, Bool.false_eq_true, ↓reduceIte, pure_bind,
      AM.run_bind, lookup, mark, Family.addressCalls]
    have transported : ((addressTransfer F a value >>= fun ok =>
        if !ok then pure (.revert []) else
          (family G program plan n).entry (path ++ [0]) calls a F.this value input
            (static || F.static) contract (F.depth+1) saved).run marked).1 = .error (.refused receipt) := by
      simp only [AM.run_bind, transfer, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact refused
    by_cases same : a = F.this <;> simpa only [addressTransfer, same, ↓reduceIte] using transported
  | environment n F path calls a value input static saved before checked looked marked debited entered preflight depth allowed lookup mark debit event =>
    change ((AddressStep.run G F plan ((family G program plan n).addressCalls calls)
      path a value input static).run before).1 = _
    unfold AddressStep.run
    apply preflight_refuses _ _ preflight
    simp only [depth, allowed, Bool.false_eq_true, ↓reduceIte, pure_bind,
      AM.run_bind, lookup, mark, Family.addressCalls]
    rcases debit with ⟨zero, rfl⟩ | ⟨nonzero, debit⟩
    · simp only [zero, ne_eq, not_true_eq_false, ↓reduceIte, AM.run_bind, event]
      exact match_refuses _ _ _ _ refused
    · simp only [if_pos nonzero, ↓reduceIte, AM.run_bind, debit, Bool.not_true,
        Bool.false_eq_true, event]
      exact match_refuses _ _ _ _ refused

private theorem check_refuses {E Γ} (evaluate : RExpr E Γ .bool → AM E Γ Bool)
    (site : Point E Γ) (before : State E Γ) (receipt : Refusal E)
    (refused : ((evaluate site.site.guard.expression).run before).1 = .error (.refused receipt)) :
    ((AM.check evaluate site).run before).1 = .error (.refused receipt) := by
  rcases step : (evaluate site.site.guard.expression).run before with ⟨result, after⟩
  simp only [AM.check, ExceptT.run, ExceptT.mk] at step refused ⊢
  rw [step] at refused ⊢
  change result = _ at refused
  cases refused
  rfl

/-- Item tails retain their actual successful prefix and restoration; nested guard
refusal escapes the check without replacing its receipt. -/
theorem items_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ItemsEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) : parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected <;>
    change ((ItemsStep.run G _ _ _ plan _ ((family G program plan _).itemsCalls _) _ _ _ _).run _).1 = _
  all_goals first | cases ‹ItemSequence _ _ _› | cases ‹UncheckedSequence _ _ _› | skip
  all_goals
    simp only [Config.of, point, ItemsStep.run, ItemsStep.stmt, ItemsStep.unchecked,
      Family.itemsCalls, Family.blockCalls] at *
    first
    | exact bind_refuses_first _ _ _ _ refused
    | (simp only [AM.run_bind, *]; first | exact refused | exact match_refuses _ _ _ _ refused)
    | (apply bind_refuses_first; apply sub_refuses; apply check_refuses
       exact bind_refuses_first _ _ _ _ refused)

end Solidity.Source.AssumptionV2.Traversal

namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

open Source Source.AssumptionV2 Source.AssumptionV2.Traversal

/-- An edge-only path through actual selected predecessor-fuel children.
Neither endpoint nor any intermediate configuration is assumed to refuse. -/
def SelectedPath {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (root terminal : Config E) : Prop :=
  root = terminal ∨ Relation.TransGen (AggregateEdge G program plan) root terminal

namespace SelectedPath
variable {E : Env} {G : Glob E} {program : Program G.prog}
  {plan : FailureExecution.RuntimePlan} {root middle terminal : Config E}

/-- A creation site may itself be the root. -/
theorem refl (root : Config E) : SelectedPath G program plan root root := .inl rfl

/-- One actual aggregate edge is an edge-only path. -/
theorem single (edge : AggregateEdge G program plan root terminal) :
    SelectedPath G program plan root terminal := .inr (.single edge)

/-- Compose selected children without supplying any refusal results. -/
theorem trans (first : SelectedPath G program plan root middle)
    (later : SelectedPath G program plan middle terminal) :
    SelectedPath G program plan root terminal := by
  rcases first with rfl | first
  · exact later
  rcases later with rfl | later
  · exact .inr first
  exact .inr (first.trans later)

/-- Every selected edge consumes exactly one horizon unit, including paths
whose endpoints have different local contexts and result types. -/
theorem fuel (path : SelectedPath G program plan root terminal) :
    ∃ count, count + terminal.fuel = root.fuel := by
  rcases path with rfl | path
  · exact ⟨0, Nat.zero_add _⟩
  induction path with
  | single edge =>
    have step := Reachability.CompleteEdge.fuel edge
    exact ⟨1, by omega⟩
  | tail _ edge ih =>
    obtain ⟨count, accounting⟩ := ih
    have step := Reachability.CompleteEdge.fuel edge
    exact ⟨count + 1, by omega⟩

/-- Exact fuel accounting to the supplied creation leaf, with no root-refusal
premise. This accounting alone does not establish parent refusal propagation. -/
theorem leaf_fuel (path : SelectedPath G program plan root terminal)
    {receipt : Refusal E} (leaf : Leaf G program plan terminal receipt) :
    ∃ count, count < root.fuel ∧ count + terminal.fuel = root.fuel := by
  obtain ⟨fuel, positive, _⟩ := RecursiveReceipt.leaf_exact leaf
  obtain ⟨count, accounting⟩ := path.fuel
  exact ⟨count, by omega, accounting⟩

end SelectedPath
end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

open Source Source.AssumptionV2 Source.AssumptionV2.Traversal
open RecursiveRefusal.EdgeClosure (SingleEdgeTransport)

/-- Append an edge without introducing any refusal premise. -/
private theorem path_snoc {α : Sort u} {edge : α → α → Prop}
    {n : Nat} {root middle terminal : α} (front : RecursiveRefusal.EdgeClosure.Path edge n root middle)
    (next : edge middle terminal) : RecursiveRefusal.EdgeClosure.Path edge (n + 1) root terminal := by
  induction front with
  | nil => exact .cons next (.nil terminal)
  | cons first later ih => exact .cons first (ih next)

namespace SelectedPath
variable {E : Env} {G : Glob E} {program : Program G.prog}
  {plan : FailureExecution.RuntimePlan} {root terminal : Config E}

/-- Turn the existing selected path into the generic exact-length closure input. -/
theorem toIndexed (selected : SelectedPath G program plan root terminal) :
    ∃ n, RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) n root terminal := by
  rcases selected with equal | positive
  · cases equal
    exact ⟨0, .nil root⟩
  · induction positive with
    | single edge => exact ⟨1, .cons edge (.nil _)⟩
    | tail _ edge ih =>
      obtain ⟨n, front⟩ := ih
      exact ⟨n + 1, path_snoc front edge⟩

/-- The generic closure paths use precisely the existing selected edges. -/
theorem ofIndexed {n : Nat} (path : RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) n root terminal) :
    SelectedPath G program plan root terminal := by
  induction path with
  | nil => exact refl _
  | cons edge _ ih => exact (single edge).trans ih

/-- The selected endpoints determine the indexed path's length. -/
theorem indexed_length_eq {n m : Nat}
    (first : RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) n root terminal)
    (second : RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) m root terminal) : n = m :=
  Nat.add_right_cancel (first.fuel.trans second.fuel.symm)

/-- Consume the exact selected path and leaf. The caller still owes operational
transport over each actual aggregate edge. -/
theorem refused_of_transport (transport : SingleEdgeTransport G program plan)
    (selected : SelectedPath G program plan root terminal) {receipt : Refusal E}
    (leaf : Leaf G program plan terminal receipt) :
    ∃ n, RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) n root terminal ∧
      root.Refused G program plan receipt ∧ n + terminal.fuel = root.fuel ∧ n < root.fuel ∧
      terminal.run G program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  obtain ⟨n, path⟩ := selected.toIndexed
  obtain ⟨refuses, accounting, bound, _⟩ :=
    RecursiveRefusal.EdgeClosure.exact_receipt transport path leaf
  exact ⟨n, path, refuses, accounting, bound, leaf.run_eq⟩

end SelectedPath
end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure

open Source.AssumptionV2 Source.AssumptionV2.Traversal

section
variable {E : Source.Env} {G : Source.Glob E} {program : Program G.prog}
  {plan : Source.FailureExecution.RuntimePlan} {receipt : Refusal E}
  {count : Nat} {root terminal : Config E}

/-- Forget the observed refusals, retaining every selected edge and its length. -/
theorem indexed_of_refusal_path
    (observed : RefusalPath G program plan (AggregateEdge G program plan) receipt count root terminal) :
    Path (AggregateEdge G program plan) count root terminal := by
  induction observed with
  | nil node _ => exact .nil node
  | cons _ selected _ later => exact .cons selected later

/-- Reconstruct the existing operational witness along these same edges. The
terminal run and the concrete single-edge law establish every node's refusal. -/
theorem refusal_path_of_indexed (transport : SingleEdgeTransport G program plan)
    (path : Path (AggregateEdge G program plan) count root terminal)
    (terminalRefused : terminal.Refused G program plan receipt) :
    RefusalPath G program plan (AggregateEdge G program plan) receipt count root terminal := by
  induction path with
  | nil node => exact .nil node terminalRefused
  | cons selected _ later =>
    have observed := later terminalRefused
    exact .cons (transport selected observed.root_refused) selected observed

/-- Reconcile the operational witness at the same indices without assuming a
root or intermediate result. The terminal run and transport remain explicit. -/
theorem refusal_path_iff_indexed (transport : SingleEdgeTransport G program plan) :
    RefusalPath G program plan (AggregateEdge G program plan) receipt count root terminal ↔
      Path (AggregateEdge G program plan) count root terminal ∧ terminal.Refused G program plan receipt := by
  constructor
  · intro observed
    exact ⟨indexed_of_refusal_path observed, observed.terminal_refused⟩
  · rintro ⟨path, terminalRefused⟩
    exact refusal_path_of_indexed transport path terminalRefused

end

/-- Reconcile refusal at the actual recursive observation boundary with an
edge-only path to its creation leaf, conditional on concrete aggregate transport. -/
theorem observed_refusal_iff_indexed_leaf {s : SourceProgram} {e : SourceExecution s}
    (d : LoopExhaustionReference.Recursive.Decoration s e) (horizon : Nat) (receipt : Refusal s.env)
    (transport : SingleEdgeTransport e.glob d.program e.plan) :
    (LoopExhaustionReference.Recursive.execute d horizon).1 = .error (.refused receipt) ↔
      ∃ count terminal,
        Path (AggregateEdge e.glob d.program e.plan) count
          (LoopExhaustionReference.Recursive.root d horizon) terminal ∧
        Leaf e.glob d.program e.plan terminal receipt ∧
        count < horizon ∧ count + terminal.fuel = horizon := by
  constructor
  · intro observed
    obtain ⟨count, terminal, trace, leaf, smaller, accounting⟩ :=
      RecursiveReceipt.execute_refusal_receipt d horizon receipt observed
    exact ⟨count, terminal, indexed_of_refusal_path trace, leaf, smaller, accounting⟩
  · rintro ⟨_, _, path, leaf, _, _⟩
    exact refused transport path leaf

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure

namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

open Source Source.AssumptionV2 Source.AssumptionV2.Traversal
open RecursiveRefusal.EdgeClosure

/-- Each actual aggregate edge exports the identical child refusal through its
Source evaluator. No extra transport or parent-result premise is required. -/
theorem aggregate_transport {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} : SingleEdgeTransport G program plan := by
  intro parent child receipt edge refused
  cases edge with
  | expression selected => exact ExpressionRefusal.propagates selected refused
  | pair selected => exact pair_refusal_propagates selected refused
  | args selected => exact args_refusal_propagates selected refused
  | converted selected => exact converted_refusal_propagates selected refused
  | reversed selected => exact reversed_refusal_propagates selected refused
  | location selected => exact location_refusal_propagates selected refused
  | builtin selected => exact builtin_refusal_propagates selected refused
  | pay selected => exact payment_refusal_propagates selected refused
  | statement selected => exact statement_refusal_propagates G program plan selected receipt refused
  | items selected => exact items_refusal_propagates selected refused
  | loop selected => exact loop_refusal_propagates selected refused
  | modifiers selected => exact modifier_refusal_propagates selected refused
  | internal selected => exact internal_refusal_propagates selected refused
  | library selected => exact library_refusal_propagates selected refused
  | address selected => exact address_refusal_propagates selected refused
  | entry selected => exact entry_refusal_propagates selected refused
  | environment selected => exact RecursiveRefusal.Environment.refused selected refused
  | dispatch selected => exact dispatch_refusal_propagates selected refused

/-- Derive root refusal from selected edges and the exact creating leaf alone. -/
theorem SelectedPath.refused {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {root terminal : Config E} {receipt : Refusal E}
    (selected : SelectedPath G program plan root terminal)
    (leaf : Leaf G program plan terminal receipt) : root.Refused G program plan receipt := by
  obtain ⟨_, path⟩ := selected.toIndexed
  exact RecursiveRefusal.EdgeClosure.refused aggregate_transport path leaf

/-- Actual recursive refusal is equivalent to selected edges reaching its exact
creating leaf at the original horizon, without an abstract transport premise. -/
theorem recursive_observed_refusal_iff_indexed_leaf {s : SourceProgram} {e : SourceExecution s}
    (d : LoopExhaustionReference.Recursive.Decoration s e) (horizon : Nat) (receipt : Refusal s.env) :
    (LoopExhaustionReference.Recursive.execute d horizon).1 = .error (.refused receipt) ↔
      ∃ (count : Nat) (terminal : Config s.env),
        RecursiveRefusal.EdgeClosure.Path (AggregateEdge e.glob d.program e.plan) count
          (LoopExhaustionReference.Recursive.root d horizon) terminal ∧
        Leaf e.glob d.program e.plan terminal receipt ∧
        count < horizon ∧ count + terminal.fuel = horizon :=
  observed_refusal_iff_indexed_leaf d horizon receipt aggregate_transport

/-- The selected creation leaf gives actual refusal at this horizon and the
established first-refusal observation law, without assuming any root result. -/
theorem selected_leaf_refusal_first {s : SourceProgram} {e : SourceExecution s}
    (d : LoopExhaustionReference.Recursive.Decoration s e) (horizon : Nat)
    {terminal : Config s.env} {receipt : Refusal s.env}
    (selected : SelectedPath e.glob d.program e.plan
      (LoopExhaustionReference.Recursive.root d horizon) terminal)
    (leaf : Leaf e.glob d.program e.plan terminal receipt) :
    (LoopExhaustionReference.Recursive.execute d horizon).1 = .error (.refused receipt) ∧
      ∃ first, 0 < first ∧ first ≤ horizon ∧
        (∀ k, k < first → LoopExhaustionReference.Recursive.TimedOut d k) ∧
        (∀ m, first ≤ m → LoopExhaustionReference.Recursive.execute d m =
          LoopExhaustionReference.Recursive.execute d horizon) := by
  have actual := selected.refused leaf
  exact ⟨actual, RecursiveReceipt.execute_refusal_first d horizon receipt actual⟩

/-- A noncreating recursive root leaves through its own real evaluator family.
The operational trace is derived from these same indexed edges and leaf first. -/
theorem indexed_leaf_descend {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {root terminal : Config E} {receipt : Refusal E}
    {count : Nat} (path : RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) count root terminal)
    (leaf : Leaf G program plan terminal receipt)
    (recursive : RecursiveReceipt.origin root ≠ .item ∧ RecursiveReceipt.origin root ≠ .statement) :
    ∃ child rest, count = rest + 1 ∧ AggregateEdge G program plan root child ∧
      child.fuel + 1 = root.fuel ∧ child.Refused G program plan receipt ∧
      RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) rest child terminal ∧
      (RecursiveReceipt.origin root = .loopIteration →
        LoopEdge G program plan root child ∨ StatementEdge G program plan root child) ∧
      (RecursiveReceipt.origin root = .modifier → ModifierEdge G program plan root child) ∧
      (RecursiveReceipt.origin root = .dispatchChild → DispatchEdge G program root child) ∧
      (RecursiveReceipt.origin root = .enteredCall → InternalEdge G program plan root child ∨
        LibraryEdge G program plan root child ∨ AddressEdge G program plan root child ∨
        EntryEdge G program plan root child ∨ EnvironmentEdge G program plan root child) := by
  have observed := refusal_path_of_indexed aggregate_transport path leaf.refused
  obtain ⟨child, rest, countEq, edge, fuel, refused, later⟩ :=
    RecursiveReceipt.descend observed leaf recursive
  exact ⟨child, rest, countEq, edge, fuel, refused, indexed_of_refusal_path later,
    RecursiveReceipt.recursive_edge edge⟩

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation
