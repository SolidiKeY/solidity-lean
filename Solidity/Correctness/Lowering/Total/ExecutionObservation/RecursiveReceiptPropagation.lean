import Solidity.Source.AssumptionV2.LoopTraversal
import Solidity.Source.AssumptionV2.Traversal
import Solidity.Source.AssumptionV2.ModifierTraversal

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
  cases selected with
  | legacyRight n F known path calls a b before pipeline
  | viaIRLeft n F known path calls a b before pipeline =>
    change ((ArgumentStep.pair G.pipeline ((family G program plan n).arguments F known calls)
      path a b).run before).1 = _
    simp only [ArgumentStep.pair, pipeline, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | legacyLeft n F known path calls a b before after value pipeline prior
  | viaIRRight n F known path calls a b before after value pipeline prior =>
    change ((ArgumentStep.pair G.pipeline ((family G program plan n).arguments F known calls)
      path a b).run before).1 = _
    simp only [ArgumentStep.pair, pipeline, Family.arguments, AM.run_bind, prior]
    exact match_refuses _ _ _ _ refused

/-- Ordinary arguments propagate only along the actually visited head or tail. -/
theorem args_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ArgsEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | head n F known path calls e rest before =>
    change ((ArgumentStep.args ((family G program plan n).arguments F known calls)
      path (.cons e rest)).run before).1 = _
    simp only [ArgumentStep.args, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | tail n F known path calls e rest before after value prior =>
    change ((ArgumentStep.args ((family G program plan n).arguments F known calls)
      path (.cons e rest)).run before).1 = _
    simp only [ArgumentStep.args, Family.arguments, AM.run_bind, prior]
    exact match_refuses _ _ _ _ refused

/-- Reversed arguments preserve the successful tail prefix before visiting the head. -/
theorem reversed_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ReversedEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | tail n F known path calls e rest before =>
    change ((ArgumentStep.reversed ((family G program plan n).arguments F known calls)
      path (.cons e rest)).run before).1 = _
    simp only [ArgumentStep.reversed, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | head n F known path calls e rest before after value prior =>
    change ((ArgumentStep.reversed ((family G program plan n).arguments F known calls)
      path (.cons e rest)).run before).1 = _
    simp only [ArgumentStep.reversed, Family.arguments, AM.run_bind, prior]
    exact match_refuses _ _ _ _ refused

/-- A converted tail is visited only after both expression and conversion succeed. -/
theorem converted_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ConvertedEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | head n F known path calls e compatible rest before =>
    change ((ArgumentStep.converted F n ((family G program plan n).arguments F known calls)
      path (.cons e compatible rest)).run before).1 = _
    simp only [ArgumentStep.converted, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | tail n F known path calls e compatible rest before middle after value converted prior conversion =>
    change ((ArgumentStep.converted F n ((family G program plan n).arguments F known calls)
      path (.cons e compatible rest)).run before).1 = _
    simp only [ArgumentStep.converted, Family.arguments, AM.run_bind, prior, conversion]
    exact match_refuses _ _ _ _ refused

/-- Builtins return refusal from the argument traversal selected by their actual order. -/
theorem builtin_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : BuiltinEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | reversed n F known path calls b es ty before order
  | forward n F known path calls b es ty before order =>
    change ((BuiltinStep.run G F n ((family G program plan n).arguments F known calls)
      path b es ty).run before).1 = _
    simp only [BuiltinStep.run, order, ↓reduceIte, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused

/-- Location children propagate after the exact required projection prefix. -/
theorem location_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : LocationEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | arrayBase n F known path calls a hl i hi before =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.indexArray a hl i hi)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | bytesBase n F known path calls a hl i hi before =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.indexBytes a hl i hi)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | memberBase n F known path calls a hl i field before =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.member a hl i field)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | mappingBase n F known path calls a key before =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.indexMapping a key)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments]
    exact bind_refuses_first _ _ _ _ refused
  | arrayIndex n F known path calls a hl i hi before middle after value av base projected =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.indexArray a hl i hi)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments, AM.run_bind, base, projected]
    exact match_refuses _ _ _ _ refused
  | bytesIndex n F known path calls a hl i hi before middle after value av base projected =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.indexBytes a hl i hi)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments, AM.run_bind, base, projected]
    exact match_refuses _ _ _ _ refused
  | mappingKey n F known path calls a key before middle after value storage base projected =>
    change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls)
      path (.indexMapping a key)).run before).1 = _
    simp only [ArgumentStep.location, Family.arguments, AM.run_bind, base, projected]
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

end Solidity.Source.AssumptionV2.Traversal
