import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.AssumptionV2.Provenance

namespace Solidity.Correctness.Lowering.Total.AnnotationInputProposal

open Source.AssumptionV2 in
/-- The actual closed recursive prefix step, before any refusal projection.
The receipt retains its typed continuation, runtime metadata and both states. -/
theorem recursive_guardPrefix_step {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat) (calls : List Source.Decl) :
    ((family G (Program.legacy G.prog) plan (n + 1)).items F known path calls nps ph
      (recursiveGuardPrefix (entry :: guards) rest) locals).run state =
    match (LoopExhaustionReference.guardRun G F n entry.2 plan known).run (locals, state.2) with
    | (.error why, after) => (.error (.source why), (state.1, after.2))
    | (.ok false, after) =>
      (.error (.refused ⟨Γ, Traversal.point G plan F known nps ph path calls
        (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state.2), after⟩),
        (state.1, after.2))
    | (.ok true, after) =>
      ((family G (Program.legacy G.prog) plan n).items F known (path ++ [1]) calls nps ph
        (recursiveGuardPrefix guards rest) after.1).run (state.1, after.2) := by
  simp only [recursiveGuardPrefix, List.foldr_cons, family, Family.successor,
    ItemsStep.run, Family.itemsCalls, AM.run_bind]
  dsimp only [AM.sub, AM.check, ExceptT.run, ExceptT.mk, Site.guard]
  simp only [recursive_guard_legacy]
  dsimp only [AM.lift, ExceptT.mk, AM.inject, ExceptT.run]
  rcases LoopExhaustionReference.guardRun G F n entry.2 plan known (locals, state.2) with
    ⟨result, next, after⟩
  cases result with
  | error why => rfl
  | ok accepted => cases accepted <;> rfl

open Source.AssumptionV2 in
/-- Actual false-guard evaluation supplies the producer's typed creation leaf,
not merely a correspondence assumption about a returned refusal. -/
theorem recursive_guardPrefix_leaf {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat) (calls : List Source.Decl)
    (after : Source.EMState E Γ)
    (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
      (locals, state.2) = (.ok false, after)) :
    Traversal.Leaf G (Program.legacy G.prog) plan
      (Traversal.Config.of (n + 1) (.items F known path calls nps ph
        (recursiveGuardPrefix (entry :: guards) rest) locals) state)
      ⟨Γ, Traversal.point G plan F known nps ph path calls
        (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state.2), after⟩ := by
  apply Traversal.Leaf.items
  rw [recursive_guard_legacy]
  exact congrArg AM.inject evaluated

open Source.AssumptionV2 in
/-- Exact receipt linkage along the shared guard prefix. Each accepted step
records actual evaluation; the leaf retains the typed remaining annotation,
full metadata and both local/global states. The two paths advance differently. -/
inductive PrefixReceiptLink {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (rest : Source.RItems E R M k Γ Δ) (calls : List Source.Decl) :
    Nat → List (String × Source.RExpr E Γ .bool) → Source.Locals E.layout Γ → Source.St E →
      List Nat → List Nat → LoopExhaustionReference.Refusal E → Refusal E → Prop where
  | here (n entry guards locals state after recursivePath segmentPath)
      (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state) = (.ok false, after)) :
      PrefixReceiptLink G F nps ph plan known rest calls (n + 1) (entry :: guards)
        locals state recursivePath segmentPath
        ⟨Γ, ⟨segmentPath, entry.1⟩, entry.2, G, F, n, plan, known, (locals, state), after, evaluated⟩
        ⟨Γ, Traversal.point G plan F known nps ph recursivePath calls
          (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state), after⟩
  | next {n entry guards locals state after recursivePath segmentPath segment recursive}
      (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state) = (.ok true, after))
      (tail : PrefixReceiptLink G F nps ph plan known rest calls n guards after.1 after.2
        (recursivePath ++ [1]) (segmentPath ++ [0]) segment recursive) :
      PrefixReceiptLink G F nps ph plan known rest calls (n + 1) (entry :: guards)
        locals state recursivePath segmentPath segment recursive

open Source.AssumptionV2 in
/-- Every actual segment-prefix refusal has an exact recursive refusal with the
same complete outer state and a typed, stateful receipt linkage. No matching
hypothesis is assumed, and arbitrary retained continuations are allowed. -/
theorem guardPrefix_refusal_link {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (recursivePath segmentPath : List Nat)
    (calls : List Source.Decl) (segment : LoopExhaustionReference.Refusal E) (after)
    (refused : LoopExhaustionReference.run G F n nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy rest)) locals state plan known segmentPath =
        (.error (.refused segment), after)) :
    ∃ recursive, ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
      (recursiveGuardPrefix guards rest) locals).run state = (.error (.refused recursive), after) ∧
      PrefixReceiptLink G F nps ph plan known rest calls n guards locals state.2
        recursivePath segmentPath segment recursive := by
  induction guards generalizing n locals state recursivePath segmentPath with
  | nil =>
    cases legacy : (Source.execItems G F n nps (ph.map Continuation.erase) rest locals plan known).run state with
    | mk outcome finalState =>
      cases outcome <;> simp only [guardPrefix, List.foldr_nil, LoopExhaustionReference.run,
        legacy, LoopExhaustionReference.inject, LoopExhaustionReference.liftResult] at refused <;> cases refused
  | cons entry guards ih =>
    cases n with
    | zero => cases refused
    | succ n =>
      change LoopExhaustionReference.run G F (n + 1) nps (ph.map Continuation.erase)
        (.assume entry.1 entry.2 (guardPrefix guards (.legacy rest))) locals state plan known segmentPath = _ at refused
      cases evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state.2) with
      | mk outcome next =>
        cases outcome with
        | error why =>
          rw [LoopExhaustionReference.assume_failure G F n nps _ _ _ _ _ _ _ _ _ why next evaluated] at refused
          cases refused
        | ok accepted =>
          cases accepted with
          | false =>
            rw [LoopExhaustionReference.assume_false G F n nps _ _ _ _ _ _ _ _ _ next evaluated] at refused
            cases refused
            refine ⟨_, ?_, PrefixReceiptLink.here n entry guards locals state.2 next recursivePath segmentPath evaluated⟩
            rw [recursive_guardPrefix_step, evaluated]
          | true =>
            rw [LoopExhaustionReference.assume_true G F n nps _ _ _ _ _ _ _ _ _ next evaluated] at refused
            obtain ⟨recursive, execution, linked⟩ := ih n next.1 (state.1, next.2)
              (recursivePath ++ [1]) (segmentPath ++ [0]) refused
            refine ⟨recursive, ?_, PrefixReceiptLink.next evaluated linked⟩
            rw [recursive_guardPrefix_step, evaluated]
            exact execution

end Solidity.Correctness.Lowering.Total.AnnotationInputProposal
