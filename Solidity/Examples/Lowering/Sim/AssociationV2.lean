import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Syntax.Elab.CallFrameProducerV2

/-! Compatibility and initial-matching contract checks, frame controls and
complete producer-state erasure and ordinary coverage. Recursive coverage and caller provenance remain open. -/
namespace Solidity.Examples.Lowering.Sim.AssociationV2

/-- The proposed compatibility, initial matching and coverage obligations form
one well-typed proposition, not a claimed theorem. -/
example : Prop := Solidity.Correctness.Lowering.Sim.AssociationV2.Contract

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- The existing association enters only the preserved branch of the new one. -/
example (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)
    (h : Solidity.Correctness.Lowering.Sim.Assoc b u m) :
    Solidity.Correctness.Lowering.Sim.AssociationV2.AssocV2 b u m :=
  Solidity.Correctness.Lowering.Sim.AssociationV2.of_assoc h

/-- The additive association has the exact reviewed compatibility direction. -/
example : Solidity.Correctness.Lowering.Sim.AssociationV2.Compatibility :=
  Solidity.Correctness.Lowering.Sim.AssociationV2.compatibility

/-- Initial matching covers every source state without an additional state premise. -/
example : Solidity.Correctness.Lowering.Sim.AssociationV2.InitialMatching :=
  Solidity.Correctness.Lowering.Sim.AssociationV2.initialMatching

open Solidity.ElabCallTrace

/-- Event snapshots retain both state layers; the frame output is indexed by
its own recorded context. This is a type check, not an occurrence witness. -/
example {C : Contract} (event : FirstFrameEvent C) :
    MutableState × RecursiveFrameOutput C event.frameContext :=
  (event.afterLower, event.frameOutput)

example {C : Contract} (result : CallResult C) : SProg C := result.1

/-- Callback failures are preserved before placement. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : RecursiveFrameInput C F) (err : String) :
    runRecursiveFrame (fun _ => throw err) input = .error err := rfl

/-- The detailed runner keeps both actual final mutable states. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : RecursiveFrameInput C F) (after : ECtx × Nat) (memo : CallMemo) :
    (runRecursiveFrame
      (fun _ => do set after; modifyThe CallMemo (fun _ => memo); pure []) input).map
        (fun output => (output.afterLocals, output.afterMemo)) = .ok (after, memo) := rfl

/-- Erasure retains the produced block and counter while dropping the memo.
This is a frame-runner control, not an actual recursive-caller witness. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : RecursiveFrameInput C F) (after : ECtx × Nat) (memo : CallMemo) :
    (runRecursiveFrame
      (fun _ => do set after; modifyThe CallMemo (fun _ => memo); pure []) input).map
        RecursiveFrameOutput.erase = .ok (.cons (.block .nil) .nil, after.2) := by
  rw [runRecursiveFrame_erase]
  rfl

/-- The first checked frame propagates errors before updating caller state. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    (((Prod.fst <$> checkFirstRecursiveFrame (fun _ => throw err) input).run sc).run
      locals).run memo = .error err := by
  rw [checkFirstRecursiveFrame_erase]
  rfl

/-- The checked output keeps its frame memo, while the caller receives only the
fresh counter. This is a helper control, not a caller-occurrence witness. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo)
    (output : RecursiveFrameOutput C F)
    (h : runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output) :
    ((((checkFirstRecursiveFrame stmt input).run sc).run locals).run memo).map
      (fun result => (result.1.1.2, result.1.2, result.2)) =
        .ok (output, (locals.1, output.afterLocals.2), memo) := by
  rw [(checkFirstRecursiveFrame_eq_ok_iff stmt input sc locals memo
    (recursiveFrameThunk stmt input) output (locals.1, output.afterLocals.2) memo).mpr
      ⟨h, rfl, rfl, rfl⟩]
  rfl

/-- Complete caller computation erasure preserves errors and both final states
at every reader scope and initial state, not just the returned program. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat)
    (targets ctor resNew selfFrame : Bool) (scope : ElabScope)
    (locals : ECtx × Nat) (memo : CallMemo) :
    (((elabCallRetWithV2 C rc f args res resW targets ctor resNew selfFrame).run scope).run
      locals).run memo =
    (((elabCallRetWith C rc f args res resW targets ctor resNew selfFrame).run scope).run
      locals).run memo := by
  rw [elabCallRetWithV2_eq]

/-- The fixed binding producer has a kernel-proved ordinary success witness,
not an externally evaluated success or a supplied production premise. -/
example : ∃ s : Correctness.Lowering.Sim.AssociationV2.BindingOutput,
    Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions
      Correctness.Lowering.Total.Decode.tablesS [] {pipeline := .legacy} "C" .nil
      [("f", Correctness.Lowering.Sim.AssociationV2.emptyDeclaration)] 0 = some s :=
  Correctness.Lowering.Sim.AssociationV2.emptyBinding_exists

/-- Freshening has kernel equations on the production constants, for all names. -/
example (avoid live : List String) : freshenBlocks avoid live [] = .ok [] :=
  freshenBlocks_nil avoid live

example (live later : List String) :
    freshenStmt live later (.block []) = pure (.block []) := by
  simp only [freshenStmt_eq, freshenList_nil, pure_bind]

example (flat : Bool) (live later : List String) :
    freshenList flat live later [.revert] = pure [.revert] := by
  rw [freshenList_cons, freshenStmt_eq]
  simp [RawStmt.owns, RawStmt.declared?, freshenList_nil]

example (x y : String) (s : RawStmt) :
    s.renameName x y =
      ((Id.run (s.mapExprsM (pure ∘ RawExpr.rename [(x, y)]))).renameQInv [(x, y)]).mapBlocks
        (·.map (RawStmt.renameName x y)) := RawStmt.renameName_eq x y s

/-- Ordinary coverage includes successful production and acceptance, with no receipt premise. -/
example :
    letI : FreshNames := productionNames
    ∃ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
      (∃ d ρ ctor selfFrame Γf funs k₀,
        b.site = .callee d ρ ctor selfFrame Γf funs k₀) ∧
      Solidity.Correctness.Lowering.Sim.AssociationV2.AssocV2 b u m ∧
      Solidity.Correctness.Lowering.Sim.AssociationV2.Callee b u ∧
      Production b u ∧ Accepted u :=
  Solidity.Correctness.Lowering.Sim.AssociationV2.ordinaryCoverage

/-- A successful frame exposes its exact callback states and placement. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (stmt : List RawStmt → ElabM (SProg C)) (input : RecursiveFrameInput C F)
    (output : RecursiveFrameOutput C F) (h : runRecursiveFrame stmt input = .ok output) :
    (((stmt input.raw).run input.scope).run
      (input.locals, input.afterLowerCounter)).run {} =
      .ok ((output.elaborated, output.afterLocals), output.afterMemo) ∧
    SProg.chain input.placementNames F output.elaborated = .ok output.placed :=
  (runRecursiveFrame_eq_ok_iff stmt input output).mp h

/-- Recursion classification now reduces in the kernel on an actual self-call.
This control does not assert binding, production or caller provenance. -/
example : isRecursiveC
    { vars := [], funs := [("f", { params := [], body := [.call (.name "f") []] })] }
    "f" = true := by
  let d : FunDecl := { params := [], body := [.call (.name "f") []] }
  let c : Contract := { vars := [], funs := [("f", d)] }
  change isRecursiveC c "f" = true
  have hd : FunDecl.callees d = ["f"] := by
    simp only [FunDecl.callees, d, RawStmt.calleesList, List.flatMap_cons,
      List.flatMap_nil, RawStmt.flatMapDeep_eq, RawStmt.blocks, RawStmt.exprs,
      RawExpr.callees_eq, List.append_nil]
  have hv : FunDecl.valueCallees c d = [] := by
    unfold FunDecl.valueCallees
    rw [hd]
    simp only [c, d, List.flatMap_cons, List.flatMap_nil,
      RawStmt.flatMapDeep_eq, RawStmt.blocks, List.append_nil]
    rfl
  unfold isRecursiveC reachableC
  simp only [reachableBy, show c.funs = [("f", d)] from rfl, Semantics.lookupBy, List.length_cons, List.length_nil,
    ↓reduceIte, Option.map_some, Option.getD_some, apply_ite, hd, hv, List.append_nil]
  rw [Std.Range.forIn_eq_forIn_range']
  rfl

example {α : Type} (f : RawStmt → List α) (s : RawStmt) :
    s.flatMapDeep f = f s ++ s.blocks.flatMap (·.flatMap (RawStmt.flatMapDeep f)) :=
  RawStmt.flatMapDeep_eq f s

/-- Nested call traversal retains order and duplicate callees. -/
example : (RawExpr.call "f" [.call "g" [], .call "f" []]).callees = ["f", "g", "f"] := by
  simp only [RawExpr.callees_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append]

/-- Packaging cannot swallow a callback error or turn it into an event. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (loweringScope sc : ElabScope) (beforeLower afterLower : MutableState)
    (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    (((Prod.fst <$> checkFirstFrameEvent (fun _ => throw err) input d i j ρ
      loweringScope beforeLower afterLower).run sc).run locals).run memo = .error err := by
  rw [checkFirstFrameEvent_erase, checkFirstRecursiveFrame_erase]
  rfl

/-- The event retains frame-local output, but does not install its memo into
that of the caller. This implication assumes only the helper's actual run. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (loweringScope sc : ElabScope) (beforeLower afterLower : MutableState)
    (locals : ECtx × Nat) (memo : CallMemo)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C)
    (afterLocals : ECtx × Nat) (afterMemo : CallMemo)
    (h : (((checkFirstFrameEvent stmt input d i j ρ loweringScope beforeLower afterLower).run
      sc).run locals).run memo = .ok (((thunk, event), afterLocals), afterMemo)) :
    afterMemo = memo := by
  obtain ⟨_, _, _, hmemo, _, _⟩ := checkFirstFrameEvent_success stmt input d i j ρ
    loweringScope beforeLower afterLower sc locals memo thunk event afterLocals afterMemo h
  exact hmemo

/-- Lowering snapshots retain an actual counter/memo update, while the caller
receives that same final state. This is a helper control, not call provenance. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo nextMemo : CallMemo)
    (body : List RawStmt) :
    observeCallLowering (do
      modify fun (Γ, k) => (Γ, k + 1)
      modifyThe CallMemo fun _ => nextMemo
      pure body) sc locals memo =
      .ok (((body, sc, (locals, memo), ((locals.1, locals.2 + 1), nextMemo)),
        (locals.1, locals.2 + 1)), nextMemo) := by rfl

/-- A failing storage-frame maker remains a failure of assembly, not an event
or a successful call statement. -/
example [FreshNames] {C : Contract} (f err : String) (R : RefTy) (r : Var)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace (C := C) f [] [] .nil (.storage R r) none [] [] []
      (some (recDepth, fun _ _ => throw err)) sc locals memo = .error err := by rfl

/-- The same failure is preserved by the complete assembly erasure theorem. -/
example [FreshNames] {C : Contract} (f err : String) (R : RefTy) (r : Var)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (Prod.fst <$> assembleCallTrace (C := C) f [] [] .nil (.storage R r) none [] [] []
      (some (recDepth, fun _ _ => throw err))) sc locals memo = .error err := by
  rw [assembleCallTrace_erase]
  rfl

/-- Assembly forwards the event paired with its actual maker result. The event
itself is arbitrary here and gains no production certificate from this test. -/
example [FreshNames] {C : Contract} (f : String) (R : RefTy) (r : Var)
    (event : FirstFrameEvent C) :
    assembleCallTrace (C := C) f [] [] .nil (.storage R r) none [] [] []
      (some (recDepth, fun _ _ => pure ((fun _ => Prog.recBase), some event))) =
      pure (.of [] (.callRec f recDepth .nil (.storage R r) (fun _ => Prog.recBase)),
        some event) := by rfl

/-- A fabricated initial memo cannot be reported by a successful observation,
even when its body, final state and other snapshot fields are unconstrained. -/
example (action : ElabM (List RawStmt)) (sc observedScope : ElabScope)
    (locals afterLocals : ECtx × Nat) (memo afterMemo : CallMemo)
    (body : List RawStmt) (before after : MutableState) (wrongMemo : before.2 ≠ memo) :
    observeCallLowering action sc locals memo ≠
      .ok (((body, observedScope, before, after), afterLocals), afterMemo) := by
  intro h
  have actual := (observeCallLowering_success action sc observedScope locals afterLocals
    memo afterMemo body before after h).2.1
  exact wrongMemo (congrArg Prod.snd actual)

/-- Failed lowering remains an error after snapshots are discarded. -/
example (err : String) (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (Prod.fst <$> observeCallLowering (throw err)) sc locals memo = .error err := by
  rw [observeCallLowering_erase]
  rfl

end Solidity.Examples.Lowering.Sim.AssociationV2
