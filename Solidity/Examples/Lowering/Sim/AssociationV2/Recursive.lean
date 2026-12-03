import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive

/-! Kernel-checked refusal controls for the public recursive trace bridge.
An empty function-value call fails before the opaque calldata checker or frame callback.
These controls establish no recursive Coverage or runtime/cache refinement.
-/
namespace Solidity.Examples.Lowering.Sim.AssociationV2.Recursive

open Solidity.ElabCallTrace
open Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive

local instance : FreshNames := Solidity.Goals.Shrink.Lowering.productionNames
private def C : Solidity.Contract := { vars := [], funs := [] }

/-- The actual public route refuses an empty function-value call under the exact hk. -/
private theorem empty_value_refusal (hk : Solidity.Goals.elabKernelTotal) :
    elabCallRet C callValueName [] none 256 true false false false { funs := [] } ([], 0) {} =
      .error "internal: a call through a value with no callee" := by
  rw [public_call_eq hk]
  rfl

/-- Whole-computation erasure retains the refusal, not only successful states. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    (Prod.fst <$> elabCallRetWithTraceV2 C (elabRec C ())
      callValueName [] none 256 true false false false) { funs := [] } ([], 0) {} =
        .error "internal: a call through a value with no callee" := by
  rw [public_trace_erase hk]
  exact empty_value_refusal hk

/-- No result, optional event or final state can turn the refusal into success. -/
example (hk : Solidity.Goals.elabKernelTotal) (out : CallResult C)
    (observed : Option (FirstFrameEvent C)) (final : ECtx × Nat) (memo : CallMemo) :
    elabCallRetWithTraceV2 C (elabRec C ()) callValueName [] none
      256 true false false false { funs := [] } ([], 0) {} ≠
        .ok (((out, observed), final), memo) := by
  intro h
  have success := (public_success_iff_trace hk C callValueName [] none
    256 true false false false { funs := [] } ([], 0) final {} memo out).mpr ⟨observed, h⟩
  rw [empty_value_refusal hk] at success
  cases success

/-- Actual ordinary binding supplies empty locals through its selected frame,
not through a separately assumed body-context equation. -/
example : ∃ s : Solidity.Correctness.Lowering.Sim.AssociationV2.BindingOutput,
    Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions
      Solidity.Correctness.Lowering.Total.Decode.tablesS []
      { pipeline := .legacy } "C" .nil
      [("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration)] 0 = some s ∧
      s.body.locals = [] := by
  obtain ⟨s, hs⟩ := Solidity.Correctness.Lowering.Sim.AssociationV2.emptyBinding_exists
  have hi : [("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration)][0]? =
      some ("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration) := rfl
  refine ⟨s, hs, ?_⟩
  rw [(binding_named_context hs hi).2]
  rfl

/- Executable controls only: the actual public callback record is used. The
scope-selected declaration is empty; the contract declaration classifies the
same alias as recursive. These are distinct inputs in RecursiveOrigin, but
CalleeAt additionally requires the same declaration in the contract. Thus this
split fixture cannot witness Coverage.
No compiled observation below is a kernel proof of Coverage or event presence. -/
private def recursiveC : Solidity.Contract :=
  { vars := [], funs := [("f", {
      Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration with
      body := [.call (.name "f") []] })] }
/-- The split executable fixture cannot satisfy recursive callee association. -/
example {b : Solidity.Goals.Shrink.Lowering.Body}
    {u : Solidity.Goals.Shrink.Lowering.Emitted}
    {ρ : List (String × String)} {ctor selfFrame : Bool} {Γf : ECtx}
    {funs : List (Name × FunDecl)} {k₀ : Nat} {sc : ElabScope} {rf : RecFrame}
    (hc : u.C = recursiveC)
    (hs : b.site = .recursive
      Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration
      ρ ctor selfFrame Γf funs k₀ sc rf) :
    ¬ Solidity.Correctness.Lowering.Sim.AssociationV2.CalleeAt b u "f" := by
  intro h
  have lookup := recursive_declaration hs h
  rw [hc] at lookup
  have bodies := congrArg (fun entry => entry.map FunDecl.body) lookup
  simp [recursiveC, Semantics.lookupBy,
    Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration] at bodies

private def selectedScope : ElabScope :=
  { funs := [("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration)] }
/-- Pin the selected input body; this is not a caller-success equation. -/
example : selectedScope.funs.findIdx? (fun entry => entry.1 == "f") = some 0 ∧
    (selectedScope.funs[0]?.map (fun entry => entry.2.body)) = some [] :=
  ⟨by decide, rfl⟩

private def callerMemo : CallMemo := { starts := [("caller", 11)] }

#guard match elabCallRetWithTraceV2 recursiveC (elabRec recursiveC ())
    "f" [] none 256 false false false false selectedScope ([], 7) callerMemo with
  | .ok (((out, some event), st), memo) =>
      out.1.length == 1 && event.alias == "f" && event.declaration.body.isEmpty &&
      event.loweredRaw.isEmpty && event.frameOutput.elaborated.isEmpty &&
      event.frameInput.depth == recDepth - 1 && event.frameInput.placementNames.isEmpty &&
      !event.frameInput.scope.top && event.frameInput.scope.recs.length == 1 &&
      decide (st = ([], 7)) && memo.starts == callerMemo.starts && memo.bodies.isEmpty
  | _ => false

private def priorFrame : RecFrame :=
  { name := "f", params := [], rets := [], depth := 4,
    below := ⟨recursiveC, [], fun _ => Prog.recBase⟩ }

#guard match elabCallRetWithTraceV2 recursiveC (elabRec recursiveC ())
    "f" [] none 256 false false false false
    { selectedScope with recs := [priorFrame] } ([], 7) callerMemo with
  | .ok (((out, none), st), memo) =>
      out.1.length == 1 && decide (st = ([], 7)) &&
      memo.starts == callerMemo.starts && memo.bodies.isEmpty
  | _ => false

#guard match elabCallRetCoreTraceV2 recursiveC (elabRec recursiveC ())
    "f" [] none 256 false false false false
    { selectedScope with recs := [{ priorFrame with
      below := ⟨recursiveC, [.val .bool], fun _ => Prog.recBase⟩ }] } ([], 7) callerMemo with
  | .error err => err == "internal: f's recursive frame has another context"
  | _ => false

/- Same-declaration candidate: recursion is in the modifier's unreachable tail.
These executable controls retain the modifier in both representations and do
not establish kernel caller success, event presence, or Coverage. -/
private def returnModifier : ModApp :=
  { name := "m", params := [], args := [],
    body := [.ret none, .call (.name "f") [], .hole] }
private def modifiedDeclaration : FunDecl :=
  { Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration with
    mods := [returnModifier] }
private def modifiedC : Solidity.Contract :=
  { vars := [], funs := [("f", modifiedDeclaration)] }
private def modifierParts : Source.Syn (.list (.part false)) :=
  .cons (.modifier "m" .none false none (.some (.block
    (.cons (.stmtItem (.returnStmt .none))
      (.cons (.stmtItem (.simpleStmt (.exprStmt
        (.call (.ident "f") (.positional .nil)))) )
        (.cons (.stmtItem (.simpleStmt (.exprStmt (.ident "_")))) .nil)))))) .nil

private theorem modified_callees : modifiedDeclaration.callees = ["f"] := by
  simp [FunDecl.callees, modifiedDeclaration, returnModifier,
    Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration,
    RawStmt.calleesList, RawStmt.flatMapDeep, RawStmt.exprs, RawExpr.callees]

private theorem modified_valueCallees : modifiedDeclaration.valueCallees modifiedC = [] := by
  simp [FunDecl.valueCallees, modifiedC, modifiedDeclaration, returnModifier,
    Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration,
    FunDecl.callees, RawStmt.calleesList, RawStmt.flatMapDeep, RawStmt.exprs,
    RawExpr.callees]

example : isRecursiveC modifiedC "f" = true := by
  change (reachableBy (fun d => d.callees ++ d.valueCallees modifiedC)
    [("f", modifiedDeclaration)] "f").contains "f" = true
  simp only [reachableBy, Semantics.lookupBy, List.length_cons, List.length_nil,
    ↓reduceIte, Option.map_some, Option.getD_some, apply_ite, modified_callees,
    modified_valueCallees, List.append_nil]
  rw [Std.Range.forIn_eq_forIn_range']
  rfl

#guard isRecursiveC modifiedC "f"
#guard (Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions
  Solidity.Correctness.Lowering.Total.Decode.tablesS []
  { pipeline := .legacy } "C" modifierParts modifiedC.funs 0).isSome

#guard match elabCallRetWithTraceV2 modifiedC (elabRec modifiedC ())
    "f" [] none 256 false false false false { funs := modifiedC.funs }
    ([], 7) callerMemo with
  | .ok (((out, some event), st), memo) =>
      out.1.length == 1 && event.alias == "f" &&
      event.declaration.mods.length == 1 && event.declaration.body.isEmpty &&
      event.loweredRaw.isEmpty && event.frameOutput.elaborated.isEmpty &&
      decide (st = ([], 7)) && memo.starts == callerMemo.starts && memo.bodies.isEmpty
  | _ => false

end Solidity.Examples.Lowering.Sim.AssociationV2.Recursive
