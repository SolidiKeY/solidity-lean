import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive

/-! Kernel-checked refusal controls for the public recursive trace bridge.
An empty function-value call fails before the calldata checker or frame callback.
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

/-- The published core erasure preserves the actual refusal, with arbitrary callback. -/
example (rc : ElabRec C) :
    (Prod.fst <$> elabCallRetCoreTraceV2 C rc callValueName [] none
      256 true false false false) { funs := [] } ([], 0) {} =
        .error "internal: a call through a value with no callee" := by
  rw [elabCallRetCoreTraceV2_erase]
  rfl

/-- The core success equivalence excludes every result and complete final state. -/
example (rc : ElabRec C) (out : CallResult C) (event : Option (FirstFrameEvent C))
    (final : ECtx × Nat) (memo : CallMemo) :
    elabCallRetCoreTraceV2 C rc callValueName [] none 256 true false false false
      { funs := [] } ([], 0) {} ≠ .ok (((out, event), final), memo) := by
  intro h
  have success := (elabCallRetCore_eq_ok_iff_traceV2 C rc callValueName [] none
    256 true false false false { funs := [] } ([], 0) final {} memo out).mpr ⟨event, h⟩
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

open Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive.Candidate

/-- The same-declaration candidate has kernel-proved recursive classification. -/
example : isRecursiveC modifiedC "f" = true := classified

/-- Actual same-declaration binding fixes the initial Source local context. -/
example : ∃ s : Solidity.Correctness.Lowering.Sim.AssociationV2.BindingOutput,
    Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions
      Solidity.Correctness.Lowering.Total.Decode.tablesS []
      { pipeline := .legacy } "C" modifierParts modifiedC.funs 0 = some s ∧
      s.body.locals = [] := by
  obtain ⟨s, hs⟩ := binding_exists
  refine ⟨s, hs, ?_⟩
  rw [(binding_named_context hs
    (selection { funs := modifiedC.funs }).2.1).2]
  rfl

/-- Source Reads retains the caller snapshot and links the actual binding environment. -/
example (before : Solidity.Correctness.Lowering.Checker.Snapshot) :
    ∃ (s : Solidity.Correctness.Lowering.Sim.AssociationV2.BindingOutput)
      (b : Solidity.Goals.Shrink.Lowering.Body),
      Solidity.Correctness.Lowering.Sim.Reads b
        (Solidity.Correctness.Lowering.Sim.AssociationV2.program s) ∧
      b.input.before = before ∧
      (Solidity.Correctness.Lowering.Sim.AssociationV2.program s).env = b.E := by
  obtain ⟨s, b, _, _, _, _, _, hb, _, hr⟩ := bound_body_exists [] false false []
    modifiedC.funs 7 { funs := modifiedC.funs } { funs := modifiedC.funs } before
    { name := "f", params := [], rets := [], depth := recDepth - 1,
      below := ⟨modifiedC, [], fun _ => Prog.recBase⟩ }
  exact ⟨s, b, hr, hb, hr.env⟩

/- The guards below are executable observations. Binding existence is proved
separately; caller success, association and Coverage remain open. -/
#guard isRecursiveC modifiedC "f"
#guard match Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions
    Solidity.Correctness.Lowering.Total.Decode.tablesS []
    { pipeline := .legacy } "C" modifierParts modifiedC.funs 0 with
  | some s => s.body.mods.length == 1
  | none => false

#guard match elabCallRetWithTraceV2 modifiedC (elabRec modifiedC ())
    "f" [] none 256 false false false false { funs := modifiedC.funs }
    ([], 7) callerMemo with
  | .ok (((out, some event), st), memo) =>
      out.1.length == 1 && event.alias == "f" &&
      event.declaration.mods.length == 1 && event.declaration.body.isEmpty &&
      event.loweredRaw.isEmpty && event.frameOutput.elaborated.isEmpty &&
      decide (st = ([], 7)) && memo.starts == callerMemo.starts && memo.bodies.isEmpty
  | _ => false

/-- A nonzero child counter replaces a different caller counter, while an
arbitrary caller memo and locals survive. This is a helper-level kernel control. -/
example (hk : Solidity.Goals.elabKernelTotal) (outer sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) :
    let input := emptyChildInput modifiedC "f" outer modifiedC.funs true 3 7
    checkFirstRecursiveFrame (elabRec modifiedC ()).elabStmtsP input sc (locals, 11) memo =
      .ok (((recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input,
        ⟨[], ([], 7), {}, ⟨[], Prog.nil⟩⟩), (locals, 7)), memo) :=
  empty_child_checked hk modifiedC "f" outer sc modifiedC.funs true 3 7 (locals, 11) memo

/-- The production checker export retains every environment parameter. -/
example (funs : List (String × FunDecl)) (fuel : Nat)
    (rets : List String) (fnValues : List (String × String)) :
    calldataCheck funs fuel [] rets [] fnValues = .ok () :=
  calldataCheck_empty_body funs fuel rets fnValues

/-- The modifier's leading return is detected by the production traversal. -/
example : RawStmt.hasReturn (.ret none) = true := RawStmt.hasReturn_ret_none

/- Executable refusal control: no read-only names does not bypass the earlier
slice refusal. This is a finite observation, not a general refusal theorem. -/
#guard match calldataCheck [] 8 [] []
    [.ret (some (.call sliceRefusedName []))] with
  | .error err => err == "a calldata slice"
  | .ok _ => false

/- Finite checker controls distinguish fuel exhaustion from a checked child
write. They do not prove caller reachability or general algorithm equivalence. -/
private def memoryCallee : FunDecl :=
  { params := [("p", .ref (.array (.prim .uint)))],
    paramLocs := [("p", .memory)], body := [] }
private def memoryCall : List RawStmt := [.call (.name "readOnly") [.name "xs"]]
private def memoryRefusal : String :=
  "readOnly: calldata passed to a `memory` parameter it writes: solc copies it, " ++
    "the model would share it"

#guard match calldataCheck [("readOnly", memoryCallee)] 0 ["xs"] [] memoryCall with
  | .error err => err == memoryRefusal
  | .ok _ => false
#guard (calldataCheck [("readOnly", memoryCallee)] 1 ["xs"] [] memoryCall).isOk
#guard match calldataCheck [("readOnly", { memoryCallee with
    body := [.assign (.index (.name "p") (.num 0)) (.num 1)] })]
    1 ["xs"] [] memoryCall with
  | .error err => err == memoryRefusal
  | .ok _ => false

/-- The selected declaration remains syntactically recursive even though its
leading modifier return removes the tail during actual lowering. -/
example : modifiedDeclaration.callees = ["f"] ∧
    calleeBody modifiedC modifiedDeclaration [] false false [] = pure [] :=
  ⟨modified_callees, candidate_lowered⟩

/-- Lowering retains an arbitrary caller context and memo at a nonzero counter. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    observeCallLowering
      (calleeBody modifiedC modifiedDeclaration [] false false []) sc (locals, 11) memo =
      .ok ((([], sc, ((locals, 11), memo), ((locals, 11), memo)), (locals, 11)), memo) :=
  candidate_observed sc (locals, 11) memo

/-- No-return preparation succeeds in an arbitrary caller context without
changing the nonzero counter or memo. -/
example (Γ : NCtx) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    Solidity.Correctness.Lowering.Sim.AssociationV2.Occurrence.prepare
      (C := modifiedC) "f" Γ .none none [] [] [] sc (locals, 11) memo =
      .ok ((⟨[], Γ.ctx, .none, []⟩, (locals, 11)), memo) :=
  candidate_prepared Γ sc (locals, 11) memo

/-- The actual canonical maker emits an event and preserves the caller layers.
This control still makes no public-caller reachability claim. -/
example (hk : Solidity.Goals.elabKernelTotal) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) :
    let input := emptyChildInput modifiedC "f" sc modifiedC.funs false 11 11
    ∃ event, checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP input
        modifiedDeclaration 0 0 [] sc ((locals, 11), memo) ((locals, 11), memo)
        sc (locals, 11) memo =
      .ok (((recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input, event),
        (locals, 11)), memo) := by
  obtain ⟨event, success, _⟩ := candidate_checked_event hk sc (locals, 11) memo
  exact ⟨event, success⟩

/-- The nonzero-state maker certificate ties the checked thunk to the actual
lowering snapshots, without assuming any maker or callback success. -/
example (hk : Solidity.Goals.elabKernelTotal) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) :
    let input := emptyChildInput modifiedC "f" sc modifiedC.funs false 11 11
    ∃ event,
      Solidity.Correctness.Lowering.Sim.AssociationV2.Provenance.CheckedFrameThunk
        (elabRec modifiedC ()).elabStmtsP []
        (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input) event ∧
      event.loweringScope = sc ∧ event.frameInput.outer = sc ∧
      event.frameInput.afterLowerCounter = event.afterLower.1.2 := by
  obtain ⟨event, _, checked, scope, outer, counter, _⟩ :=
    candidate_checked_provenance hk sc (locals, 11) memo
  exact ⟨event, checked, scope, outer.trans scope, counter⟩

/-- Public constructor success cannot gain a fresh recursive event when lifted
through the provenance equivalence. All caller states and flags remain arbitrary. -/
example (hk : Solidity.Goals.elabKernelTotal) (contract : Solidity.Contract)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (targets fresh self : Bool) (sc : ElabScope)
    (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo) (out : CallResult contract)
    (h : elabCallRet contract f args res w targets true fresh self sc st memo =
      .ok ((out, finalSt), finalMemo)) :
    elabCallRetWithTraceV2 contract (elabRec contract ())
      f args res w targets true fresh self sc st memo =
        .ok (((out, none), finalSt), finalMemo) := by
  obtain ⟨observed, traced, certified⟩ :=
    (public_success_iff_provenance hk contract f args res w targets true fresh self
      sc st finalSt memo finalMemo out).mp h
  cases observed with
  | none => exact traced
  | some event => cases (certified event rfl).2.2.1

end Solidity.Examples.Lowering.Sim.AssociationV2.Recursive
