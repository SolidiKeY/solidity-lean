import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Counterexample to deriving the function marker solely from component and
Source witnesses. Contract has no identifier-validity restriction on enum keys.
The original producer obligation is left unresolved, with no added exclusion. -/
namespace Solidity.Examples.Lowering.Total.CaptureComponents.Function
open Source
open Correctness.Lowering.Total
open Decode.SuccessfulExpr.Capture

private def shadow : Contract := { vars := [], enums := [("function()", ["E"])] }
private def empty : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }

/-- `function()` has the required empty ordered component witnesses. -/
theorem components : ErasedParams shadow S [] .nil ∧ ErasedParams shadow S [] .nil :=
  ⟨.nil, .nil⟩

/-- Source accepts `function()` at each data location without a resolution premise. -/
theorem source_accepts (loc : DataLoc) :
    (Syn.fnType .nil none none .nil).ty S.env S.scope loc =
      some (.fn false [] [] none) := by rfl

/-- The function parser accepts exactly the same signature. -/
theorem signature_reads : fnParts? (fnTyStr [] [] false) = some ([], [], false) := by
  exact FunctionTypeParserLaws.fnParts?_fnTyStr false (by simp) (by simp)

/-- The unshadowed producer supplies the required marker. -/
theorem producer_accepts : elabTyW empty (.named (fnTyStr [] [] false)) =
    .ok (.uint, [("#function()", 0)]) := by
  have rows := FunctionTypeDecode.valueRows_fn
    (FunctionTypeParserLaws.fnTy?_fnTyStr [] [] false)
  change (match valueRows? (fnTyStr [] [] false) with
    | some (p, ws) => pure (Ty.prim p, ws)
    | none => do pure (← elabTy empty (.named (fnTyStr [] [] false)), [])) = _
  rw [rows]
  rfl

/-- The shadowed producer succeeds with enum metadata instead. -/
theorem producer_shadowed : elabTyW shadow (.named (fnTyStr [] [] false)) =
    .ok (.uint, enumRows) :=
  Decode.CaptureComponents.Function.enum_priority shadow _ rfl rfl

/-- Component witnesses and Source acceptance do not imply the requested marker. -/
theorem marker_refused : elabTyW shadow (.named (fnTyStr [] [] false)) ≠
    .ok (.uint, [("#" ++ fnTyStr [] [] false, 0)]) := by
  intro h
  have rows := Except.ok.inj (producer_shadowed.symm.trans h)
  have impossible : (1 : Nat) = 0 :=
    congrArg (fun x : Ty × List (String × Nat) => (x.2.headD ("", 0)).2) rows
  cases impossible

private def functionLocal : ECtx := [("x", .val .uint 256 [("#function()", 0)])]

/-- The actual capture signature witness still succeeds in the shadow contract;
it reads local metadata independently of the contract's enum table. -/
theorem capture_signature_shadowed :
    (rawFnTyOfExpr? shadow functionLocal (.name "x")).orElse
      (fun _ => fnTyOfExpr shadow functionLocal (.name "x")) =
        some (fnTyStr [] [] false) := by
  have marker := FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr [] [] false) 0 []
  change (fnRow? [("" ++ "#" ++ fnTyStr [] [] false, 0)] "").orElse _ = _
  rw [marker]
  rfl

/-- The existing capture context witness also admits the same local metadata. -/
theorem capture_context_shadowed :
    Context functionLocal [("x", .fn false [] [] none)] := by
  refine .cons "x" (.function S none none .nil .nil rfl rfl ?_) .nil
  exact FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr [] [] false) 0 []

/-- Source infers the function-valued local in that corresponding context. -/
theorem capture_source_child : ∃ d,
    Typed.infer (S.at [("x", .fn false [] [] none)]) (.ident "x") =
      some ⟨.fn false [] [] none, d⟩ :=
  infer_capture S [] "x" (.fn false [] [] none) (Syn.ident "x").nodes.length

/-- Local synthesis and value extraction accept the function's erased uint slot. -/
theorem capture_synthesis :
    synth shadow functionLocal.toNCtx (.name "x") =
      .ok (.val .uint (.simple (.local .here))) :=
  synth_scalar_cons shadow "x" .uint 256 [("#function()", 0)] []

/-- The actual width query has the function slot's expected width. -/
theorem capture_width : widthIn shadow functionLocal (.name "x") = 256 := by rfl

/-- Actual capture succeeds, preserving both function rows; the enum table
still makes canonical type elaboration return the different enum marker. -/
theorem capture_run_shadowed :
    captureExpr shadow (.name "x") { funs := [] } (functionLocal, 1) {} =
      .ok ((([.of functionLocal.toNCtx (.declLocal .uint (.fresh "se" 1)
        (some (.simple (.local .here))))], .name "se1"),
        (("se1", .val .uint 256 [("#function()", 0), ("#function()", 0)]) ::
          functionLocal, 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
    StateT.pure, StateT.lift, Except.bind, Except.pure, liftM, monadLift,
    MonadLift.monadLift]
  simp only [RawExpr.isLit, show Var.ofName "x" = .user "x" from rfl,
    Bool.false_or, Bool.false_eq_true, if_false, pure, bind, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, ElabM.lift, StateT.lift, Except.bind,
    Except.pure, capture_synthesis, TExpr.toVal?, capture_signature_shadowed]
  rfl

/-- The existing function capture bridge accepts every premise for this run.
It retains the Source function type even though canonical elaboration is shadowed. -/
theorem capture_bridge_shadowed (T : Decode.Tables) (registry : CallSpellExt.Registry) :
    Context (("se1", .val .uint 256 [("#function()", 0), ("#function()", 0)]) ::
      functionLocal) [("se1", .fn false [] [] none), ("x", .fn false [] [] none)] := by
  have outcome := (captureExpr_success shadow (.name "x") { funs := [] }
    functionLocal 1 {} _ _ 2 {} capture_run_shadowed).2.1
  have bridge := function_context_outcome shadow S [("x", .fn false [] [] none)]
    [] [] .nil .nil none none [] [] .nil .nil rfl rfl
    (T := T) (R := registry) (d := .loc rfl rfl) ⟨.name "x", rfl⟩
    capture_synthesis rfl capture_width capture_signature_shadowed
    capture_context_shadowed outcome
  rcases bridge with ⟨impossible, _⟩ | ⟨x, output, _, _, context, _, _⟩
  · cases impossible
  · have spelling : toString x = "se1" := RawExpr.name.inj output.symm
    rw [spelling] at context
    exact context

open FunctionTypeDecode (Part Parts Ann readSig)

private def table : FunctionTypeRefs.Table := [⟨.array (.named "bool"), some .calldata⟩]
private def nestedParams : Parts Ann := .cons (.located "bool[]" .calldata)
  (.cons (.fn false ⟨some .pure, true⟩ (.cons (.elem .address) .nil)
    (.cons (.elem .bool) .nil)) .nil)
private def nestedResults : Parts Ann := .cons (.elem .address) .nil
private def outer : Ann := ⟨some .view, false⟩

/-- `function(bool[] calldata, function(address) internal pure returns(bool))
external view returns(address)`: actual component routes derive the ordered
Source type, retaining location, both visibilities and both mutabilities. -/
theorem nested_source (loc : DataLoc) :
    ∃ T, (Part.fn true outer nestedParams nestedResults).typeName
        (FunctionTypeRefs.refs empty table) = some T ∧
      T.ty S.env S.scope loc = some (.fn true
        [.array .calldata .bool none, .fn false [.address false] [.bool] (some .pure)]
        [.address false] (some .view)) := by
  refine ⟨_, rfl, ?_⟩
  exact (FunctionTypeRefs.fnType_ty (C := empty) (tbl := table)
    (res := fun _ => none) (fun _ _ h => nomatch h)
    true outer nestedParams nestedResults loc rfl rfl rfl).2

/-- Reading a nested signature preserves order and its recorded location;
annotations stay erased exactly as the existing round-trip theorem specifies. -/
theorem nested_roundtrip :
    readSig (fnTyStr nestedParams.spells nestedResults.spells true) =
      some (.fn true () nestedParams.erase nestedResults.erase) :=
  FunctionTypeRoundTrip.readSig_fnTyStr true outer (by decide) (by decide)

/-- The exhaustive producer export supplies the marker for this nested control. -/
theorem nested_producer :
    elabTyW empty (.named (fnTyStr nestedParams.spells nestedResults.spells true)) =
      .ok (.uint, [("#" ++ fnTyStr nestedParams.spells nestedResults.spells true, 0)]) := by
  rw [Decode.CaptureComponents.Function.function_producer]
  rfl

#print axioms capture_bridge_shadowed
#print axioms capture_synthesis
#print axioms capture_width
#print axioms capture_run_shadowed
#print axioms capture_context_shadowed
#print axioms capture_source_child
#print axioms capture_signature_shadowed
#print axioms nested_source
#print axioms nested_roundtrip
#print axioms nested_producer

#print axioms components
#print axioms source_accepts
#print axioms signature_reads
#print axioms producer_accepts
#print axioms producer_shadowed
#print axioms marker_refused
end Solidity.Examples.Lowering.Total.CaptureComponents.Function
