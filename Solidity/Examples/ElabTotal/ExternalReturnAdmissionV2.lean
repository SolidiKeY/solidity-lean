import Solidity.Syntax.Elab.ExternalReturnAdmissionV2
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

namespace Solidity.Examples.ElabTotal.ExternalReturnAdmissionV2

open Solidity
local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"

private def C0 : Contract := { vars := [] }

private def aggregate : Contract :=
  { vars := [], funs := [("g", { params := [], body := [], rets := [("r", .ref (.array (.prim .uint)))], retMem := true })] }

private def referenceContract (R : RefTy) : Contract :=
  { vars := [], funs := [("g", { params := [], body := [], rets := [("r", .ref R)], retMem := true })] }

/-- The production resolver's primitive gate refuses every reference family;
this includes arrays/bytes/string/struct shapes and is never admission credit. -/
theorem reference_self_refused (R : RefTy) (st : ECtx × Nat) (memo : CallMemo) :
    trySelfBody (referenceContract R) "g" (Γ := []) [] []
      { funs := (referenceContract R).funs } st memo = .ok ((none, st), memo) := by rfl

/-- `this.g()` returning uint[] cannot resolve a production self body. -/
theorem aggregate_self_refused (st : ECtx × Nat) (memo : CallMemo) :
    trySelfBody aggregate "g" (Γ := []) [] [] { funs := aggregate.funs } st memo =
      .ok ((none, st), memo) := by rfl

-- Executable public-arm refusal: checkIn contains partial machinery. This
-- control is not a kernel proof of complete statement elaboration.
private def binderRefusal : Bool := match elabStmt1 C0
    (.tryCall (.num 0) "g" [] [(.array (.named "uint"), "r")] [] [] none [] [])
    { funs := [] } ([], 0) {} with
  | .error message => message == "r: an external call returns a value"
  | .ok _ => false

#guard binderRefusal

/-- The declared uint[] type reaches the reference-return gate as a reference. -/
theorem aggregate_declared_type :
    elabDeclTy C0 (.array (.named "uint")) =
      .ok (.ref (.array (.prim .uint)), 256) := by rfl

/-- uint and uint256 share the existing typed-self numeric representation. -/
theorem uint_neighbor : selfReturnAbiCompatible "uint" "uint256" = true := by rfl

-- Executable parser controls only: narrowTy? is partial, so these are not
-- kernel proofs of narrow type reconstruction.
#guard selfReturnAbiCompatible "uint8" "uint16"
#guard !selfReturnAbiCompatible "bytes2" "bytes4"

/-- An empty-return external call lowers successfully; this is a lowering control only. -/
theorem void_lowering (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    extCallStmt (.num 0) "g" [] [] none scope st memo =
      .ok ((.tryCall (.num 0) "g" [] [] [] [.revert] none [.revert] [.revert], st), memo) := by
  change Solidity.ExternalReturnAdmissionV2.AdmitsV2
    (extCallStmt (.num 0) "g" [] [] none) scope st memo
    (.tryCall (.num 0) "g" [] [] [] [.revert] none [.revert] [.revert]) st memo
  rfl

-- Canonical raw spelling of function(uint8) external pure returns(uint8),
-- as fnTyStr reconstructs it; mutability is absent from this spelling.
-- These native Contract/ECtx inputs reproduce the public elaborator route.
-- They do not prove equivalence to imported retained Solidity probes or to
-- the consumer's abi.encode/hash observation; that replay remains required.
private def functionType : String := "function(uint8)externalreturns(uint8)"
private def echo : Contract := { vars := [], funs := [("echo", {
  params := [("x", .prim .uint)]
  rets := [("r", .prim .uint)]
  widths := [("x#" ++ functionType, 0), ("r#" ++ functionType, 0)]
  body := [.ret (some (.name "x"))]
})] }
private def functionContext : ECtx :=
  [("v", .val .uint 256 [("#" ++ functionType, 0)])]
private def echoCall : RawExpr :=
  .call callValueName [.field (.name "this") "echo", .name "v"]
private def probe (s : RawStmt) : String :=
  match elabStmtP echo s { funs := echo.funs } (functionContext, 0) {} with
  | .error message => message
  | .ok _ => "ADMITTED"

-- Recorded incompatibleABItype: ordinary direct and typed-local routes.
-- These execute the public recursive elaborator, not a demonstration emitter.
#guard probe (.eval [echoCall]) == "a self-call result has incompatible ABI type"
#guard probe (.eval [.call "keccak256" [.call "abi.encode" [echoCall]]]) ==
  "a self-call result has incompatible ABI type"
#guard probe (.decl (.named functionType) "returned" (some echoCall)) ==
  "a self-call result has incompatible ABI type"

-- Successful explicit-try neighbor; executable admission, not a kernel theorem.
#guard probe (.tryCall (.env .selfAddress) "echo" [.name "v"]
  [(.named functionType, "returned")] [] [.revert] none [.revert] [.revert]) == "ADMITTED"

/-- The source echo result has a function marker before ordinary-call recovery. -/
theorem function_marker_present :
    fnRow? [("r#" ++ functionType, 0)] "r" = some functionType := by
  have hprefix : ("r#" ++ functionType).startsWith ("r" ++ "#function(") = true :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      ("r#" ++ functionType).data ("r" ++ "#function(").data
  have hsuffix : ("r#" ++ functionType).drop ("r".length + 1) = functionType :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk
      ("r#" ++ functionType).data ("r".length + 1)
  simp only [fnRow?, List.findSome?_cons, hprefix, if_true, hsuffix]

/-- Ordinary-call type recovery loses that marker before extCallStmt receives it. -/
theorem ordinary_return_erases_function :
    declTyName [("r#" ++ functionType, 0)] "r" .uint = "uint" := by rfl


open Solidity.ExternalReturnAdmissionV2

/-- Invalid calldata remains a production refusal, before any runtime result.
This covers arbitrary declarations, flags and scope overrides, not a mock emitter. -/
theorem invalid_calldata_refused (C : Contract) (d : FunDecl) (f : String)
    (ctor probe : Bool) (funs : Option (List (String × FunDecl)))
    (σ : State C []) (n : Nat) :
    runProducedFV2 C d f ctor probe [256] funs σ n = .error "invalid calldata byte" := rfl

/-- Byte observation cannot turn the same refusal into successful empty bytes. -/
theorem invalid_calldata_not_observed (C : Contract) (d : FunDecl) (f : String)
    (ctor probe : Bool) (funs : Option (List (String × FunDecl)))
    (σ : State C []) (n : Nat) :
    observeProducedFV2 C d f ctor probe [256] funs σ n =
      .error "invalid calldata byte" := rfl

/-- Settled is only a witness condition: even a settled refused request is not admitted. -/
theorem refused_request_settled (C : Contract) (d : FunDecl) (f : String)
    (ctor probe : Bool) (funs : Option (List (String × FunDecl)))
    (σ : State C []) (n : Nat) : SettledV2 C d f ctor probe [256] funs σ n := by
  trivial


/-- The versioned production recovery keeps the marker lost by ordinary-call recovery. -/
theorem nominal_function_recovered :
    returnTypeV2 { params := [], body := [], widths := [("r#" ++ functionType, 0)] } "r" (.prim .uint) =
      .named functionType :=
  returnType_functionV2 _ _ _ _ function_marker_present

/-- Reference families retain the production fallback, without claiming its completeness. -/
theorem unmarked_reference_fallback (R : RefTy) :
    returnTypeV2 { params := [], body := [] } "r" (.ref R) = abiRawTy (.ref R) [] "r" :=
  returnType_fallbackV2 _ _ _ rfl

/-- A real callee-body failure cannot be turned into a serialized declaration. -/
theorem serializer_failure_preserved (C : Contract) (d : FunDecl) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (e : String)
    (h : runV2 (@calleeBody C Solidity.instFreshNames d [] false false (frameV2 d)) sc st memo = .error e) :
    runV2 (serializeV2 C d) sc st memo = .error e := by
  rw [serialize_runV2, h]

/-- Both direct execution and actual byte observation preserve a refused request. -/
theorem unbounded_refusal_preserved (C : Contract) (d : FunDecl) (f : String)
    (ctor probe : Bool) (funs : Option (List (String × FunDecl))) (σ : State C []) :
    runProducedRV2 C d f ctor probe [256] funs σ = .error "invalid calldata byte" ∧
    observeProducedRV2 C d f ctor probe [256] funs σ = .error "invalid calldata byte" := by
  have h := refused_request_settled C d f ctor probe funs σ 0
  constructor
  · rw [← produced_execution_transportV2 C d f ctor probe [256] funs σ 0 h]
    exact invalid_calldata_refused C d f ctor probe funs σ 0
  · rw [← produced_value_transportV2 C d f ctor probe [256] funs σ 0 h]
    exact invalid_calldata_not_observed C d f ctor probe funs σ 0

private def memoryReturns : FunDecl :=
  { params := [], body := [], rets := [("r", .ref bytesR), ("s", .prim .uint)] }
private def functionReturns : FunDecl :=
  { params := [], body := [], rets := [("r", .prim .uint), ("s", .prim .uint)],
    widths := [("r#" ++ functionType, 0)] }
private def overlappingReturns : FunDecl :=
  { functionReturns with rets := [("r", .prim .uint), ("s", .ref bytesR)] }

/-- An array-shaped reference,uint result selects the actual memory wrapper with any override. -/
theorem memory_only_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 memoryReturns "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call Tools.EntryReturn.wrapperName []))] [] (some ("g", .memory)) funs :=
  program_memoryV2 C0 memoryReturns "g" false false [] funs rfl

private theorem function_selector :
    (functionReturns.rets.any fun (n, _) => (fnRow? functionReturns.widths n).isSome) = true := by
  change ((fnRow? [("r#" ++ functionType, 0)] "r").isSome || _) = true
  rw [function_marker_present]
  rfl

/-- A function,uint result has no reference returns and selects functionTuple. -/
theorem function_only_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 functionReturns "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call Tools.EntryReturn.wrapperName []))] [] (some ("g", .functionTuple)) funs := by
  apply program_functionTupleV2 C0 functionReturns "g" false false [] funs rfl
  exact function_selector

/-- Both selectors hold for function,reference; this control records the overlap. -/
theorem overlapping_selectors :
    (overlappingReturns.rets.any fun (_, T) => T matches .ref _) = true ∧
    (overlappingReturns.rets.any fun (n, _) =>
      (fnRow? overlappingReturns.widths n).isSome) = true := by
  constructor
  · rfl
  · exact function_selector

/-- Memory wins for function,reference; the conclusion identifies the actual plan. -/
theorem overlapping_memory_precedence (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 overlappingReturns "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call Tools.EntryReturn.wrapperName []))] [] (some ("g", .memory)) funs :=
  program_memoryV2 C0 overlappingReturns "g" false false [] funs rfl

/-- Probe mode bypasses both wrappers even for overlapping return conditions. -/
theorem probe_bypasses_wrappers (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 overlappingReturns "g" false true [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))] []
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" []))] none funs := rfl

/-- Constructor mode bypasses wrappers and retains original return ordering. -/
theorem constructor_bypasses_wrappers (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 overlappingReturns "g" true false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))] []
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" [.name "__upstream_return0", .name "__upstream_return1"]))]
        none funs := rfl

/-- A prepared-function override remains refused on each selected wrapper route. -/
theorem selected_overrides_refused :
    Tools.Upstream.ABI.program C0 memoryReturns "g" false false [] (some []) =
      .error "access-time calldata guards through a typed multi-return adapter are not admitted" ∧
    Tools.Upstream.ABI.program C0 functionReturns "g" false false [] (some []) =
      .error "access-time calldata guards through a typed multi-return adapter are not admitted" ∧
    Tools.Upstream.ABI.program C0 overlappingReturns "g" false false [] (some []) =
      .error "access-time calldata guards through a typed multi-return adapter are not admitted" := by
  rw [memory_only_route, function_only_route, overlapping_memory_precedence]
  exact ⟨rfl, rfl, rfl⟩

-- Execute the same actual routes; these tests supplement the kernel laws above.
#guard [memoryReturns, functionReturns, overlappingReturns].all fun d =>
  match Tools.Upstream.ABI.program C0 d "g" false false [] (some []) with
  | .error e => e == "access-time calldata guards through a typed multi-return adapter are not admitted"
  | .ok _ => false
#guard match Tools.Upstream.ABI.program C0 overlappingReturns "g" false false [256] none with
  | .error e => e == "invalid calldata byte"
  | .ok _ => false

private def uintReturn : FunDecl :=
  { params := [], body := [], rets := [("r", .prim .uint)] }
private def bytesReturn : FunDecl :=
  { params := [], body := [], rets := [("r", .ref bytesR)], retMem := true }
private def storageReturn : FunDecl :=
  { params := [], body := [], rets := [("r", .ref (.array (.prim .uint)))], retStorage := true }
private def emptyReturn : FunDecl := { params := [], body := [] }
private def uintPairReturn : FunDecl :=
  { params := [], body := [], rets := [("r", .prim .uint), ("s", .prim .uint)] }
private def twoReferences : FunDecl :=
  { params := [], body := [], rets := [("r", .ref bytesR), ("s", .ref bytesR)] }

/-- A single uint return captures the call at its `abiRawTy` and encodes it. -/
theorem single_uint_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 uintReturn "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.decl (abiRawTy (.prim .uint) [] "r") "__upstream_return0" (some (.call "g" []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" [.name "__upstream_return0"]))] none funs := by
  rw [program_singlePrimV2 C0 uintReturn "g" [] funs "r" .uint rfl]
  rfl

/-- A single bytes memory return takes the declMemory capture, not a wrapper.
This is routing only; bytes ABI correctness remains unproved. -/
theorem single_bytes_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 bytesReturn "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.declMemory (abiRawTy (.ref bytesR) [] "r") "__upstream_return0" (some (.call "g" []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" [.name "__upstream_return0"]))] none funs := by
  rw [program_singleMemoryV2 C0 bytesReturn "g" [] funs "r" bytesR rfl rfl]
  rfl

/-- A single storage-reference return takes the declStorage capture. -/
theorem single_storage_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 storageReturn "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.declStorage (abiRawTy (.ref (.array (.prim .uint))) [] "r") "__upstream_return0"
          (some (.call "g" []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" [.name "__upstream_return0"]))] none funs := by
  rw [program_singleStorageV2 C0 storageReturn "g" [] funs "r" _ rfl rfl]
  rfl

/-- An empty return is a bare call statement with an empty encoding. -/
theorem empty_return_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 emptyReturn "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.call (.name "g") []]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" []))] none funs := by
  rw [program_noReturnsV2 C0 emptyReturn "g" [] funs rfl]
  rfl

/-- A (uint,uint) return without function rows is one tuple declaration in
declaration order; neither wrapper is selected. -/
theorem uint_pair_route (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 uintPairReturn "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.tupleDecl [some (abiRawTy (.prim .uint) [] "r", "__upstream_return0"),
          some (abiRawTy (.prim .uint) [] "s", "__upstream_return1")] (.call "g" [])]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call "abi.encode" [.name "__upstream_return0", .name "__upstream_return1"]))]
        none funs := by
  rw [program_primTupleV2 C0 uintPairReturn "g" [] funs (by decide) rfl rfl]
  rfl

/-- Two reference returns outside probe/constructor mode select the memory
wrapper, so the typed-return-adapter refusal is never reached. -/
theorem two_references_avoid_adapter (funs : Option (List (String × FunDecl))) :
    Tools.Upstream.ABI.program C0 twoReferences "g" false false [] funs =
      Tools.Upstream.entryProgParts C0
        [.declMemory (.named "bytes") "__upstream_data" (some (.bytesLit []))]
        [.declMemory (.named "bytes") "__upstream_output"
          (some (.call Tools.EntryReturn.wrapperName []))] [] (some ("g", .memory)) funs :=
  program_adapterAvoidedV2 C0 twoReferences "g" [] funs (by decide) rfl

-- Executed for this declaration only: the actual producer does not report the adapter refusal.
#guard [none, some []].all fun funs =>
  match Tools.Upstream.ABI.program C0 twoReferences "g" false false [] funs with
  | .error e => e != "multiple reference returns need a typed return adapter"
  | .ok _ => true

end Solidity.Examples.ElabTotal.ExternalReturnAdmissionV2
