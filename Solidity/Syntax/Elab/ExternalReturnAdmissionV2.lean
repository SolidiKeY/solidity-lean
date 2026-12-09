import Solidity.Tools.Upstream

/-!
# External return admission V2: limited transport contract

This post-producer boundary supplies provenance and execution-witness helpers
under the reviewed direct-program route. It is not a replacement frontend
or an all-input admission proof. No production entry calls this module.
The source-return-to-ABI semantic relation remains unfinished; these helpers
must not be treated as its proof or as either PassCorrect direction.

## Exact observation interface

`runV2 {α : Type} (action : ElabM α) (scope : ElabScope)
  (state : ECtx × Nat) (memo : CallMemo) :
  Except String ((α × (ECtx × Nat)) × CallMemo)` observes the entire run.
`AdmitsV2 action scope state memo output state' memo' : Prop` means that
this actual run succeeds with those outputs. In particular, `.ok none` from
a refused self-body lookup is only helper success, never return admission.
It is not a premise sufficient
for semantic transport, nor a decision procedure accepting unsupported input.
Errors retain their exact diagnostic; no context/counter/memo is invented on
failure. The reader includes callee visibility, inlined intervals, source names,
overflow/unchecked modes, self-frame/value, retained failure bytes and recursion.
The state retains LocalTy width/shape/function tags, not only erased Ctx types.
The memo retains both starting indices and erased checked bodies.
The production serializer fixes the default instFreshNames; its calleeBody
equation uses that same instance, not a caller-local naming override.

## Helper signatures and remaining semantic obligations

This module imports Stmt and is currently a post-producer observation boundary.
Stmt/Arms cannot adopt helpers from it without an import cycle. Any lower-layer
extraction or producer refactor belongs to the existing owner/integration route;
no such refactor is authorized by this new-file lease.

* `returnTypeV2 (d : FunDecl) (n : String) (T : Ty) : RawTy` must use the
  existing `Tools.EntryReturn.returnType`: prefer `fnRow? d.widths n`, otherwise
  `abiRawTy T d.widths n`. Required laws preserve the exact function signature
  and each aggregate's recursive source shape; primitive erasure is insufficient.
  `abiRawTy` is partial and maps unsupported mapping types to uint: its kernel
  equation/production connection and the existing map-free admission conditions
  must be justified, not assumed or broadened by this alias.
* `serializeV2 (C : Contract) (d : FunDecl) : ElabM FunDecl` must reuse
  `Tools.EntryReturn.serialize` and its actual `calleeBody` result, preserving
  the complete runV2 result including context, counter and memo. No substitute
  emitter and no assumed equality of emitted programs is permitted. Its
  availability does not establish that its result is accepted or executable.
* Existing `Solidity.EntryReturn` laws include `call_returns`,
  `call_serializes`, argument/body failure, capture identity, caller preservation
  and heap-extension laws. The reviewed route selects a direct relation to the actual
  produced typed program; it does not require a source/encoder decomposition.
  The helpers below transport non-divergent bounded witnesses to that program's
  unbounded run and actual byte reads. Relating source return values to those
  bytes, authenticating declaration/scope/flags against the source entry, ABI
  correctness and public-entry reachability remain separate obligations.
  Both forward and backward PassCorrect obligations remain unfinished.

## Exact production equations

The specification `frameV2 (d : FunDecl) : ECtx` is precisely serialize's reversed
parameter/return frame: primitive locals use the declaration's width and
shapeUnder rows, reference locals use LocalTy.mem with those rows.
`assembledV2 (d : FunDecl) (original : List RawStmt) : FunDecl` is precisely
serialize's record update: sourceDecl none, one bytes result named resultName,
retMem true, retStorage false, no modifiers, empty spec, the two result byte
rows prepended to d.widths, and return declarations ++ original ++ the return
of abi.encode of all original return names in declaration order. It retains
all other fields of d. These specifications are connected to the existing producer by
serialize_runV2; serializeV2 itself invokes production unchanged.

```lean
theorem serialize_runV2 (C : Contract) (d : FunDecl)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    runV2 (Tools.EntryReturn.serialize C d) sc st memo =
      match runV2 (calleeBody C d [] false false (frameV2 d)) sc st memo with
      | .error e => .error e
      | .ok ((original, st'), memo') =>
          .ok ((assembledV2 d original, st'), memo')

theorem returnType_functionV2 (d : FunDecl) (n : String)
    (T : Ty) (signature : String) (h : fnRow? d.widths n = some signature) :
    Tools.EntryReturn.returnType d n T = .named signature

theorem returnType_fallbackV2 (d : FunDecl) (n : String)
    (T : Ty) (h : fnRow? d.widths n = none) :
    Tools.EntryReturn.returnType d n T = abiRawTy T d.widths n
```

The equation below is proved from the production body, with no emitted-output
agreement premise. The fallback is not a recursive aggregate reconstruction
law. The reviewed route selects a direct relation to the actual produced typed program,
without a source/encoder decomposition interface. Reviewer-specified transport
must bind the successful result of Tools.Upstream.ABI.program to execution of
that same intrinsically typed program, retaining the complete state, heap
extension and failures. Source-to-ABI value correctness and both forward and
backward PassCorrect obligations remain separate, unfinished proof obligations;
no emitted-output equality premise or refusal-as-admission is permitted.
All required aggregate/function inputs, direct and typed-local echo probes,
native checks and existing budgets remain required. Public producer integration
and any owner-reviewed lower-layer split remain outside this module's scope.

## Current public connections and unfinished integration

`elabStmtP`/`elabStmt1` tie the actual recursive callbacks to the arms.
`extCallStmt` emits `RawStmt.tryCall`; `extDispatchWith` and `callValueWith`
reach it. `trySelfBody` calls `trySelfBodyWith` with `panicProducerRec`.
The latter rejects nonprimitive declared returns before calling `elabCallRet`.
`elabStmt1With`'s tryCall arm first rejects non-value arguments, then rejects
nonprimitive return binders. It constructs primitive Binders, resolves a self
body, applies `selfReturnAbiCompatible`, and restores branch context while
retaining fresh counters. `elabCallRetWith` enters/leaves CallMemo;
`inlinedBody` checks/stores the actual body and final counter. Context's
`SProg.chain` joins named output to the intrinsic program.

Required producer integration includes Stmt.callValueWith, Stmt.trySelfBodyWith
and Arms.elabStmt1With. callValueWith rejects reference returns before
extCallStmt and reconstructs primitive returns with declTyName, omitting fnRow?.
The latter is the concrete ordinary-call function-signature loss site. Work includes
argument capture, reference-capable return representation, decoding,
continuation contexts, failures, heap/caller transport and memo correctness.
Function-return recovery through ordinary expressions must retain fnRow? tags
at callValueWith and the requested type reconstruction in Arms. Lower.extCallStmt
already preserves supplied return strings as RawTy.named; no change to it is
yet justified. Exact
producer changes require review, and are outside this module's write scope.

The ABI consumer's Tools.Upstream.ABI.program selects EntryReturn.scope .memory
for multiple returns containing references and .functionTuple for function tuples.
Tools.Upstream.entryProgParts freshens, obtains that scope, invokes the actual
hoist/elabStmtsP callbacks with retained source failure data, and SProg.chain.
EntryReturn.admitted only accepts primitive/bytes/string mixes without function
markers; functionTupleAdmitted permits one external-void result and no function
inputs. Both selectors and admission predicates are existing producer interfaces;
new transport helpers cannot make the public consumer select a broader path.
Their changes, if needed by the approved design, also require producer review in
Tools/EntryReturn.lean and Tools/Upstream.lean, outside this lease.

Primitive resolved-self returns have an existing path, with width checks and
source ABI compatibility. World narrow returns require a resolved self frame.
Internal memory returns and the bounded Tools.EntryReturn bridges are helpers,
not external aggregate admission. Required aggregate families remain bytes,
string, fixed/dynamic arrays, bytes arrays, structs with dynamic fields, nested
arrays and struct arrays, including their required tuples and width variants.
Both ordinary direct and typed-local echo(function(uint8) external pure
returns(uint8)) probes remain required, alongside the explicit-try neighbor.
The recorded incompatibleABItype refusal is not successful admission.
The differentialAgreement goal and pin remain Unstated. Native ABI campaign,
compiler/assembled-byte/external-EVM checks are independent of these Lean laws.
-/

namespace Solidity.ExternalReturnAdmissionV2

open Semantics

/-- Observe the unchanged production action, including all threaded state. -/
def runV2 {α : Type} (action : ElabM α) (scope : ElabScope)
    (state : ECtx × Nat) (memo : CallMemo) :
    Except String ((α × (ECtx × Nat)) × CallMemo) :=
  action scope state memo

/-- Actual successful elaboration, not a claim that every required input admits. -/
def AdmitsV2 {α : Type} (action : ElabM α) (scope : ElabScope)
    (state : ECtx × Nat) (memo : CallMemo) (output : α)
    (state' : ECtx × Nat) (memo' : CallMemo) : Prop :=
  runV2 action scope state memo = .ok ((output, state'), memo')


/-- Use the production return-type recovery, including nominal function tags. -/
def returnTypeV2 (d : FunDecl) (n : String) (T : Ty) : RawTy :=
  Tools.EntryReturn.returnType d n T

theorem returnType_functionV2 (d : FunDecl) (n : String) (T : Ty)
    (signature : String) (h : fnRow? d.widths n = some signature) :
    returnTypeV2 d n T = .named signature :=
  Tools.EntryReturn.returnType_function d n T signature h

/-- This preserves the existing fallback, not an aggregate reconstruction proof. -/
theorem returnType_fallbackV2 (d : FunDecl) (n : String) (T : Ty)
    (h : fnRow? d.widths n = none) :
    returnTypeV2 d n T = abiRawTy T d.widths n := by
  simp only [returnTypeV2, Tools.EntryReturn.returnType, h]

/-- Specification of the exact frame used by the existing serializer. -/
def frameV2 (d : FunDecl) : ECtx :=
  ((d.params ++ d.rets).map fun (n, T) =>
    (n, match T with
      | .prim p => LocalTy.val p ((lookupBy n d.widths).getD 256) (shapeUnder d.widths n)
      | .ref R => LocalTy.mem R (shapeUnder d.widths n))).reverse

/-- A specification of production's record update, not an alternate emitter. -/
def assembledV2 (d : FunDecl) (original : List RawStmt) : FunDecl :=
  { d with
    sourceDecl := none, rets := [(Tools.EntryReturn.resultName, .ref bytesR)],
    retMem := true, retStorage := false, mods := [], spec := {},
    widths := [(Tools.EntryReturn.resultName ++ "[]", 8),
      (Tools.EntryReturn.resultName ++ "[]#bytes", 1)] ++ d.widths,
    body := (d.rets.map fun (n, T) => match T with
      | .prim _ => RawStmt.decl (returnTypeV2 d n T) n none
      | .ref _ => RawStmt.declMemory (returnTypeV2 d n T) n none) ++ original ++
      [.ret (some (.call "abi.encode" (d.rets.map fun (n, _) => .name n)))] }

/-- Invoke the existing production serializer, without widening its callers. -/
def serializeV2 (C : Contract) (d : FunDecl) : ElabM FunDecl :=
  Tools.EntryReturn.serialize C d

/-- Derived from production's body; no agreement of emitted programs is assumed. -/
theorem serialize_runV2 (C : Contract) (d : FunDecl) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    runV2 (serializeV2 C d) sc st memo =
      match runV2 (calleeBody C d [] false false (frameV2 d)) sc st memo with
      | .error e => .error e
      | .ok ((original, st'), memo') => .ok ((assembledV2 d original, st'), memo') := by
  unfold runV2 serializeV2 Tools.EntryReturn.serialize
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure]
  change (calleeBody C d [] false false (frameV2 d) sc st memo).bind
    (fun ((original, st'), memo') => .ok ((assembledV2 d original, st'), memo')) = _
  cases calleeBody C d [] false false (frameV2 d) sc st memo <;> rfl

-- Reference production's private helpers, as in LocatedFrameLaws; no decoder copy.
local macro "abiTypeExprV2" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Tools.Upstream `Solidity.Tools.Upstream.ABI.typeExpr)
local macro "abiDataNameV2" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Tools.Upstream `Solidity.Tools.Upstream.ABI.dataName)
local macro "abiOutputNameV2" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Tools.Upstream `Solidity.Tools.Upstream.ABI.outputName)
local macro "abiArgNameV2" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Tools.Upstream `Solidity.Tools.Upstream.ABI.argName)
local macro "abiRetNameV2" : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Tools.Upstream `Solidity.Tools.Upstream.ABI.retName)

/-- Specification of the unchanged ABI.program prefix. The continuation receives
prepared statements and arguments in declaration order. Every earlier failure
is retained; this is neither an emitter nor a successful-preparation premise. -/
def withPreparedInputsV2 {α : Type} (C : Contract) (d : FunDecl) (bytes : List Nat)
    (next : List RawStmt → List RawExpr → Except String α) : Except String α := do
  if bytes.any (· >= 256) then throw "invalid calldata byte"
  let reserved := [abiDataNameV2, abiOutputNameV2] ++
    (List.range d.params.length).map abiArgNameV2 ++
    (List.range d.rets.length).map abiRetNameV2
  if C.vars.any (fun (x, _) => reserved.contains x) then
    throw "reserved ABI observer name collision"
  if C.funs.any (fun (x, _) => [bytesLitName, abiDecodeName, "abi.encode"].contains x) then
    throw "reserved ABI builtin name collision"
  let ts ← d.params.mapM fun (x,T) => abiTypeExprV2 (abiRawTy T d.widths x)
  let (_, decode) := abiDecodeHeads C abiDataNameV2 ts
  let declarations ← d.params.zipIdx.mapM fun ((x,T),i) => do
    let raw := abiRawTy T d.widths x
    match T with
    | .prim _ => pure (RawStmt.decl raw (abiArgNameV2 i) (some (decode i)))
    | .ref _ =>
      if lookupBy x d.paramLocs == some .storage then
        throw "storage parameter is not an ABI value"
      pure (RawStmt.declMemory raw (abiArgNameV2 i) (some (decode i)))
  next ([.declMemory (.named "bytes") abiDataNameV2 (some (.bytesLit bytes))] ++ declarations)
    ((List.range d.params.length).map fun i => RawExpr.name (abiArgNameV2 i))

/-- Exact memory-wrapper route, including preparation and entryProgParts errors.
No condition excludes function markers: memory wins when both selectors hold. -/
theorem program_memoryV2 (C : Contract) (d : FunDecl) (f : String)
    (ctor probe : Bool) (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (hmemory : (!probe && !ctor && d.rets.length > 1 &&
      d.rets.any (fun (_, T) => T matches .ref _)) = true) :
    Tools.Upstream.ABI.program C d f ctor probe bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call Tools.EntryReturn.wrapperName args))]
          [] (some (f, .memory)) funs) := by
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  erw [hmemory]
  simp only [reduceIte, bind_pure]
  rfl

/-- Exact function-tuple route only after the actual memory selector is false.
The declaration, ordering, overrides and all errors are production's own. -/
theorem program_functionTupleV2 (C : Contract) (d : FunDecl) (f : String)
    (ctor probe : Bool) (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (hmemory : (!probe && !ctor && d.rets.length > 1 &&
      d.rets.any (fun (_, T) => T matches .ref _)) = false)
    (hfunction : (!probe && !ctor && d.rets.length > 1 &&
      d.rets.any (fun (n, _) => (fnRow? d.widths n).isSome)) = true) :
    Tools.Upstream.ABI.program C d f ctor probe bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call Tools.EntryReturn.wrapperName args))]
          [] (some (f, .functionTuple)) funs) := by
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  erw [hmemory, hfunction]
  simp only [Bool.false_eq_true, reduceIte, bind_pure, pure_bind]
  rfl

/-- Exact non-wrapper route for one primitive return: both wrapper selectors are
false, and the capture declares `abiRawTy` of that return from the original
call. Every preparation and entryProgParts error is production's own. -/
theorem program_singlePrimV2 (C : Contract) (d : FunDecl) (f : String)
    (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (x : String) (p : PrimTy) (hrets : d.rets = [(x, .prim p)]) :
    Tools.Upstream.ABI.program C d f false false bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.decl (abiRawTy (.prim p) d.widths x) (abiRetNameV2 0) (some (.call f args))]
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call "abi.encode" [.name (abiRetNameV2 0)]))] none funs) := by
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  simp only [hrets]
  rfl

/-- Exact non-wrapper route for one reference return with `retStorage` set:
the capture is production's `declStorage` at `abiRawTy`. -/
theorem program_singleStorageV2 (C : Contract) (d : FunDecl) (f : String)
    (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (x : String) (R : RefTy) (hrets : d.rets = [(x, .ref R)])
    (hstorage : d.retStorage = true) :
    Tools.Upstream.ABI.program C d f false false bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.declStorage (abiRawTy (.ref R) d.widths x) (abiRetNameV2 0) (some (.call f args))]
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call "abi.encode" [.name (abiRetNameV2 0)]))] none funs) := by
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  simp only [hrets, hstorage]
  rfl

/-- Exact non-wrapper route for one reference return without `retStorage`:
the capture is production's `declMemory` at `abiRawTy`. Single bytes, string,
array and struct returns take this route; it is not their ABI correctness. -/
theorem program_singleMemoryV2 (C : Contract) (d : FunDecl) (f : String)
    (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (x : String) (R : RefTy) (hrets : d.rets = [(x, .ref R)])
    (hstorage : d.retStorage = false) :
    Tools.Upstream.ABI.program C d f false false bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.declMemory (abiRawTy (.ref R) d.widths x) (abiRetNameV2 0) (some (.call f args))]
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call "abi.encode" [.name (abiRetNameV2 0)]))] none funs) := by
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  simp only [hrets, hstorage]
  rfl

/-- Exact non-wrapper route with no returns: a bare call statement and an
empty `abi.encode` output declaration. -/
theorem program_noReturnsV2 (C : Contract) (d : FunDecl) (f : String)
    (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (hrets : d.rets = []) :
    Tools.Upstream.ABI.program C d f false false bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre [.call (.name f) args]
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call "abi.encode" []))] none funs) := by
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  simp only [hrets]
  rfl

/-- The tuple-target preparation succeeds exactly when no target is a reference. -/
private theorem primTargetsV2 (ws : List (String × Nat)) :
    ∀ (l : List ((String × Ty) × Nat)), (l.any fun ((_, T), _) => T matches .ref _) = false →
      l.mapM (fun ((x, T), i) => match T with
        | .prim _ => (pure (some (abiRawTy T ws x, abiRetNameV2 i)) : Except String _)
        | .ref _ => throw "multiple reference returns need a typed return adapter") =
      pure (l.map fun ((x, T), i) => some (abiRawTy T ws x, abiRetNameV2 i))
  | [], _ => rfl
  | ((x, T), i) :: l, h => by
    cases T with
    | ref R => simp at h
    | prim p =>
      simp only [List.any_cons, Bool.false_or] at h
      simp only [List.mapM_cons, List.map_cons, primTargetsV2 ws l h]
      rfl

/-- Exact non-wrapper route for several returns when both wrapper selectors are
false: one tuple declaration of `abiRawTy` targets in declaration order. -/
theorem program_primTupleV2 (C : Contract) (d : FunDecl) (f : String)
    (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (hlen : 1 < d.rets.length)
    (hmemory : (d.rets.any fun (_, T) => T matches .ref _) = false)
    (hfunction : (d.rets.any fun (n, _) => (fnRow? d.widths n).isSome) = false) :
    Tools.Upstream.ABI.program C d f false false bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.tupleDecl (d.rets.zipIdx.map fun ((x, T), i) =>
              some (abiRawTy T d.widths x, abiRetNameV2 i)) (.call f args)]
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call "abi.encode"
              ((List.range d.rets.length).map fun i => .name (abiRetNameV2 i))))]
          none funs) := by
  have hzip : (d.rets.zipIdx.any fun ((_, T), _) => T matches .ref _) = false := by
    simp only [List.any_eq_false] at hmemory ⊢
    rintro ⟨⟨x, T⟩, i⟩ he
    exact hmemory (x, T) (List.fst_mem_of_mem_zipIdx he)
  have h1 : (d.rets.length == 1) = false := by simp; omega
  have h0 : d.rets.isEmpty = false := by cases h : d.rets <;> simp_all
  unfold Tools.Upstream.ABI.program withPreparedInputsV2
  -- `erw`: production's selector and target lambdas use their own matchers.
  erw [hmemory, hfunction]
  simp only [h1, h0, Bool.and_false, Bool.false_eq_true, Bool.not_false, Bool.true_and,
    if_false]
  erw [primTargetsV2 _ _ hzip]
  rfl

/-- Outside probe and constructor modes, whenever several returns include a
reference the memory selector holds, so the producer's own branch never
reaches the typed-return-adapter refusal (probe and constructor captures never
build those targets). This is a selector fact, not an admission. -/
theorem adapter_unreachableV2 (d : FunDecl) (ctor probe : Bool)
    (hprobe : probe = false) (hctor : ctor = false) (hlen : 1 < d.rets.length)
    (href : (d.rets.any fun (_, T) => T matches .ref _) = true) :
    (!probe && !ctor && d.rets.length > 1 &&
      d.rets.any (fun (_, T) => T matches .ref _)) = true := by
  subst hprobe hctor
  simp only [href, hlen, decide_true, Bool.not_false, Bool.and_true]

/-- Consequently such a request takes the actual memory wrapper. -/
theorem program_adapterAvoidedV2 (C : Contract) (d : FunDecl) (f : String)
    (bytes : List Nat) (funs : Option (List (String × FunDecl)))
    (hlen : 1 < d.rets.length)
    (href : (d.rets.any fun (_, T) => T matches .ref _) = true) :
    Tools.Upstream.ABI.program C d f false false bytes funs =
      withPreparedInputsV2 C d bytes (fun pre args =>
        Tools.Upstream.entryProgParts C pre
          [.declMemory (.named "bytes") abiOutputNameV2
            (some (.call Tools.EntryReturn.wrapperName args))]
          [] (some (f, .memory)) funs) :=
  program_memoryV2 C d f false false bytes funs
    (adapter_unreachableV2 d false false rfl rfl hlen href)

/-- Keep elaboration refusal separate from the complete typed runtime outcome. -/
abbrev ProducedOutcomeV2 {C : Contract} (σ : State C []) :=
  Except String ((Δ : Ctx) × TRes (Out C σ.H Δ))

section ActualProgram
variable (C : Contract) (d : FunDecl) (f : String) (ctor probe : Bool)
  (bytes : List Nat) (funs : Option (List (String × FunDecl))) (σ : State C [])

/-- Execute precisely the program returned by the public ABI producer. -/
def runProducedFV2 (n : Nat) : ProducedOutcomeV2 σ :=
  (Tools.Upstream.ABI.program C d f ctor probe bytes funs).map
    fun ⟨Δ, P⟩ => ⟨Δ, P.runF n σ⟩

/-- Direct unbounded meaning; no source/encoder decomposition or emitter premise. -/
noncomputable def runProducedRV2 : ProducedOutcomeV2 σ :=
  (Tools.Upstream.ABI.program C d f ctor probe bytes funs).map
    fun ⟨Δ, P⟩ => ⟨Δ, P.runR σ⟩

/-- A bounded-witness condition, never a new admission condition. Refusal remains
an outer error. Divergence remains an outcome of runProducedRV2. -/
def SettledV2 (n : Nat) : Prop :=
  match Tools.Upstream.ABI.program C d f ctor probe bytes funs with
  | .error _ => True
  | .ok ⟨_, P⟩ => P.runF n σ ≠ .error .diverge

/-- Transport actual execution, including every non-divergent runtime failure,
full successful state and heap extension. This is not source/ABI correctness. -/
theorem produced_execution_transportV2 (n : Nat)
    (h : SettledV2 C d f ctor probe bytes funs σ n) :
    runProducedFV2 C d f ctor probe bytes funs σ n =
      runProducedRV2 C d f ctor probe bytes funs σ := by
  unfold runProducedFV2 runProducedRV2
  cases hp : Tools.Upstream.ABI.program C d f ctor probe bytes funs with
  | error e => rfl
  | ok B =>
    rcases B with ⟨Δ, P⟩
    have hn : P.runF n σ ≠ .error .diverge := by
      simpa only [SettledV2, hp] using h
    have he := (Prog.runF_approx n P σ).eq hn
    simp only [Except.map, he]

/-- Read the actual produced program's output local, preserving runtime and
byte-extraction failures as distinct layers. Names come from that same P. -/
def observeProducedFV2 (n : Nat) : Except String (TRes (Except String (List Nat))) :=
  (Tools.Upstream.ABI.program C d f ctor probe bytes funs).map fun ⟨_, P⟩ =>
    (P.runF n σ).map fun out => Tools.Upstream.ABI.output out.st (P.outNames [])

noncomputable def observeProducedRV2 : Except String (TRes (Except String (List Nat))) :=
  (Tools.Upstream.ABI.program C d f ctor probe bytes funs).map fun ⟨_, P⟩ =>
    (P.runR σ).map fun out => Tools.Upstream.ABI.output out.st (P.outNames [])

/-- Exact transport of actual byte reads, not an assumption that those bytes
encode the source result. The source-to-byte relation remains to be proved. -/
theorem produced_value_transportV2 (n : Nat)
    (h : SettledV2 C d f ctor probe bytes funs σ n) :
    observeProducedFV2 C d f ctor probe bytes funs σ n =
      observeProducedRV2 C d f ctor probe bytes funs σ := by
  unfold observeProducedFV2 observeProducedRV2
  cases hp : Tools.Upstream.ABI.program C d f ctor probe bytes funs with
  | error e => rfl
  | ok B =>
    rcases B with ⟨Δ, P⟩
    have hn : P.runF n σ ≠ .error .diverge := by
      simpa only [SettledV2, hp] using h
    have he := (Prog.runF_approx n P σ).eq hn
    simp only [Except.map, he]

end ActualProgram

end Solidity.ExternalReturnAdmissionV2
