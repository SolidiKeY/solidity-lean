import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnReserve
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.CustomError
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-!
# The error statements at the reserved components

`require(c, f(as));` with no error `f` is `require(c, m);` at the call `m = f(as)`, and production
hoists that call after the passes. The statement pays for `c` and for `as`, not for `f`, so the hoist
of `f(as)` as written rises exactly where the call of `f` is charged and its charge, added to that of
`as`, exceeds that of `c` (`reason_iff`).

**The guards of the production arm do not exclude a rise.** `Reason` lists them, in their order.
They admit `string.concat()`, where `DispatchReserve.leading` goes from zero to one
(`concat_rises`), and the hidden name `#sliceCopy` at a string, where `DispatchReserve.payment`
goes from zero to three (`copy_rises`). At the first no last component makes the reserved rank drop
(`concat_not_below`). `run` watches production make both requests.

**The condition on `f`** is that its call is free, where the condition `c` is free
(`reason_free_iff`). `leading_free` and `payment_free` read it at the two components. Of the names
that `C` does not declare, the guards leave only `string.concat`, `abi.decode` and `#abiDecode` to
fail it at the first component, and `#sliceCopy` at the second (`leading_admitted`,
`payment_admitted`).

**So `StatementRequireErrorGeneralOrder.Bounds` fails at `require(true, string.concat());`** in every
contract that declares neither an error nor a function `string.concat`, at every reader whose scope has
no function of that name (`no_bounds`). A candidate repair, neither applied nor proved here, charges one
unit for the call of `f` at `.requireErr c f as` in the leading component: `max c (1 + as)`. It
leaves the rise of the payment at `#sliceCopy` open.

**The other requests** are bounded by `RaisedStatementErrors`. Its premise `Charges` holds at both
components if hoisted values do not rise (`reserved_charges`, with the hypotheses `LeadingKeeps` and
`PaymentKeeps` of `StatementOwnReserve`). That is not enough by itself: the bounds on `require(c, f(as));`
also take the condition on `f`, and those on `revert e(as);` the output relation of the knot
(`OutputsWithin`).
* `requireErr_le`: under the condition on `f` (`Paid`, void at a declared error) no request of
  `require(c, f(as));` rises. `condition_le`: without it, nor what the condition requests.
  `requireErr_bounds` gives `Bounds` from a last component that drops at ties.
* `revertErr_le`: no request of `revert e(as);` rises at the first component, and the second rises by
  at most the source loops of the request. **Such a loop is a second rise if production requests it**:
  where the statement is free, no statement with a loop ranks below it (`loop_not_below`). The request
  is not proved; the last `#guard` of `RaisedStatementErrors` watches one.
* `free_drops`: a request that is free at both drops where the statement pays at one. Such are the
  reverts of a literal and of a name (`revert_free`), the capture of a free value (`holder_value`) and
  of the encoded data (`memory_free`). The statements of the encoder are free at the first component
  where every hoisted value is, given `OutputsWithin` (`encode_free`).

The other requests have no strict descent here: the hoists of the condition, the reason and the
arguments, and the statements of the branches. `RevertErrorBounds` is not assembled: it needs the
comparison at the loops of the encoder. Ties of both components are left to the last one.

Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve
open Semantics ElabV2 ElabAgree StmtDecreases DispatchReserve
open ElabV3 (exprPotential exprPotentials argument_le potentials_le)
open LoopCodings (peak most most_le)
open ElabLoopMeasure (stmtCount)
open StatementLexLift (pair)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)

variable {S : ElabScope → Scheme} {sc sc' : ElabScope} {s : RawStmt} {n : Nat}
  {c m : RawExpr} {f e : String} {as : List RawExpr}

/-! ## The values of the two statements -/

/-- The two error statements cost their own expressions. -/
theorem error_value : value S (.stmt (.revertErr e as)) sc = exprPotentials (S sc).w as ∧
    value S (.stmt (.requireErr c e as)) sc =
      max (exprPotential (S sc).w c) (exprPotentials (S sc).w as) := by
  have args (es : List RawExpr) : most (exprPotential (S sc).w) es = exprPotentials (S sc).w es := by
    induction es <;> simp_all [exprPotentials, most]
  constructor <;> rw [StatementOwnReserve.value_rootless (by rw [RawStmt.flatMapDeep_eq]; rfl)] <;>
    simp only [peak, RawStmt.exprs, args, exprPotentials, stmtCount, Nat.mul_zero, Nat.add_zero]

/-! ## A reason that is a call -/

/-- **What production asks before it hoists `f(as)` as the reason of `require(c, f(as));`**, in its
order: `f` is no error, the reason is a string and holds no failed conversion to one, and between the
passes it has the shape of `bytes` and no narrow array is used whole. `c'` and `m'` are the condition
and the reason after the passes. That `c'` is hoisted first is not a guard and is not said here. -/
def Reason [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (c : RawExpr) (f : String)
    (as : List RawExpr) (c' m' : RawExpr) : Prop :=
  ∃ c₁ as₁ s₂ c₃ m₃,
    (RawStmt.requireErr c f as).mapExprsM (RawExpr.orderNamed sc.funs) = .ok (.requireErr c₁ f as₁) ∧
    (lookupBy f C.errors).isNone = true ∧ stringReason? C Γ (.call f as₁) = true ∧
    ((RawExpr.call f as₁).any fun e => match e with
      | .call "string" [_] | .call "string.concat" _ => !stringReason? C Γ e
      | _ => false) = false ∧
    (RawStmt.requireReason c₁ (.call f as₁)).mapExprsM (fnPure C Γ) = .ok s₂ ∧
    bytesStmt C Γ s₂ = .ok (.requireReason c₃ m₃) ∧ shapeCheck C Γ dynBytesRows m₃ = .ok () ∧
    narrowWholeUse? C Γ c₃ = none ∧ narrowWholeAt? C Γ m₃ = none ∧
    (RawStmt.requireReason c₃ m₃).mapExprsM (narrowPure C sc.unchecked Γ) = .ok (.requireReason c' m')

/-- **From `require(c, f(as));` to the hoist of `f(as)` as written, exactly**: the call of `f` is free, or `c`
pays for it. -/
theorem reason_iff : value S (.hoist (.call f as)) sc ≤ value S (.stmt (.requireErr c f as)) sc ↔
    (S sc).w.call f = 0 ∨
      (S sc).w.call f + exprPotentials (S sc).w as ≤ exprPotential (S sc).w c := by
  rw [error_value.2]; simp only [value, exprPotential]; omega

/-- With a free condition, such as `true`, the call of `f` has to be free. -/
theorem reason_free_iff (free : exprPotential (S sc).w c = 0) :
    value S (.hoist (.call f as)) sc ≤ value S (.stmt (.requireErr c f as)) sc ↔
      (S sc).w.call f = 0 := by
  rw [reason_iff]; omega

/-- **The condition at the leading component**: `f` is not `#callValue` and `lead` does not count it. -/
theorem leading_free : (leading sc).w.call f = 0 ↔ f ≠ callValueName ∧ LeadingCount.lead sc f = 0 := by
  simp only [leading, held, scheme_call, charge]; split <;> simp_all

/-- **The condition at the payment**: `f` is none of `#callValue`, `#slice` and `#sliceCopy`. -/
theorem payment_free : (payment sc).w.call f = 0 ↔ f ∉ [callValueName, "#slice", "#sliceCopy"] := by
  simp only [payment, held, scheme_call, charge, sliced, hoistWeights]
  (repeat' split) <;> simp_all <;> omega

section Guards
variable [FreshNames] {C : Contract} {Γ : ECtx}

/-- The names of the two components that no undeclared call of type string has. -/
private theorem no_string (undeclared : lookupBy f C.funs = none)
    (h : f ∈ [callValueName, "ecrecover", "erc7201", "abi.encode", "abi.encodePacked",
      "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall", "bytes.concat",
      "#sliceDecode", "#slice"]) : stringReason? C Γ (.call f as) = false := by
  have rows : dynBytesRows.contains ("#string", 1) = false := by decide
  have shape (ty : Option String) : (if (ty.bind fnParts?).any (fun (_, rs, ext) =>
      !ext && rs == ["bytesmemory"]) then dynBytesRows else []).contains ("#string", 1) = false := by
    split <;> first | exact rows | rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have read : stringReason? C Γ (.call f as) = (exprShape C Γ (.call f as)).contains ("#string", 1) := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [stringReason?] <;> first | rfl | (intros; simp_all [callValueName]))
  rw [read]; clear read
  rcases as with _ | ⟨a, _ | ⟨b, as⟩⟩ <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [exprShape] <;> first
      | (simp only [undeclared]; first | exact rows | exact shape _)
      | (intros; simp_all [callValueName]))

/-- **The names that the guards leave at the leading component**: a reason `f(as)` that is a string,
where `C` declares no `f`, is counted only at `string.concat` and at the two decoders. -/
theorem leading_admitted (undeclared : lookupBy f C.funs = none)
    (text : stringReason? C Γ (.call f as) = true) (paid : (leading sc).w.call f ≠ 0) :
    f ∈ ["string.concat", "abi.decode", "#abiDecode"] := by
  by_cases out : f ∈ [callValueName, "ecrecover", "erc7201", "abi.encode", "abi.encodePacked",
      "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall", "bytes.concat",
      "#sliceDecode", "#slice"]
  · rw [no_string undeclared out] at text; cases text
  · rw [Ne, leading_free] at paid
    have counted : f ∈ CallCodings.coders := Classical.byContradiction fun h =>
      paid ⟨fun eq => out (by simp [eq]), LeadingCount.lead_other h⟩
    revert out counted
    simp only [CallCodings.coders, OutputCodings.coders, abiDecodeName, List.mem_cons,
      List.not_mem_nil, or_false]
    grind

/-- **The name that the guards leave at the payment** is `#sliceCopy`. -/
theorem payment_admitted (undeclared : lookupBy f C.funs = none)
    (text : stringReason? C Γ (.call f as) = true) (paid : (payment sc).w.call f ≠ 0) :
    f = "#sliceCopy" := by
  rw [Ne, payment_free] at paid
  simp only [List.mem_cons, List.not_mem_nil, or_false, Classical.not_not] at paid
  rcases paid with rfl | rfl | rfl
  · rw [no_string undeclared (by simp)] at text; cases text
  · rw [no_string undeclared (by simp)] at text; cases text
  · rfl
end Guards

/-! ## Where the hoisted reason rises -/
section Rises
variable [FreshNames] (C : Contract) (Γ : ECtx)

private abbrev concat : RawExpr := .call "string.concat" []
private abbrev copied : RawExpr := .call "#sliceCopy" [concat]

omit [FreshNames] in
private theorem ordered (funs : List (Name × FunDecl)) :
    concat.orderNamed funs = .ok concat ∧ copied.orderNamed funs = .ok copied ∧
      (RawExpr.bool true).orderNamed funs = .ok (.bool true) := by
  have node : ModOp.ofName? "string.concat" = none ∧ ModOp.ofName? "#sliceCopy" = none := by decide
  have fuel (e : RawExpr) : ∃ n, RawExpr.mapMSlack + e.fuel = n + 1 + 1 :=
    ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
  refine ⟨?_, ?_, ?_⟩ <;> unfold RawExpr.orderNamed RawExpr.mapM
  · obtain ⟨n, h⟩ := fuel concat
    rw [h, RawExpr.mapMFuel_succ]; simp only [node.1, ite_self]; rfl
  · obtain ⟨n, h⟩ := fuel copied
    rw [h, RawExpr.mapMFuel_succ]
    simp only [node, ite_self, List.mapM_cons, List.mapM_nil, RawExpr.mapMFuel_succ, pure_bind,
      bind_assoc]; rfl
  · obtain ⟨n, h⟩ := fuel (.bool true)
    rw [h, RawExpr.mapMFuel_succ]; rfl

variable {C}

private theorem passed (undeclared : lookupBy "string.concat" C.funs = none)
    (unc : Bool) :
    (fnPure C Γ concat = .ok concat ∧ bytesPure C Γ concat = .ok concat ∧
      narrowPure C unc Γ concat = .ok concat) ∧
    (lookupBy "#sliceCopy" C.funs = none → fnPure C Γ copied = .ok copied ∧
      bytesPure C Γ copied = .ok copied ∧ narrowPure C unc Γ copied = .ok copied) := by
  have start (f p : String) (h : (f, p) ∈ [("string.concat", "bytes"), ("string.concat", "#bytesPrefix"),
      ("#sliceCopy", "bytes"), ("#sliceCopy", "#bytesPrefix")]) : f.startsWith p = false := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit _ _).trans (by decide)
  have width (f : String) (h : f = "string.concat" ∨ f = "#sliceCopy") : bytesTy? f = none := by
    unfold bytesTy?
    rcases h with rfl | rfl <;> rw [start _ "bytes" (by simp)] <;> rfl
  have one : bytesPure C Γ concat = .ok concat := by
    rw [concat, bytesPure_call C Γ _ _ (by decide)]
    simp only [undeclared, width _ (.inl rfl), start "string.concat" "#bytesPrefix" (by simp)]; rfl
  have fn : fnPure C Γ concat = .ok concat := fnPure_call_nil C Γ _
  have narrow : narrowPure C unc Γ concat = .ok concat := by rw [concat, narrowPure_call]; rfl
  refine ⟨⟨fn, one, narrow⟩, fun hidden => ⟨?_, ?_, ?_⟩⟩
  · rw [copied, fnPure_call_cons C Γ _ _ _ (by decide) (by simp [encodeBuiltin]) (by decide), fn]; rfl
  · rw [copied, bytesPure_call C Γ _ _ (by decide)]
    simp only [hidden, width _ (.inr rfl), start "#sliceCopy" "#bytesPrefix" (by simp),
      List.mapM_cons, List.mapM_nil, one]; rfl
  · rw [copied, narrowPure_call]; simp only [List.mapM_cons, List.mapM_nil, narrow]; rfl

private theorem reasons (undeclared : lookupBy "string.concat" C.funs = none) :
    (stringReason? C Γ concat = true ∧ stringReason? C Γ copied = true) ∧
      shapeCheck C Γ dynBytesRows concat = .ok () ∧ shapeCheck C Γ dynBytesRows copied = .ok () := by
  have rows : exprShape C Γ concat = dynBytesRowsOf "string" := by
    rw [exprShape] <;> first | (simp only [undeclared]; rfl) | (intros; simp_all)
  have copy : exprShape C Γ copied = dynBytesRowsOf "string" := by rw [exprShape, rows]
  have ends (l : List Char) (p : String) :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.endsWith_lit l p
  have same : sameShape (dynBytesRowsOf "string") dynBytesRows = true := by
    have a (p : String) (h : p ∈ ["#address", "#enum", "#string"]) :
        "[]".endsWith p = false ∧ "[]#bytes".endsWith p = false := by
      constructor <;> refine (ends _ p).trans ?_ <;> revert p <;> decide
    have b : "#string".endsWith "#string" = true := (ends _ _).trans (by decide)
    have rows : dynBytesRowsOf "string" = [("[]", 8), ("[]#bytes", 1), ("#string", 1)] := by decide
    rw [rows]
    simp only [sameShape, dynBytesRows, List.filter, a "#address" (by simp), a "#enum" (by simp),
      a "#string" (by simp), b, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false]
    decide
  refine ⟨⟨by rw [stringReason?]; rfl, ?_⟩, ?_, ?_⟩
  · rw [stringReason?] <;> first | (rw [copy]; decide) | (intros; simp_all)
  · rw [shapeCheck] <;> first | (rw [rows, same]; rfl) | (intros; simp_all)
  · rw [shapeCheck] <;> first | (rw [copy, same]; rfl) | (intros; simp_all)

/-- No narrow array is used whole at the two witnesses. -/
private theorem wide :
    narrowWholeUse? C Γ (.bool true) = none ∧ narrowWholeAt? C Γ concat = none ∧
      narrowWholeAt? C Γ copied = none := by
  have use : narrowWholeUse? C Γ concat = none := by
    rw [concat, narrowWholeUse?_call C Γ _ _ (by decide)]
    simp only [List.findSome?_nil, List.zipIdx_nil, ite_self]
  have base (f as) : narrowBase? C Γ (.call f as) = narrowWholeUse? C Γ (.call f as) :=
    narrowBase?_other C Γ _ (by simp) (by simp) (by simp)
  have at_ (f as) : narrowWholeAt? C Γ (.call f as) = narrowWholeUse? C Γ (.call f as) :=
    (narrowWholeAt?_other C Γ _ (by simp)).trans (base f as)
  refine ⟨(narrowWholeUse?_other C Γ).2.1 true, (at_ _ _).trans use, ?_⟩
  rw [copied, at_, narrowWholeUse?_call C Γ _ _ (by decide)]
  simp [List.findSome?, List.zipIdx, at_, base, use]

/-- **The leading component rises under the original guards**: at every contract and scope that does
not declare `string.concat`, `require(true, string.concat());` passes them, and its reason, which the
passes keep, costs one, while the statement costs nothing. -/
theorem concat_rises (error : lookupBy "string.concat" C.errors = none)
    (undeclared : lookupBy "string.concat" C.funs = none)
    (scope : sc.funs.all (·.1 != "string.concat") = true) :
    Reason C sc Γ (.bool true) "string.concat" [] (.bool true) concat ∧
    value leading (.stmt (.requireErr (.bool true) "string.concat" [])) sc = 0 ∧
    value leading (.hoist concat) sc = 1 := by
  obtain ⟨⟨fn, bytes, narrow⟩, -⟩ := passed Γ undeclared sc.unchecked
  obtain ⟨name, -, yes⟩ := ordered sc.funs
  obtain ⟨⟨text, -⟩, shape, -⟩ := reasons Γ undeclared
  obtain ⟨flat, whole, -⟩ := wide (C := C) Γ
  refine ⟨⟨.bool true, [], .requireReason (.bool true) concat, .bool true, concat, ?_, by rw [error]; rfl,
    text, ?_, ?_, ?_, shape, flat, whole, ?_⟩, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, yes]; rfl
  · rw [RawExpr.any]; simp [text]
  · simp only [RawStmt.mapExprsM, fn, (fnPure_other C Γ).2.2.1]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytes, (bytesPure_other C Γ).2.2.1]; rfl
  · simp only [RawStmt.mapExprsM, narrow, (narrowPure_other C sc.unchecked Γ).2.2.1]; rfl
  · rw [error_value.2]; simp [leading, held, scheme, OutputCodings.callWeights, exprPotential, exprPotentials]
  · simp only [value, leading, held, exprPotential, exprPotentials, scheme_call, charge,
      show "string.concat" ≠ callValueName by decide, if_false,
      LeadingCount.lead_encoder (show encodeBuiltin "string.concat" = true by decide) scope]

/-- **The payment rises under the original guards**, at the hidden name `#sliceCopy`:
`#sliceCopy(string.concat())` is a string and costs three. The surface syntax has no such name, but
`StatementCasesV2.StatementFamilies.requireErr` ranges over every name. -/
theorem copy_rises (error : lookupBy "#sliceCopy" C.errors = none)
    (undeclared : lookupBy "string.concat" C.funs = none)
    (hidden : lookupBy "#sliceCopy" C.funs = none) :
    Reason C sc Γ (.bool true) "#sliceCopy" [concat] (.bool true) copied ∧
    value payment (.stmt (.requireErr (.bool true) "#sliceCopy" [concat])) sc = 0 ∧
    value payment (.hoist copied) sc = 3 := by
  obtain ⟨-, all⟩ := passed Γ undeclared sc.unchecked
  obtain ⟨fn, bytes, narrow⟩ := all hidden
  obtain ⟨name, -, yes⟩ := ordered sc.funs
  obtain ⟨⟨inner, text⟩, -, shape⟩ := reasons Γ undeclared
  obtain ⟨flat, -, whole⟩ := wide (C := C) Γ
  refine ⟨⟨.bool true, [concat], .requireReason (.bool true) copied, .bool true, copied, ?_,
    by rw [error]; rfl, text, ?_, ?_, ?_, shape, flat, whole, ?_⟩, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, yes, List.mapM_cons, List.mapM_nil, name]; rfl
  · rw [RawExpr.any]; simp [RawExpr.any, inner]
  · simp only [RawStmt.mapExprsM, fn, (fnPure_other C Γ).2.2.1]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytes, (bytesPure_other C Γ).2.2.1]; rfl
  · simp only [RawStmt.mapExprsM, narrow, (narrowPure_other C sc.unchecked Γ).2.2.1]; rfl
  · rw [error_value.2]
    simp [payment, held, scheme, SlicePayment.withCalls, exprPotential, exprPotentials, charge, sliced,
      hoistWeights, callValueName]
  · simp [value, payment, held, scheme, SlicePayment.withCalls, exprPotential, exprPotentials, charge,
      sliced, hoistWeights, callValueName]

/-- **So no last component `q` makes the reserved rank drop at that request.** -/
theorem concat_not_below (scope : sc.funs.all (·.1 != "string.concat") = true)
    (q : Call → ElabScope → Nat) : ¬ WellFoundedRelation.rel
      (pair (pair (value leading) (value payment)) q (.hoist concat) sc)
      (pair (pair (value leading) (value payment)) q
        (.stmt (.requireErr (.bool true) "string.concat" [])) sc) := by
  have parent := (concat_rises (C := { vars := [], funs := [] }) [] rfl rfl scope).2
  intro h
  rcases Prod.lex_def.mp h with h | ⟨h, -⟩
  · rcases Prod.lex_def.mp h with h | ⟨h, -⟩
    · exact absurd h (by simp only [parent]; exact Nat.not_lt_zero _)
    · simp only [parent] at h; omega
  · have := congrArg Prod.fst h
    simp only [parent] at this; omega

/-- A knot that names the first hoisted call. -/
private def stopping (C : Contract) : Knot Call (Call.Res C)
  | .hoist (.call f _) => throw s!"reached {f}"
  | .hoist e => pure ([], e)
  | _ => throw "another request"

/-- The outcome of production on `s` at the empty scope and context, with the calls of `k`. -/
private def run {C : Contract} (k : Knot Call (Call.Res C)) (s : RawStmt) (sc : ElabScope)
    (Γ : ECtx) : String :=
  match knotF C k (.stmt s) sc (Γ, 0) {} with
  | .ok _ => "done"
  | .error e => e

private def bare : Contract := { vars := [], funs := [] }

#guard run (stopping bare) (.requireErr (.bool true) "string.concat" []) { funs := [] } [] == "reached string.concat"
#guard run (stopping bare) (.requireErr (.bool true) "#sliceCopy" [concat]) { funs := [] } [] == "reached #sliceCopy"
end Rises

/-! ## The other requests

`RaisedStatementErrors` bounds the requests of the two statements for a scheme that meets its `Charges`,
under further premises: `CallPaid` for `require(c, f(as));`, and `OutputsWithin` for `revert e(as);`, whose
bound also allows the source loops of the request. `Charges` alone is not enough: `concat_rises` has no
hypothesis on outputs. Here the two components meet `Charges`, and the bounds are read at them. -/
section Requests
open RaisedStatementErrors (CallPaid Charges Component Last Passed Reads RequireSite RevertSite loops
  value_reads)
open StatementOwnReserve (LeadingKeeps PaymentKeeps value_rootless)
open HoistCallTailDecreases (Requests)
open HoistBuiltinDecreases (OutputsWithin)
open HoistEncodeConditional (EncodingM)
open StatementRevertErrorGeneralOrder (EncodingReady)
open StatementLexLift (rel_iff)
open ElabControlProof (Obs obs_any obs_bind obs_pure)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {st : ECtx × Nat} {i : Call}
local notation "Reserved" => (· = callValueName)
local infix:50 " ≺ " => WellFoundedRelation.rel

/-- The two reserved forms charge calls alike, so `held` meets `Charges` where `raised` does. -/
private theorem held_charges {r : Nat} {u : ElabScope → String → Nat} {p : Part}
    (part : Component C R (value (raised Reserved r u p))) (sc : ElabScope) :
    Charges C R (held r u p sc) := by
  obtain ⟨S, reads, all⟩ := part
  have T := (all sc).1
  have eq (e) : exprPotential (S sc).w e = exprPotential (held r u p sc).w e := by
    rw [← reads.hoist e sc]; cases p <;> rfl
  have keep {F} (h : RaisedStatementErrors.Keeps (S sc) F) :
      RaisedStatementErrors.Keeps (held r u p sc) F := fun e o run => eq o ▸ eq e ▸ h e o run
  exact
    { order := fun _ => keep (T.order _), convert := fun _ _ _ => keep (T.convert _ _ _)
      fn := fun _ => keep (T.fn _), bytes := fun _ => keep (T.bytes _)
      narrow := fun _ _ => keep (T.narrow _ _), light := scheme_light ..
      free := ⟨by cases p <;> rfl, by cases p <;> rfl, by
        simpa only [exprPotential, exprPotentials, T.free, Nat.add_zero] using
          (eq (.call "uint8" [])).symm⟩
      output := fun a v out => eq v ▸ eq a ▸ T.output a v out
      request := fun e i req => by
        have low := reads.request T req
        rw [eq] at low
        rcases StatementOwnReserve.requests_roots req with ⟨_, rfl⟩ | ⟨_, rfl, none⟩
        · exact .inr (by cases p <;> exact low)
        · rw [value_rootless none] at low; exact .inr (by cases p <;> exact low) }

/-- **The two components of the reserved rank meet `Charges`**, if hoisted values do not rise. -/
theorem reserved_charges (count : LeadingKeeps Reserved R) (pay : PaymentKeeps Reserved R)
    (sc : ElabScope) : Charges C R (leading sc) ∧ Charges C R (payment sc) := by
  have out (f) (h : TryPushCodings.Written f) (eq : f = callValueName) := callable_written f h (.inl eq)
  exact ⟨held_charges (RaisedStatementErrors.leading_part (u := LeadingCount.lead) out
      (fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h)) (fun _ => rfl) count) sc,
    held_charges (RaisedStatementErrors.payment_part out pay) sc⟩

/-- The premise `Component` of the landed fields, at the two components; the fields take further ones. -/
theorem reserved_components (count : LeadingKeeps Reserved R) (pay : PaymentKeeps Reserved R) :
    Component C R (value leading) ∧ Component C R (value payment) :=
  ⟨⟨_, value_reads _, fun sc => ⟨(reserved_charges count pay sc).1, rfl⟩⟩,
    ⟨_, value_reads _, fun sc => ⟨(reserved_charges count pay sc).2, rfl⟩⟩⟩

/-- **The condition on `f`, at both components**: where `f` is no error, its call is free or `c` pays. -/
def Paid (C : Contract) (c : RawExpr) (f : String) (as : List RawExpr) (sc : ElabScope) : Prop :=
  lookupBy f C.errors = none → ∀ T ∈ [leading sc, payment sc],
    T.w.call f = 0 ∨ T.w.call f + exprPotentials T.w as ≤ exprPotential T.w c

omit [FreshNames] in
/-- `Paid` is exactly the hypothesis `CallPaid` of the landed bounds. -/
theorem paid_iff : Paid C c f as sc ↔
    CallPaid C (value leading) c f as sc ∧ CallPaid C (value payment) c f as sc := by
  simp only [Paid, CallPaid, reason_iff, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact forall_and

/-- **Under the condition on `f` no request of `require(c, f(as));` rises, at either component**: every
site of `StatementRequireErrorGeneralOrder.Bounds`. At a declared error `Paid` holds by definition. -/
theorem requireErr_le (count : LeadingKeeps Reserved R) (pay : PaymentKeeps Reserved R)
    (paid : Paid C c f as sc) (site : RequireSite C R c f as sc st i sc') :
    value leading i sc' ≤ value leading (.stmt (.requireErr c f as)) sc ∧
      value payment i sc' ≤ value payment (.stmt (.requireErr c f as)) sc :=
  have T := reserved_charges (C := C) count pay sc
  have paid := paid_iff.mp paid
  ⟨RaisedStatementErrors.requireErr_stays (value_reads _) T.1 rfl paid.1 site,
    RaisedStatementErrors.requireErr_stays (value_reads _) T.2 rfl paid.2 site⟩

/-- **What the condition requests does not rise**, for every `f` that is no error. -/
theorem condition_le (count : LeadingKeeps Reserved R) (pay : PaymentKeeps Reserved R)
    (none : lookupBy f C.errors = none) {c' m' : RawExpr}
    (pass : Passed C c f as sc st (.requireReason c' m')) (req : Requests C R c' i) :
    value leading i sc ≤ value leading (.stmt (.requireErr c f as)) sc ∧
      value payment i sc ≤ value payment (.stmt (.requireErr c f as)) sc :=
  have T := reserved_charges (C := C) count pay sc
  ⟨RaisedStatementErrors.condition (value_reads _) T.1 none pass req,
    RaisedStatementErrors.condition (value_reads _) T.2 none pass req⟩

/-- **The comparisons of one `require(c, f(as));`** at the reserved rank, for a last component `q`
that drops where the first two tie. -/
theorem requireErr_bounds {q : Call → ElabScope → Nat} (count : LeadingKeeps Reserved R)
    (pay : PaymentKeeps Reserved R) (paid : Paid C c f as sc)
    (last : Last (value leading) (value payment) q (RequireSite C R c f as sc st)
      (.stmt (.requireErr c f as)) sc) :
    StatementRequireErrorGeneralOrder.Bounds C R (pair (pair (value leading) (value payment)) q)
      c f as sc st :=
  have L := reserved_components count pay
  RaisedStatementErrors.requireErr_bounds L.1 L.2 (paid_iff.mp paid) last

/-! ### Requests that cost nothing -/

omit [FreshNames] in
/-- **A request that is free at both components drops before the last one** where the statement pays
at one of them. -/
theorem free_drops {j : Call} (free : value leading i sc' = 0 ∧ value payment i sc' = 0)
    (paid : 0 < value leading j sc ∨ 0 < value payment j sc) :
    pair (value leading) (value payment) i sc' ≺ pair (value leading) (value payment) j sc := by
  rw [rel_iff, StatementLexLift.Falls, free.1, free.2]
  exact (Nat.eq_zero_or_pos (value leading j sc)).elim (fun zero => .inr ⟨zero.symm,
    paid.resolve_left (Nat.not_lt.mpr (Nat.le_of_eq zero))⟩) .inl

omit [FreshNames] in
/-- **The reverts of a literal and of a name are free**, so `free_drops` applies to the sites `literal`
and `read`. -/
theorem revert_free (h : m.bytesLit?.isSome = true ∨ ∃ x, m = .name x) :
    value leading (.stmt (.revertReason m)) sc = 0 ∧ value payment (.stmt (.revertReason m)) sc = 0 := by
  have none := (StatementOwnReserve.revert_roots "" m).2
  have low (T : Scheme) (atom : T.w.atom = 0) (lit : T.w.call bytesLitName = 0) :
      exprPotential T.w m = 0 := by
    rcases h with h | ⟨x, rfl⟩
    · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h
      cases bytesLit_shape _ bs hbs
      have := ElabV3.bytesLit_potential_le T.w bs
      omega
    · exact atom
  constructor <;> rw [value_rootless none] <;>
    simp only [peak, RawStmt.exprs, most, stmtCount, Nat.mul_zero, Nat.add_zero, Nat.max_zero]
  · exact low _ rfl ((if_neg (by decide)).trans (LeadingCount.lead_other (by decide)))
  · exact low _ rfl ((if_neg (by decide)).trans (by decide))

omit [FreshNames] in
/-- **The capture of a value costs the value**, so `free_drops` applies to the site `holder` where the
hoisted reason is free. -/
theorem holder_value (T x : String) (v : RawExpr) :
    value S (.stmt (holder T x v)) sc = exprPotential (S sc).w v := by
  rw [value_rootless (StatementOwnReserve.holder_roots T x v)]
  simp [peak, RawStmt.exprs, most, stmtCount]

/-! ### The requests of `revert e(as);` -/

variable {k : DecodeKnot C} {prepared values : List RawExpr} {sig : String}
  {marks : List (Option AbiKind)} {st' : ECtx × Nat} {memo memo' : CallMemo}

/-- **If hoisted values do not rise, no request of `revert e(as);` rises at the leading component, and
the payment rises by at most the source loops of the request**: every site of
`StatementRevertErrorGeneralOrder.RevertErrorBounds`. -/
theorem revertErr_le (count : LeadingKeeps Reserved R) (pay : PaymentKeeps Reserved R)
    (within : OutputsWithin R k) (site : RevertSite C R k e as sc i sc') : sc' = sc ∧
    value leading i sc ≤ value leading (.stmt (.revertErr e as)) sc ∧
    value payment i sc ≤ value payment (.stmt (.revertErr e as)) sc + loops i := by
  have T := reserved_charges (C := C) count pay sc
  obtain ⟨same, first⟩ := RaisedStatementErrors.revertErr_stays (value_reads _) T.1 within site
  have second := (RaisedStatementErrors.revertErr_stays (value_reads _) T.2 within site).2
  exact ⟨same, by simpa only [leading, held, scheme, Nat.zero_mul, Nat.add_zero] using first,
    by simpa only [payment, held, scheme, Nat.one_mul] using second⟩

omit [FreshNames] in
/-- **A source loop in a request would be a second rise.** Where `revert e(as);` is free at both
components, no statement with a loop ranks below it, for every last component `q`. That production
requests one is not proved. -/
theorem loop_not_below (q : Call → ElabScope → Nat)
    (free : value leading (.stmt (.revertErr e as)) sc = 0 ∧
      value payment (.stmt (.revertErr e as)) sc = 0) {s : RawStmt} (loop : 0 < stmtCount s) :
    ¬ pair (pair (value leading) (value payment)) q (.stmt s) sc' ≺
      pair (pair (value leading) (value payment)) q (.stmt (.revertErr e as)) sc :=
  RaisedStatementErrors.loop_fails free.1 free.2 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.le_add_left ..)) loop

/-- **The values that the encoder gets** are names or outputs of the prepared arguments. -/
private theorem ready_values (ready : EncodingReady C k e prepared sc sig values marks st memo)
    (out : OutputsWithin R k) :
    ∀ v ∈ values, ∃ a ∈ prepared, HoistCallTailDecreases.Output R a v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := ready.prefixRun
  refine (?_ : Obs _ fun v : SProg C × List RawExpr =>
    ∀ x ∈ v.2, ∃ a ∈ prepared, HoistCallTailDecreases.Output R a x) _ _ _ _ _ _ run
  simp only [eagerArgsWith, Bool.false_and, pure_bind, Bool.false_eq_true, if_false]
  refine obs_bind (HoistBuiltinDecreases.obs_forIn (I := fun s =>
    ∀ x ∈ s.2, ∃ a ∈ prepared, HoistCallTailDecreases.Output R a x) _ _ nofun fun x hx s hs => ?_)
    fun _ hs => obs_pure hs
  refine obs_bind (P := fun v => R x.1 v.2)
    (fun sc st m v st' m' run => out x.1 sc v ⟨st, m, st', m', run⟩) fun u hu => ?_
  refine obs_any fun _ => obs_bind (HoistCallTailDecreases.forceArg_output hu _) fun w hw => obs_pure ?_
  rintro _ (eq | eq) <;> cases eq
  exact List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr
    ⟨x.1, List.fst_mem_of_mem_zipIdx hx, hw⟩⟩

/-- **Every statement that the encoder requests is free at the leading component**, if every hoisted value
is, which `LeadingKeeps` does not say. -/
theorem encode_free (count : ∀ a v, R a v → exprPotential (leading sc).w v = 0)
    (within : OutputsWithin R k) (ready : EncodingReady C k e prepared sc sig values marks st memo)
    {g : RawStmt → ElabM (SProg C)} {site : HoistEncodeConditional.Site} {num : Nat} {s : RawStmt}
    (reached : (EncodingM.standard false values marks (some (.num num))).reaches g
      sc st memo site s sc' st' memo') : value leading (.stmt s) sc' = 0 := by
  obtain ⟨rfl, enc⟩ := (HoistBuiltinDecreases.EncoderStatements.standard_covered
    (V := fun v => exprPotential (leading sc).w v = 0) false values marks (some (.num num))
    (fun v hv => by
      obtain ⟨a, -, ⟨x, rfl⟩ | out⟩ := ready_values ready within v hv
      · rfl
      · exact count a v out) (fun _ eq => by cases eq; rfl) g sc st memo).1 _ _ _ _ _ reached
  rw [value_rootless (EntryStatementValue.encoded_quiet enc roots fun s h => by
    cases s <;> first | rfl | cases h)]
  have low := EncoderCodings.encoded_le (u := charge Reserved 1 (LeadingCount.lead sc'))
    ((if_neg (by decide)).trans (LeadingCount.lead_other (by decide))) (fun _ h => Nat.le_of_eq h) enc
  have := LeadingCount.peak_le_stmtCount (charge Reserved 1 (LeadingCount.lead sc')) s
  simp only [leading, held, scheme, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_zero.mp (Nat.le_trans this low)

/-- **The capture of the encoded data is free at both components**, so `free_drops` applies: the data
is a name. -/
theorem memory_free {rc : ElabRec C} {sel : Option RawExpr} {Q : SProg C} {bytes : RawExpr}
    {st₀ : ECtx × Nat} {memo₀ : CallMemo}
    (run : abiEncodeWith C rc true false values marks sel sc st₀ memo₀ = .ok (((Q, bytes), st), memo))
    {g : RawStmt → ElabM (SProg C)} {tag site : HoistEncodeConditional.Site} {s : RawStmt}
    (reached : (EncodingM.bytes tag bytes).reaches g sc st memo site s sc' st' memo') :
    value leading (.stmt s) sc' = 0 ∧ value payment (.stmt s) sc' = 0 := by
  obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C rc true false values marks sel sc _ _ _ _ _ run
  have shape : EncoderCodings.Walk.Holds (∃ y, · = holder "bytes" y (.name x))
      (EncodingM.bytes tag (.name x) : EncodingM C (SProg C × String)) fun _ => True := by
    unfold EncodingM.bytes
    refine EncoderCodings.Walk.any fun Γ => ?_
    split
    · exact EncoderCodings.Walk.done trivial
    · exact EncoderCodings.Walk.skip <| EncoderCodings.Walk.any fun y => EncoderCodings.Walk.next
        (EncoderCodings.statements_hold (by simp [holder])) fun _ _ => EncoderCodings.Walk.done trivial
  obtain ⟨-, y, rfl⟩ := (shape g sc st memo).1 _ _ _ _ _ reached
  exact ⟨holder_value .., holder_value ..⟩

/-- **So the comparisons of `require(true, string.concat());` fail** for every last component `q`, in a
contract with neither an error nor a function `string.concat` and at a reader whose scope has none: the
field `hoist` asks for the call. -/
theorem no_bounds (error : lookupBy "string.concat" C.errors = none)
    (undeclared : lookupBy "string.concat" C.funs = none)
    (scope : sc.funs.all (·.1 != "string.concat") = true) (q : Call → ElabScope → Nat) :
    ¬ StatementRequireErrorGeneralOrder.Bounds C R (pair (pair (value leading) (value payment)) q)
      (.bool true) "string.concat" [] sc st := fun bounds => by
  obtain ⟨⟨c₁, as₁, s₂, c₃, m₃, order, _, _, _, fn, bytes, _, _, _, narrow⟩, -⟩ :=
    concat_rises (sc := sc) st.1 error undeclared scope
  exact concat_not_below scope q (bounds.hoist (a := concat)
    ⟨c₁, as₁, as₁, {}, {}, order, by simp only [entryErrorArgs, error]; rfl, .inl ⟨error, rfl⟩⟩
    ⟨_, _, fn, bytes, narrow⟩ (by simp [RawStmt.exprs]) (.call _ _))
end Requests

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.reason_free_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms reason_free_iff

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.concat_rises' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms concat_rises

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.copy_rises' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms copy_rises

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.concat_not_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms concat_not_below

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.leading_admitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms leading_admitted

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.payment_admitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms payment_admitted

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.requireErr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms requireErr_le

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.condition_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms condition_le

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.requireErr_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms requireErr_bounds

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.free_drops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms free_drops

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.revert_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms revert_free

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.revertErr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms revertErr_le

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.loop_not_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms loop_not_below

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.encode_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms encode_free

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.memory_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memory_free

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.no_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms no_bounds

end Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve
