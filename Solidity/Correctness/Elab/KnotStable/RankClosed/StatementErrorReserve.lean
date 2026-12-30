import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-!
# The error statements at the reserved components

`require(c, f(as));` with no error `f` is `require(c, m);` at the call `m = f(as)`, and production
hoists that call after the passes. The statement pays for `c` and for `as`, not for `f`, so the hoist
of `f(as)` as written rises exactly where the charge of `f` does not fit below `c` (`reason_iff`).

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

**So the field `hoist` of `StatementRequireErrorGeneralOrder.Bounds` fails there** (`no_bounds`).

**The comparisons that hold** are for every scheme that `Meets` what the passes and `Requests` use, so
at both components (`reserved_meets`); that hoisted values do not rise is a hypothesis on `R`, and
`encode_reserved` also takes that they are free at the leading component.
* `reason_le`: under the condition of `reason_iff` the prepared reason, what it requests and the string
  of its value do not rise. `condition_le`: nor, for every `f`, what the condition requests. The
  reverts cost nothing (`revert_zero`), so they drop where the statement pays, as does the string of
  a free value (`reason_drops`).
* `declared_le`: at a declared error, nor what the prepared condition requests and the branches.
* `prepared_le`, `encode_bounds`, `memory_value`: for `revert e(as);`, nor what the arguments request;
  an encoder's statement costs at most the hoisted arguments and its loops; the last capture nothing,
  so it drops where the statement pays.

**The loops of the encoder are a second rise.** `revert e(as);` pays for no loop, but the encoder of a
reference argument requests some. At the payment such a loop rises where the arguments are free
(`encode_reserved`), and the last guard watches production request one: evidence, not a proof, that
the field `encode` of `StatementRevertErrorGeneralOrder.RevertErrorBounds` fails there.

These are bounds on `value`, not yet on the rank: ties are left to the last component.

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
open HoistCallTailDecreases (Requests)
open StatementRequireErrorGeneralOrder (Lowered)
open StatementRequireErrorGeneralOrder renaming Prepared → Finished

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

/-! ## What the comparisons need of a scheme -/
section Requests
variable [FreshNames] {C : Contract} {Γ : ECtx} {R : RawExpr → RawExpr → Prop}
  {st : ECtx × Nat}

/-- The charge of an expression at `sc`. -/
abbrev cost (S : ElabScope → Scheme) (sc : ElabScope) : RawExpr → Nat := exprPotential (S sc).w

/-- **What the comparisons use of a scheme at `sc`**: the operators and names that the arms write are
free, `top` is not read, the passes raise no charge, and hoisting an expression requests nothing that
costs more, if hoisted values do not. -/
structure Meets (C : Contract) (S : ElabScope → Scheme) (sc : ElabScope) : Prop where
  light : Light (S sc)
  free : (S sc).w.unary = 0 ∧ (S sc).w.ternary = 0 ∧ (S sc).w.call "uint8" = 0 ∧
    (S sc).w.call bytesLitName = 0
  inner : S { sc with top := false } = S sc
  order : ∀ e v, e.orderNamed sc.funs = .ok v → cost S sc v ≤ cost S sc e
  fn : ∀ Γ e v, fnPure C Γ e = .ok v → cost S sc v ≤ cost S sc e
  bytes : ∀ Γ e v, bytesPure C Γ e = .ok v → cost S sc v ≤ cost S sc e
  narrow : ∀ Γ e v, narrowPure C sc.unchecked Γ e = .ok v → cost S sc v ≤ cost S sc e
  widen : ∀ Γ w e v, toBytesAt? C Γ w e e = .ok v → cost S sc v ≤ cost S sc e
  request : ∀ R, (∀ e v, R e v → cost S sc v ≤ cost S sc e) →
    ∀ e i, Requests C R e i → value S i sc ≤ cost S sc e

variable {u h : ElabScope → String → Nat}

/-- **A payment** at charges that are free on what the passes write. -/
theorem payment_meets (free : PassPaymentCharges.FreeWrites (u sc)) (literal : u sc bytesLitName = 0)
    (top : u { sc with top := false } = u sc ∧ h { sc with top := false } = h sc) :
    Meets C (fun sc => scheme (u sc) (h sc) .payment) sc where
  light := scheme_light ..
  free := ⟨rfl, rfl, free.free _ (.fixed (by decide)) (by decide), literal⟩
  inner := by rw [top.1, top.2]
  order := LoopPreparationPeak.orderNamed_keep PassPaymentCharges.constructors
    PassPaymentCharges.orderTerms _
  fn _ := LoopPreparationPeak.fnPure_keep PassPaymentCharges.constructors
    (PassPaymentCharges.byteCasts free) (PassPaymentCharges.functionTerms free)
  bytes _ := LoopPreparationPeak.bytesPure_keep PassPaymentCharges.constructors
    (PassPaymentCharges.byteCasts free) (PassPaymentCharges.byteTerms free)
  narrow _ := PassPaymentCharges.narrowPure_keep free _
  widen _ w e v := LoopPreparationPeak.toBytesAt_keep (PassPaymentCharges.byteCasts free) w e e v
  request R keep e i req := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) literal keep req))
    rcases StatementOwnReserve.requests_roots req with ⟨_, rfl⟩ | ⟨_, rfl, none⟩
    · rfl
    · rw [StatementOwnReserve.value_rootless none]; exact congrArg _ (Nat.one_mul _)

/-- **A count** at charges that meet the conditions of `TryPushCodings` on the passes. -/
theorem leading_meets (cond : TryPushCodings.Conditions (OutputCodings.count (u sc)))
    (top : u { sc with top := false } = u sc ∧ h { sc with top := false } = h sc) :
    Meets C (fun sc => scheme (u sc) (h sc) .leading) sc where
  light := scheme_light ..
  free := ⟨rfl, rfl, Nat.le_zero.mp (cond.written "uint8" [] (.fixed (by decide))),
    Nat.le_zero.mp (cond.written bytesLitName [] (.fixed (by decide)))⟩
  inner := by rw [top.1, top.2]
  order := TryPushCodings.orderNamed_le cond _
  fn _ := TryPushCodings.fnPure_le cond
  bytes _ := TryPushCodings.bytesPure_le cond
  narrow _ := TryPushCodings.narrowPure_le cond
  widen _ w e v := LoopPreparationPeak.toBytesAt_keep (g := OutputCodings.count (u sc))
    { literal := fun _ _ => Nat.zero_le _
      widen := fun m n e _ => by
        have := cond.written (tyName .uint (8 * n)) [e] (.type _ _)
        simp only [LoopCodings.most, OutputCodings.count, OutputCodings.callWeights, exprPotential,
          exprPotentials, widenBytes] at this ⊢
        omega } w e e v
  request R keep e i req := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (TryPushCodings.requests_le cond keep req)
    rcases StatementOwnReserve.requests_roots req with ⟨_, rfl⟩ | ⟨_, rfl, none⟩
    · rfl
    · rw [StatementOwnReserve.value_rootless none]; exact (congrArg _ (Nat.zero_mul _)).trans (Nat.add_zero _)

/-- **The two components of the reserved rank.** -/
theorem reserved_meets : Meets C leading sc ∧ Meets C payment sc := by
  have pass := reserved_passes (K := (· = callValueName))
    (fun f w eq => callable_written f w (.inl eq)) sc
  exact ⟨leading_meets pass.2 ⟨rfl, rfl⟩, payment_meets pass.1 ((if_neg (by decide)).trans
    (show sliced hoistWeights.call bytesLitName = 0 by decide)) ⟨rfl, rfl⟩⟩

/-! ## The preparation -/

omit [FreshNames] in
/-- A pass keeps a bound on the own expressions. -/
private theorem pass_le {g : RawExpr → Nat} {F : RawExpr → Except String RawExpr} {s t : RawStmt}
    (run : s.mapExprsM F = .ok t) (keep : ∀ e v, F e = .ok v → g v ≤ g e)
    (low : ∀ e ∈ s.exprs, g e ≤ n) : ∀ e ∈ t.exprs, g e ≤ n := fun e he => by
  simpa using RawStmt.mapExprsM_own_bound F s t run e he g 1 0 n (Nat.le_refl 1) low
    fun x z hz => by simpa using keep x z hz

/-- The passes after the widening keep a bound and the branches, where `bytesStmt` only maps. -/
private theorem finished_le (M : Meets C S sc) {s t : RawStmt} (run : Finished C sc Γ s t)
    (flat : ∀ s', s.mapExprsM (fnPure C Γ) = .ok s' → bytesStmt C Γ s' = s'.mapExprsM (bytesPure C Γ))
    (low : ∀ e ∈ s.exprs, cost S sc e ≤ n) :
    (∀ e ∈ t.exprs, cost S sc e ≤ n) ∧ t.blocks = s.blocks := by
  obtain ⟨s₂, s₃, fn, bytes, narrow⟩ := run
  rw [flat _ fn] at bytes
  exact ⟨pass_le narrow (M.narrow Γ) (pass_le bytes (M.bytes Γ) (pass_le fn (M.fn Γ) low)),
    (RawStmt.mapExprsM_blocks _ _ _ narrow).trans
      ((RawStmt.mapExprsM_blocks _ _ _ bytes).trans (RawStmt.mapExprsM_blocks _ _ _ fn))⟩

/-- The widening of the arguments to the types of the error keeps a bound. -/
private theorem widened_le (M : Meets C S sc) {as' : List RawExpr} (run : Widened C Γ e as as')
    (low : ∀ a ∈ as, cost S sc a ≤ n) : ∀ a ∈ as', cost S sc a ≤ n := by
  unfold Widened at run
  split at run
  · rw [run]; exact low
  · rename_i d _
    have all : ∀ (zs : List ((String × Ty) × RawExpr)) (vs : List RawExpr),
        zs.mapM (fun z => toBytesAt? C Γ (lookupBy (z.1.1 ++ "#bytes") d.widths) z.2 z.2) = .ok vs →
        (∀ z ∈ zs, cost S sc z.2 ≤ n) → ∀ v ∈ vs, cost S sc v ≤ n := by
      intro zs
      induction zs with
      | nil => intro vs run _; cases run; exact nofun
      | cons z zs ih =>
        intro vs run low
        rw [List.mapM_cons] at run
        obtain ⟨v, head, run⟩ := bind_ok run; obtain ⟨ws, tail, run⟩ := bind_ok run; cases run
        exact List.forall_mem_cons.mpr ⟨Nat.le_trans (M.widen Γ _ _ _ head) (low z List.mem_cons_self),
          ih ws tail fun z hz => low z (List.mem_cons_of_mem _ hz)⟩
    exact all _ _ run fun z hz => low _ (List.of_mem_zip hz).2

omit [FreshNames] in
/-- What the two error statements pay for. -/
private theorem parent_le (c : RawExpr) : (∀ a ∈ as, cost S sc a ≤ value S (.stmt (.revertErr e as)) sc) ∧
    ∀ a ∈ c :: as, cost S sc a ≤ value S (.stmt (.requireErr c e as)) sc := by
  rw [(error_value (c := c)).1, error_value.2]
  exact ⟨fun a ha => argument_le _ ha, List.forall_mem_cons.mpr
    ⟨Nat.le_max_left _ _, fun a ha => Nat.le_trans (argument_le _ ha) (Nat.le_max_right _ _)⟩⟩

/-! ## The requests of `require(c, f(as));` -/

/-- What error lowering writes at a declared error: the condition, and two branches that hold the
arguments. -/
private theorem declared_parts {self total : Bool}
    (h : s = if self then .ite c (if total then [] else [.eval as]) [.revertErr e as]
      else if total then .require c else RawStmt.requireWith c as) :
    (s = .require c ∨ ∃ t e, s = .ite c t e) ∧ s.exprs = [c] ∧ (∀ s', s.mapExprsM (fnPure C Γ) = .ok s' →
      bytesStmt C Γ s' = s'.mapExprsM (bytesPure C Γ)) ∧
    ∀ b ∈ s.blocks, ∀ r ∈ b, r = .eval as ∨ r = .revertErr e as ∨ r = .revert := by
  have shape : s = .require c ∨ ∃ t e, s = .ite c t e := by
    subst h; unfold RawStmt.requireWith; repeat' split
    all_goals simp
  refine ⟨shape, by rcases shape with rfl | ⟨_, _, rfl⟩ <;> rfl, fun s' fn => ?_, ?_⟩
  · rcases shape with rfl | ⟨_, _, rfl⟩ <;> (obtain ⟨_, _, run⟩ := bind_ok fn; cases run; simp [bytesStmt])
  · subst h; unfold RawStmt.requireWith; repeat' split
    all_goals simp [RawStmt.blocks]

omit [FreshNames] in
private theorem reason_run {F : RawExpr → Except String RawExpr} {t : RawStmt}
    (run : (RawStmt.requireReason c m).mapExprsM F = .ok t) :
    ∃ c' m', t = .requireReason c' m' ∧ F c = .ok c' ∧ F m = .ok m' := by
  obtain ⟨c', hc, run⟩ := bind_ok run; obtain ⟨m', hm, run⟩ := bind_ok run; cases run; exact ⟨c', m', rfl, hc, hm⟩

/-- **The passes raise neither the condition nor the call** that is the reason. -/
theorem reason_kept (M : Meets C S sc) {c' m' : RawExpr} (route : Lowered C sc st c f as s)
    (prep : Finished C sc st.1 s (.requireReason c' m')) :
    cost S sc c' ≤ cost S sc c ∧ cost S sc m' ≤ cost S sc (.call f as) := by
  obtain ⟨c₁, as₁, as₂, _, _, order, wide, route⟩ := route
  obtain ⟨s₂, s₃, fn, bytes, narrow⟩ := prep
  rcases route with ⟨none, rfl⟩ | ⟨_, _, _, _, -, eq⟩
  · have same := (widen_ok (C := C) wide).1
    simp only [Widened, none] at same
    subst same
    obtain ⟨_, oc, order⟩ := bind_ok order; obtain ⟨_, oa, order⟩ := bind_ok order; cases order
    have args : ∀ a ∈ as₂, cost S sc a ≤ exprPotentials (S sc).w as :=
      pass_le (s := .eval as) (t := .eval as₂) (by simp only [RawStmt.mapExprsM, oa]; rfl) M.order
        fun a ha => argument_le _ ha
    obtain ⟨c₂, m₂, rfl, fc, fm⟩ := reason_run fn
    obtain ⟨_, _, rfl, bc, bm⟩ := reason_run (show (RawStmt.requireReason c₂ m₂).mapExprsM
      (bytesPure C st.1) = _ by simpa [bytesStmt] using bytes)
    obtain ⟨_, _, eq, nc, nm⟩ := reason_run narrow
    cases eq
    exact ⟨Nat.le_trans (M.narrow _ _ _ nc) (Nat.le_trans (M.bytes _ _ _ bc)
      (Nat.le_trans (M.fn _ _ _ fc) (M.order _ _ oc))), Nat.le_trans (M.narrow _ _ _ nm)
      (Nat.le_trans (M.bytes _ _ _ bm) (Nat.le_trans (M.fn _ _ _ fm)
        (Nat.add_le_add_left (potentials_le _ _ _ args) _)))⟩
  · obtain ⟨shape, _, flat, _⟩ := declared_parts (C := C) (Γ := st.1) eq
    rw [flat _ fn] at bytes
    rcases shape with rfl | ⟨_, _, rfl⟩ <;>
    · obtain ⟨_, _, run⟩ := bind_ok fn; cases run
      obtain ⟨_, _, run⟩ := bind_ok bytes; cases run
      obtain ⟨_, _, run⟩ := bind_ok narrow; cases run

omit [FreshNames] in
/-- **The capture of a value costs the value**, so nothing where the value is free. -/
theorem holder_value (T x : String) (v : RawExpr) :
    value S (.stmt (.declMemory (.named T) x (some v))) sc = cost S sc v := by
  rw [StatementOwnReserve.value_rootless (by rw [RawStmt.flatMapDeep_eq]; rfl)]
  simp [peak, RawStmt.exprs, most, stmtCount]

/-- **What the condition requests does not rise**, whatever `f` costs, if hoisted values do not. -/
theorem condition_le (M : Meets C S sc) (keep : ∀ e v, R e v → cost S sc v ≤ cost S sc e)
    {c' m' : RawExpr} (route : Lowered C sc st c f as s)
    (prep : Finished C sc st.1 s (.requireReason c' m')) (i : Call) (req : Requests C R c' i) :
    value S i sc ≤ value S (.stmt (.requireErr c f as)) sc :=
  Nat.le_trans (M.request R keep _ _ req) (Nat.le_trans (reason_kept M route prep).1
    ((parent_le (e := f) (as := as) c).2 c List.mem_cons_self))

/-- **Under the condition of `reason_iff` the prepared reason does not rise**, if hoisted values do
not: neither its hoist, nor what it requests, nor the string of its value. -/
theorem reason_le (M : Meets C S sc) (keep : ∀ e v, R e v → cost S sc v ≤ cost S sc e)
    (fits : (S sc).w.call f = 0 ∨
      (S sc).w.call f + exprPotentials (S sc).w as ≤ exprPotential (S sc).w c)
    {c' m' : RawExpr} (route : Lowered C sc st c f as s)
    (prep : Finished C sc st.1 s (.requireReason c' m')) :
    let parent := value S (.stmt (.requireErr c f as)) sc
    value S (.hoist m') sc ≤ parent ∧ (∀ i, Requests C R m' i → value S i sc ≤ parent) ∧
      ∀ x v, R m' v → value S (.stmt (.declMemory (.named "string") x (some v))) sc ≤ parent := by
  have low := Nat.le_trans (reason_kept M route prep).2 (reason_iff.mpr fits)
  exact ⟨low, fun i req => Nat.le_trans (M.request R keep _ _ req) low, fun x v out =>
    Nat.le_trans (Nat.le_of_eq (holder_value _ x v)) (Nat.le_trans (keep _ _ out) low)⟩

/-- A statement in a branch, read at the branch. -/
private theorem branch_value (M : Meets C S sc) {s : RawStmt} (none : s.flatMapDeep roots = [])
    (flat : s.blocks = []) (count : stmtCount s = 0) (low : ∀ e ∈ s.exprs, cost S sc e ≤ n) :
    value S (.stmt s) { sc with top := false } ≤ n := by
  rw [StatementOwnReserve.value_rootless none, M.inner, count, Nat.mul_zero, Nat.add_zero, LoopCodings.peak_le, flat]
  exact ⟨low, nofun⟩

/-- **A reverted name or literal costs nothing.** -/
theorem revert_zero (M : Meets C S sc) (h : m.bytesLit?.isSome = true ∨ ∃ x, m = .name x) :
    value S (.stmt (.revertReason m)) { sc with top := false } = 0 := by
  refine Nat.le_zero.mp (branch_value M (by rw [RawStmt.flatMapDeep_eq]; rfl) rfl rfl fun e he => ?_)
  cases List.mem_singleton.mp he
  rcases h with lit | ⟨x, rfl⟩
  · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp lit
    cases bytesLit_shape _ bs hbs
    refine Nat.le_trans (ElabV3.bytesLit_potential_le (S sc).w bs) ?_
    rw [M.free.2.2.2, M.light.atom]; exact Nat.le_refl _
  · exact Nat.le_of_eq M.light.atom

/-- **What drops where the statement pays**: the reverts, and the string of a free value. -/
theorem reason_drops (M : Meets C S sc) (paid : 0 < value S (.stmt (.requireErr c f as)) sc) :
    ((m.bytesLit?.isSome = true ∨ ∃ x, m = .name x) →
      value S (.stmt (.revertReason m)) { sc with top := false } < value S (.stmt (.requireErr c f as)) sc) ∧
    ∀ x v, cost S sc v = 0 → value S (.stmt (.declMemory (.named "string") x (some v))) sc <
      value S (.stmt (.requireErr c f as)) sc :=
  ⟨fun h => by rwa [revert_zero M h], fun x v free => by rwa [holder_value, free]⟩

/-! ## The requests of `require(c, e(as));` at a declared error -/

/-- **The requests at a declared error do not rise**, if hoisted values do not: those of the
prepared condition, and the statements of the two branches at their reader. -/
theorem declared_le (M : Meets C S sc) (keep : ∀ e v, R e v → cost S sc v ≤ cost S sc e)
    (declared : lookupBy e C.errors ≠ none) {t : RawStmt} (route : Lowered C sc st c e as s)
    (prep : Finished C sc st.1 s t) :
    (∀ a ∈ t.exprs, ∀ i, Requests C R a i → value S i sc ≤ value S (.stmt (.requireErr c e as)) sc) ∧
    ∀ b ∈ t.blocks, ∀ r ∈ b,
      value S (.stmt r) { sc with top := false } ≤ value S (.stmt (.requireErr c e as)) sc := by
  obtain ⟨c₁, as₁, as₂, _, _, order, wide, ⟨no, -⟩ | ⟨_, _, _, _, -, eq⟩⟩ := route
  · exact absurd no declared
  have start := pass_le order M.order (parent_le (e := e) c).2
  simp only [RawStmt.exprs, List.forall_mem_cons] at start
  obtain ⟨-, own, flat, branches⟩ := declared_parts (C := C) (Γ := st.1) eq
  obtain ⟨low, blocks⟩ := finished_le M prep flat (by
    rw [own]; exact List.forall_mem_cons.mpr ⟨start.1, nofun⟩)
  have args := widened_le M (widen_ok (C := C) wide).1 start.2
  refine ⟨fun a ha i req => Nat.le_trans (M.request R keep _ _ req) (low a ha), fun b hb r hr => ?_⟩
  rcases branches b (blocks ▸ hb) r hr with rfl | rfl | rfl <;>
    exact branch_value M (by rw [RawStmt.flatMapDeep_eq]; rfl) rfl rfl (by first | exact args | exact nofun)

/-! ## The requests of `revert e(as);` -/

/-- **The requests of the prepared arguments do not rise**, if hoisted values do not. -/
theorem prepared_le (M : Meets C S sc) (keep : ∀ e v, R e v → cost S sc v ≤ cost S sc e)
    {prepared : List RawExpr} (prep : ErrorArgs C sc Γ e as prepared) :
    (∀ a ∈ prepared, cost S sc a ≤ value S (.stmt (.revertErr e as)) sc) ∧
    ∀ a ∈ prepared, ∀ i, Requests C R a i → value S i sc ≤ value S (.stmt (.revertErr e as)) sc := by
  obtain ⟨as₁, as₂, s₂, s₃, order, wide, fn, bytes, narrow⟩ := prep
  have args := widened_le M wide (pass_le order M.order (parent_le (e := e) (.num 0)).1)
  have low := (finished_le M ⟨s₂, s₃, fn, bytes, narrow⟩ (fun _ fn => by
    obtain ⟨_, _, run⟩ := bind_ok fn; cases run; simp [bytesStmt]) args).1
  exact ⟨low, fun a ha i req => Nat.le_trans (M.request R keep _ _ req) (low a ha)⟩

section Encoder
open HoistBuiltinDecreases (Word Encoded OutputsWithin)
open StatementRevertErrorGeneralOrder (EncodingReady)
variable {k : DecodeKnot C} {prepared values : List RawExpr} {sig : String}
  {marks : List (Option AbiKind)} {st' : ECtx × Nat} {memo memo' : CallMemo}

/-- **The values that the encoder gets** are names or outputs of the prepared arguments. -/
private theorem ready_values (ready : EncodingReady C k e prepared sc sig values marks st memo)
    (out : OutputsWithin R k) : ∀ v ∈ values, ∃ a ∈ prepared, HoistCallTailDecreases.Output R a v := by
  obtain ⟨_, _, st₀, memo₀, _, _, _, _, _, run, _⟩ := ready.prefixRun
  refine (?_ : ElabControlProof.Obs _ fun v : SProg C × List RawExpr =>
    ∀ x ∈ v.2, ∃ a ∈ prepared, HoistCallTailDecreases.Output R a x) _ _ _ _ _ _ run
  simp only [eagerArgsWith, Bool.false_and, pure_bind, Bool.false_eq_true, if_false]
  refine ElabControlProof.obs_bind (HoistBuiltinDecreases.obs_forIn (I := fun s =>
    ∀ x ∈ s.2, ∃ a ∈ prepared, HoistCallTailDecreases.Output R a x) _ _ nofun fun x hx s hs => ?_)
    fun _ hs => ElabControlProof.obs_pure hs
  refine ElabControlProof.obs_bind (P := fun v => R x.1 v.2)
    (fun sc st m v st' m' run => out x.1 sc v ⟨st, m, st', m', run⟩) fun u hu => ?_
  refine ElabControlProof.obs_any fun _ => ElabControlProof.obs_bind
    (HoistCallTailDecreases.forceArg_output hu _) fun w hw => ElabControlProof.obs_pure ?_
  rintro _ (eq | eq) <;> cases eq
  exact List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr
    ⟨x.1, List.fst_mem_of_mem_zipIdx hx, hw⟩⟩

private theorem word_le (M : Meets C S sc) {V : RawExpr → Prop} (low : ∀ e, V e → cost S sc e ≤ n)
    {e : RawExpr} (h : Word V e) : cost S sc e ≤ n := by
  have atom := M.light.atom; have free := M.free.1
  induction h with
  | input h => exact low _ h
  | @arith op a b plain _ _ ih ih' =>
    have := M.light.binary op (by rintro rfl; cases plain)
    simp only [cost, exprPotential] at *; omega
  | _ => simp only [cost, exprPotential] at *; omega

/-- An encoder's statement makes no call of its own and costs its inputs and its loops. -/
private theorem encoded_le (M : Meets C S sc) {V : RawExpr → Prop} (low : ∀ e, V e → cost S sc e ≤ n)
    {s : RawStmt} (h : Encoded V s) : s.flatMapDeep roots = [] ∧ peak (cost S sc) s ≤ n := by
  have word {e} := word_le (n := n) M low (e := e)
  have atom := M.light.atom; have free := M.free
  induction h with
  | word T x k h =>
    have := word h
    refine ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, ?_⟩
    cases k <;> simp only [AbiKind.word, peak, RawStmt.exprs, Option.toList, most, exprPotential, cost,
      free, atom] at * <;> omega
  | memory T x h =>
    have := word h
    refine ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, ?_⟩
    simp only [peak, RawStmt.exprs, Option.toList, most]; omega
  | assign h h' =>
    have := word h; have := word h'
    refine ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, ?_⟩
    simp only [peak, RawStmt.exprs, most]; omega
  | byte k h h' =>
    have := word h
    have := word_le (n := n) M (fun _ h => h.elim) h'
    refine ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, ?_⟩
    simp only [peak, RawStmt.exprs, most, cost, exprPotential, exprPotentials, free, atom,
      M.light.binary .shr nofun] at *; omega
  | loop h _ ih =>
    have := word h
    refine ⟨?_, LoopCodings.peak_le.mpr ⟨?_, ?_⟩⟩
    · rw [RawStmt.flatMapDeep_eq]
      simpa [roots, RawStmt.blocks] using fun s hs => (ih s hs).1
    · simpa [RawStmt.exprs, RawLoopSpec.exprs] using this
    · simpa [RawStmt.blocks, LoopCodings.peaks_le] using fun s hs => (ih s hs).2

/-- **Every statement that the encoder requests**, at the scope of the revert: it costs its loops and
no more than its inputs beside them. `m` bounds the outputs of the prepared arguments. -/
theorem encode_bounds (M : Meets C S sc) {m : Nat}
    (ready : EncodingReady C k e prepared sc sig values marks st memo) (out : OutputsWithin R k)
    (low : ∀ a ∈ prepared, ∀ v, R a v → cost S sc v ≤ m) {f : RawStmt → ElabM (SProg C)}
    {site : HoistEncodeConditional.Site} {num : Nat}
    (reached : (HoistEncodeConditional.EncodingM.standard false values marks (some (.num num))).reaches f
      sc st memo site s sc' st' memo') :
    sc' = sc ∧ (S sc).unit * stmtCount s ≤ value S (.stmt s) sc ∧
      value S (.stmt s) sc ≤ m + (S sc).unit * stmtCount s := by
  have atom {e} (h : exprPotential (S sc).w e = (S sc).w.atom) : cost S sc e ≤ m := by
    rw [cost, h, M.light.atom]; exact Nat.zero_le _
  obtain ⟨same, shape⟩ := (HoistBuiltinDecreases.EncoderStatements.standard_covered
    (V := fun e => cost S sc e ≤ m) false values marks (some (.num num)) (fun v hv => by
      obtain ⟨a, ha, ⟨x, rfl⟩ | h⟩ := ready_values ready out v hv
      · exact atom rfl
      · exact low a ha v h) (fun _ eq => by cases eq; exact atom rfl) f sc st memo).1 _ _ _ _ _ reached
  obtain ⟨none, bound⟩ := encoded_le M (fun _ h => h) shape
  rw [StatementOwnReserve.value_rootless none]
  exact ⟨same, Nat.le_add_left _ _, Nat.add_le_add_right bound _⟩

/-- **The encoder at the reserved rank**: where hoisted values are free at the leading component, that
component is zero, and drops if the statement pays; the payment rises by at most the loops of `s`, and
where the arguments are free it does not rise exactly if `s` has none. -/
theorem encode_reserved (ready : EncodingReady C k e prepared sc sig values marks st memo)
    (prep : ErrorArgs C sc Γ e as prepared) (out : OutputsWithin R k)
    (count : ∀ e v, R e v → cost leading sc v = 0)
    (keep : ∀ e v, R e v → cost payment sc v ≤ cost payment sc e)
    {f : RawStmt → ElabM (SProg C)} {site : HoistEncodeConditional.Site} {num : Nat}
    (reached : (HoistEncodeConditional.EncodingM.standard false values marks (some (.num num))).reaches f
      sc st memo site s sc' st' memo') :
    let parent := Call.stmt (.revertErr e as)
    sc' = sc ∧ value leading (.stmt s) sc = 0 ∧
    (0 < value leading parent sc → value leading (.stmt s) sc < value leading parent sc) ∧
    value payment (.stmt s) sc ≤ value payment parent sc + stmtCount s ∧
    (value payment parent sc = 0 →
      (value payment (.stmt s) sc ≤ value payment parent sc ↔ stmtCount s = 0)) := by
  obtain ⟨same, _, first⟩ := encode_bounds (reserved_meets (C := C)).1 ready out
    (m := 0) (fun a _ v h => Nat.le_of_eq (count a v h)) reached
  obtain ⟨-, loops, second⟩ := encode_bounds (reserved_meets (C := C)).2 ready out
    (m := value payment (.stmt (.revertErr e as)) sc) (fun a ha v h => Nat.le_trans (keep a v h)
      ((prepared_le (R := R) (reserved_meets (C := C)).2 keep prep).1 a ha)) reached
  simp only [payment, leading, held, scheme, Nat.one_mul, Nat.zero_mul] at first loops second ⊢
  exact ⟨same, by omega, fun paid => by omega, second, fun free => by omega⟩

/-- **The statement that captures the encoded data costs nothing**: the data is a name. -/
theorem memory_value (M : Meets C S sc) {rc : ElabRec C} {sel : Option RawExpr} {Q : SProg C}
    {bytes : RawExpr} {st₀ : ECtx × Nat} {memo₀ : CallMemo}
    (run : abiEncodeWith C rc true false values marks sel sc st₀ memo₀ = .ok (((Q, bytes), st), memo))
    {f : RawStmt → ElabM (SProg C)} {tag site : HoistEncodeConditional.Site}
    (reached : (HoistEncodeConditional.EncodingM.bytes tag bytes).reaches f sc st memo site s sc' st' memo') :
    sc' = sc ∧ value S (.stmt s) sc = 0 := by
  obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C rc true false values marks sel sc _ _ _ _ _ run
  have shape : EncoderCodings.Walk.Holds (∃ y, · = .declMemory (.named "bytes") y (some (.name x)))
      (HoistEncodeConditional.EncodingM.bytes tag (.name x) :
        HoistEncodeConditional.EncodingM C (SProg C × String)) fun _ => True := by
    unfold HoistEncodeConditional.EncodingM.bytes
    refine EncoderCodings.Walk.any fun Γ => ?_
    split
    · exact EncoderCodings.Walk.done trivial
    · exact EncoderCodings.Walk.skip <| EncoderCodings.Walk.any fun y => EncoderCodings.Walk.next
        (EncoderCodings.statements_hold (by simp)) fun _ _ => EncoderCodings.Walk.done trivial
  obtain ⟨same, y, rfl⟩ := (shape f sc st memo).1 _ _ _ _ _ reached
  refine ⟨same, ?_⟩
  rw [StatementOwnReserve.value_rootless (by rw [RawStmt.flatMapDeep_eq]; rfl)]
  simp [peak, RawStmt.exprs, most, stmtCount, exprPotential, M.light.atom]
end Encoder
end Requests

/-- **So `Bounds`, the comparisons that the family of `require(c, e(as));` needs, fails** at
`require(true, string.concat());` for every last component `q`: its first field asks for the hoist. -/
theorem no_bounds [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {st : ECtx × Nat}
    (error : lookupBy "string.concat" C.errors = none)
    (undeclared : lookupBy "string.concat" C.funs = none)
    (scope : sc.funs.all (·.1 != "string.concat") = true) (q : Call → ElabScope → Nat) :
    ¬ StatementRequireErrorGeneralOrder.Bounds C R (pair (pair (value leading) (value payment)) q)
      (.bool true) "string.concat" [] sc st := fun bounds => by
  obtain ⟨⟨c₁, as₁, s₂, c₃, m₃, order, _, _, _, fn, bytes, _, _, _, narrow⟩, -⟩ :=
    concat_rises (sc := sc) st.1 error undeclared scope
  exact concat_not_below scope q (bounds.hoist (a := concat)
    ⟨c₁, as₁, as₁, {}, {}, order, by simp only [entryErrorArgs, error]; rfl, .inl ⟨error, rfl⟩⟩
    ⟨_, _, fn, bytes, narrow⟩ (by simp [RawStmt.exprs]) (.call _ _))

/-! ## The payment rises at a loop of the encoder -/

private def reports : Contract :=
  { bare with errors := [("E", { params := [("a", .ref (.array (.prim .uint)))], body := [] })] }

/-- A knot that names the first statement with a source loop in it. -/
private def counting (C : Contract) : Knot Call (Call.Res C)
  | .hoist e => pure ([], e)
  | .stmt s => if 0 < stmtCount s then throw "reached a loop" else pure []
  | _ => throw "another request"

/-- Production requests a loop from `revert E(a);` at an array in memory where the data is kept, so
the bound of `encode_reserved` is not idle: the statement pays nothing, and the loop at least one. -/
example : value payment (.stmt (.revertErr "E" [.name "a"])) sc = 0 := by
  rw [error_value (c := .num 0) |>.1]; rfl
#guard run (counting reports) (.revertErr "E" [.name "a"]) { funs := [], retainFailureData := true }
  [("a", .mem (.array (.prim .uint)))] == "reached a loop"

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
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.reserved_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms reserved_meets

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.reason_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms reason_le

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.encode_reserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms encode_reserved

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.condition_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms condition_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.reason_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reason_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.declared_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.memory_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_value
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve.no_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_bounds

end Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve
