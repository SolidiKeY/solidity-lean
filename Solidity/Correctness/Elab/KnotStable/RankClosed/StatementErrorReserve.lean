import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.CustomError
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

/-! ## The value of a statement that makes no call of its own -/

/-- **Without a call statement in it a statement costs its largest expression and its loops.** -/
theorem value_plain (none : s.flatMapDeep roots = []) : value S (.stmt s) sc =
    peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s := by
  simp only [value, Scheme.weight, none, most, Nat.max_zero]

/-- The two error statements cost their own expressions. -/
theorem error_value : value S (.stmt (.revertErr e as)) sc = exprPotentials (S sc).w as ∧
    value S (.stmt (.requireErr c e as)) sc =
      max (exprPotential (S sc).w c) (exprPotentials (S sc).w as) := by
  have args (es : List RawExpr) : most (exprPotential (S sc).w) es = exprPotentials (S sc).w es := by
    induction es <;> simp_all [exprPotentials, most]
  constructor <;> rw [value_plain (by rw [RawStmt.flatMapDeep_eq]; rfl)] <;>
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

end Solidity.ElabKnotLaws.RankClosed.StatementErrorReserve
