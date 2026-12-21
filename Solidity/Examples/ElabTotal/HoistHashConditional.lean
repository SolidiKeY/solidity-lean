import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.PowerBody
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Controls for conditional hash byte capture, including arbitrary incoming
state and memo and the failure when its strict decrease is omitted. -/
namespace Solidity.Examples.ElabTotal.HoistHashConditional
open Solidity ElabAgree
variable (C : Contract) [FreshNames]

private def statementKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => pure []
  | .hoist _ => throw "unexpected hoist"
  | .callRet .. => throw "unexpected call"

/-- The allocated byte name and incremented state survive the cut, with the
complete incoming context and memo retained. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1 (statementKnot C) (.stmt s))
      (.num 7) sc st memo =
      .ok ((([], toString (Var.fresh "mv" st.2)), (st.1, st.2 + 1)), memo) := by
  rw [hashBytes_cut_run C (fun _ _ => (0 : Nat)) 1 (statementKnot C)
    sc st memo (.num 7) (fun _ => Nat.zero_lt_succ 0)]
  rfl

/-- Cutting at the child's own level refuses the reached byte declaration.
This control detects replacing strict decrease by non-strict decrease. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 0 (statementKnot C) (.stmt s))
      (.num 7) sc st memo = .error "" := by
  rfl

/-- A failing reached callback keeps its original error when below the cut;
no successful-run assumption is needed by the helper. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1
        (fun i => (throw "byte declaration" : ElabM (ElabV2.Call.Res C i))) (.stmt s))
      (.num 7) sc st memo = .error "byte declaration" := by
  rw [hashBytes_cut_run C (fun _ _ => (0 : Nat)) 1
    (fun i => (throw "byte declaration" : ElabM (ElabV2.Call.Res C i)))
    sc st memo (.num 7) (fun _ => Nat.zero_lt_succ 0)]
  rfl

/-- The memory-name bypass requires no decrease, even at an empty cut. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a : RawExpr)
    (h : ¬hashBytesNeedsCapture C a st) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 0 (statementKnot C) (.stmt s))
      a sc st memo = abiMemBytesWith C (fun s => statementKnot C (.stmt s)) a sc st memo := by
  exact hashBytes_cut_run C (fun _ _ => (0 : Nat)) 0 (statementKnot C)
    sc st memo a (fun hc => (h hc).elim)

/-- A selective successful declaration retains its entire program and arbitrary
replacement context, counter, and memo; its input is the allocated declaration. -/
example (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (P : SProg C)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (h : k (.stmt (.declMemory (.named "bytes")
      (toString (Var.fresh "mv" st.2)) (some (.num 7))))
      sc (st.1, st.2 + 1) memo = .ok ((P, st'), memo')) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1 k (.stmt s))
      (.num 7) sc st memo =
      .ok (((P, toString (Var.fresh "mv" st.2)), st'), memo') := by
  rw [hashBytes_cut_run C (fun _ _ => (0 : Nat)) 1 k
    sc st memo (.num 7) (fun _ => Nat.zero_lt_succ 0)]
  simp only [abiMemBytesWith, elabStmtsPWith, pure_bind, List.append_nil, bind_pure]
  change (do
    let ((p, s), m) ← k (.stmt (.declMemory (.named "bytes")
      (toString (Var.fresh "mv" st.2)) (some (.num 7))))
      sc (st.1, st.2 + 1) memo
    pure (((p, toString (Var.fresh "mv" st.2)), s), m)) = _
  rw [h]
  rfl


private def recoverKnot (expectedBytes : String) : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist (.call "abi.encode" [.num 1, .num 2, .num 3, .num 4]) => pure ([], .num 7)
  | .stmt (.declMemory (.named "bytes") _ (some (.num 7))) => pure []
  | .stmt (.decl (.named "address") _ (some (.field (.name bytes) "#ecrecover"))) =>
    if bytes == expectedBytes then pure [] else throw "wrong capture name"
  | .hoist _ => throw "wrong encoded request"
  | .stmt _ => throw "wrong generated declaration"
  | .callRet .. => throw "unexpected call"

/-- The actual ecrecover callback record requests the encoded tuple and both
correctly typed declarations; it allocates mv before se and retains the memo. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (recoverKnot C (toString (Var.fresh "mv" st.2))))
      "ecrecover" [.num 1, .num 2, .num 3, .num 4] sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 1)))),
        (st.1, st.2 + 2)), memo) := by
  rw [hashEcrecover_cut_run C (fun _ _ => (0 : Nat)) 1 (recoverKnot C (toString (Var.fresh "mv" st.2)))
    sc st memo (.num 1) (.num 2) (.num 3) (.num 4)
    (Nat.zero_lt_succ 0) (by intros; exact Nat.zero_lt_succ 0)
    (by intros; exact Nat.zero_lt_succ 0)]
  have hs : recoverKnot C (toString (Var.fresh "mv" st.2))
      (.stmt (.decl (.named "address") (toString (Var.fresh "se" (st.2 + 1)))
        (some (.field (.name (toString (Var.fresh "mv" st.2))) "#ecrecover")))) = pure [] := by
    simp only [recoverKnot, BEq.rfl, ↓reduceIte]
  change (do
    let R ← elabStmtsPWith C
      (fun s => recoverKnot C (toString (Var.fresh "mv" st.2)) (.stmt s))
      [.decl (.named "address") (toString (Var.fresh "se" (st.2 + 1)))
        (some (.field (.name (toString (Var.fresh "mv" st.2))) "#ecrecover"))]
    pure (R, RawExpr.name (toString (Var.fresh "se" (st.2 + 1)))))
    sc (st.1, st.2 + 2) memo = _
  simp only [elabStmtsPWith, hs, pure_bind]
  rfl

/-- A failing ABI request needs neither a byte nor result decrease. This
pins the error boundary before either fresh name can be allocated. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b c d : RawExpr) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1
      (fun i => (throw "encode failed" : ElabM (ElabV2.Call.Res C i))))
      "ecrecover" [a,b,c,d] sc st memo = .error "encode failed" := by
  rw [hashEcrecover_cut_run C (fun _ _ => (0 : Nat)) 1
    (fun i => (throw "encode failed" : ElabM (ElabV2.Call.Res C i)))
    sc st memo a b c d (Nat.zero_lt_succ 0)
    (by intros out stH memoH h; cases h)
    (by intros out stH memoH h; cases h)]
  change hoistHashWith C (hoistWithCallbacks C _ _ _) _ _ _ _ _ _ _ = _
  simp only [hoistHashWith, BEq.rfl, ↓reduceIte, hoistWithCallbacks,
    ElabHoist.namedStructural_call]
  rfl


private def recoverFailureKnot (atBytes : Bool) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist (.call "abi.encode" [.num 1, .num 2, .num 3, .num 4]) => pure ([], .num 7)
  | .stmt (.declMemory (.named "bytes") _ (some (.num 7))) =>
    if atBytes then throw "capture failed" else pure []
  | .stmt (.decl (.named "address") _ (some (.field (.name _) "#ecrecover"))) =>
    throw "result failed"
  | .hoist _ => throw "wrong encoded request"
  | .stmt _ => throw "wrong generated declaration"
  | .callRet .. => throw "unexpected call"

private def beforeResult : ElabV2.Call → ElabScope → Nat
  | .hoist _, _ | .stmt (.declMemory ..), _ => 0
  | _, _ => 1

/-- Byte failure makes the result decrease unnecessary: this measure would
refuse every result declaration, but the original capture error wins. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut beforeResult 1 (recoverFailureKnot C true))
      "ecrecover" [.num 1, .num 2, .num 3, .num 4] sc st memo =
      .error "capture failed" := by
  rw [hashEcrecover_cut_run C beforeResult 1 (recoverFailureKnot C true)
    sc st memo (.num 1) (.num 2) (.num 3) (.num 4)
    (Nat.zero_lt_succ 0) (by intros; exact Nat.zero_lt_succ 0)
    (by
      intro out stH memoH hh bytes stB memoB hb
      cases hh
      cases hb)]
  rfl

/-- Failure of the generated address declaration remains the returned error
when the request is below the cut, after both allocations have been reached. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (recoverFailureKnot C false))
      "ecrecover" [.num 1, .num 2, .num 3, .num 4] sc st memo =
      .error "result failed" := by
  rw [hashEcrecover_cut_run C (fun _ _ => (0 : Nat)) 1 (recoverFailureKnot C false)
    sc st memo (.num 1) (.num 2) (.num 3) (.num 4)
    (Nat.zero_lt_succ 0) (by intros; exact Nat.zero_lt_succ 0)
    (by intros; exact Nat.zero_lt_succ 0)]
  rfl

variable (hfields : (C.structFields "Pair").map (·.1) = ["a", "b"])
  (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
/-- Pure arguments reach exactly the reordered callback, with arbitrary output. -/
example : (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)).hoist
    (.named "Pair" ["b", "a"] [.num 2, .num 1]) sc st memo =
    k (.hoist (.call "Pair" [.num 1, .num 2])) sc st memo := by
  rw [hashNamedHoist_cut_run C _ _ k sc st memo _ _ _ (by intros; exact Nat.zero_lt_succ 0)]
  change hoistWithCallbacks C _ _ _ _ sc st memo = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_named]
  change (if ((C.structFields "Pair").map (·.1)).isEmpty then throw _ else _ :
    ElabM (SProg C × RawExpr)) sc st memo = _
  simp only [hfields, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, BEq.rfl, List.all_cons, List.contains_eq_mem,
      List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, or_true, decide_true, or_self,
      List.all_nil, Bool.and_self, RawExpr.hasIncDec, List.any_cons, RawExpr.any, Bool.or_self,
      List.any_nil, Bool.and_false, List.zip_cons_cons, List.zip_nil_right, Semantics.lookupBy,
      List.map_cons, Option.getD_some, List.map_nil, ElabHoist.namedStructural_call, pure_bind]
/-- An empty cut still preserves effect-order refusal: no callback is reached. -/
example : (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)).hoist
    (.named "Pair" ["b", "a"] [.incDec .preInc (.name "x"), .num 1]) sc st memo =
    .error "Pair({…}): an argument with an effect, out of the members' order" := by
  rw [hashNamedHoist_cut_run C _ _ k sc st memo _ _ _ (by simp only [hfields, List.isEmpty_cons,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, BEq.rfl, List.all_cons,
      List.contains_eq_mem, List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, or_true,
      decide_true, or_self, List.all_nil, Bool.and_self, RawExpr.hasIncDec, List.any_cons,
      RawExpr.any, Bool.or_self, Bool.or_false, List.any_nil, Bool.and_true, bne_eq_false_iff_eq,
      List.cons.injEq, and_true, and_self, false_implies, imp_self])]
  change hoistWithCallbacks C _ _ _ _ sc st memo = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_named]
  change (if ((C.structFields "Pair").map (·.1)).isEmpty then throw _ else _ :
    ElabM (SProg C × RawExpr)) sc st memo = _
  simp only [hfields, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, BEq.rfl, List.all_cons, List.contains_eq_mem,
      List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, or_true, decide_true, or_self,
      List.all_nil, Bool.and_self, RawExpr.hasIncDec, List.any_cons, RawExpr.any, Bool.or_self,
      Bool.or_false, List.any_nil, Bool.and_true, bne_iff_ne, ne_eq, List.cons.injEq, and_true,
      and_self, not_false_eq_true, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, pure_bind]
  rfl

private theorem callLeaf (f : String) (args : List RawExpr) :
    (callBodyRec C k).hoist (.call f args) = k (.hoist (.call f args)) := by
  change hoistWithCallbacks C _ _ _ _ = _
  exact ElabHoist.namedStructural_call C _ _ _ _ _

/-- A field suffix keeps the callback's complete program, state and memo. -/
example (P : SProg C) (a : RawExpr) (st' : ECtx × Nat) (memo' : CallMemo)
    (hk : k (.hoist (.call "operand" [])) sc st memo = .ok (((P, a), st'), memo')) :
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)).hoist
      (.field (.call "operand" []) "member") sc st memo =
      .ok (((P, .field a "member"), st'), memo') := by
  rw [hashFieldCallHoist_cut_run C _ _ k sc st memo _ _ (Nat.zero_lt_succ 0)]
  change hoistWithCallbacks C _ _ _ _ sc st memo = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  change (do
    let out ← (callBodyRec C k).hoist (.call "operand" [])
    pure (out.1, RawExpr.field out.2 "member")) sc st memo = _
  simp only [callLeaf]
  change (do let ((out, stR), memoR) ← k (.hoist (.call "operand" [])) sc st memo
             pure (((out.1, RawExpr.field out.2 "member"), stR), memoR)) = _
  rw [hk]
  rfl

/-- Increment checks never run after an operand callback fails. -/
example (err : String) (hk : k (.hoist (.call "operand" [])) sc st memo = .error err) :
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)).hoist
      (.incDec .preInc (.call "operand" [])) sc st memo = .error err := by
  rw [hashIncDecCallHoist_cut_run C _ _ k sc st memo _ _ (Nat.zero_lt_succ 0)]
  change hoistWithCallbacks C _ _ _ _ sc st memo = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  change (do
    let out ← (callBodyRec C k).hoist (.call "operand" [])
    hoistWith C { (default : ElabRec C) with hoist := fun _ => pure out }
      (.incDec .preInc (.call "operand" []))) sc st memo = _
  simp only [callLeaf]
  change (Except.bind (k (.hoist (.call "operand" [])) sc st memo) _) = _
  rw [hk]
  rfl

/-- Allocation checks likewise preserve the earlier callback's exact failure. -/
example (err : String) (hk : k (.hoist (.call "operand" [])) sc st memo = .error err) :
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)).hoist
      (.newArr (.named "uint") (.call "operand" [])) sc st memo = .error err := by
  rw [hashNewArrCallHoist_cut_run C _ _ k sc st memo _ _ (Nat.zero_lt_succ 0)]
  change hoistWithCallbacks C _ _ _ _ sc st memo = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  change (do
    let out ← (callBodyRec C k).hoist (.call "operand" [])
    hoistWith C { (default : ElabRec C) with hoist := fun _ => pure out }
      (.newArr (.named "uint") (.call "operand" []))) sc st memo = _
  simp only [callLeaf]
  change (Except.bind (k (.hoist (.call "operand" [])) sc st memo) _) = _
  rw [hk]
  rfl

/-- Unary narrow capture is not reached after the operand callback refuses. -/
example (err : String) (hk : k (.hoist (.call "operand" [])) sc st memo = .error err) :
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)).hoist
      (.unop .neg (.call "operand" [])) sc st memo = .error err := by
  rw [hashUnopCallHoist_cut_run C _ _ k sc st memo _ _ _ (Nat.zero_lt_succ 0)]
  change hoistWithCallbacks C _ _ _ _ sc st memo = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  change (do
    let out ← (callBodyRec C k).hoist (.call "operand" [])
    let next ← narrowCapture C (.unop .neg out.2)
    pure (out.1 ++ next.1, next.2)) sc st memo = _
  simp only [callLeaf]
  change (Except.bind (k (.hoist (.call "operand" [])) sc st memo) _) = _
  rw [hk]
  rfl

private def indexKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist (.call "base" []) => do
    modify fun (ec, n) => (ec, n + 3)
    pure ([], .num 7)
  | .hoist (.call "index" []) => do
    modify fun (ec, n) => (ec, n * 2)
    pure ([], .num 2)
  | .hoist _ => throw "unexpected index request"
  | .stmt _ => throw "unexpected statement request"
  | .callRet .. => throw "unexpected call-return request"

private def indexBaseOnly : ElabV2.Call → ElabScope → Nat
  | .hoist (.call "base" []), _ => 0
  | _, _ => 1

private theorem indexLiteralPrefix :
    hashIndexPrefix C (.num 7) (.call "index" []) = pure ([], .num 7, true) := by
  have hc : castTy? "index" = none := by
    unfold castTy?
    have hu : "index".startsWith "uint" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "index".data "uint".data
    have hi : "index".startsWith "int" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "index".data "int".data
    unfold narrowTy?
    rw [hu, hi]
    rfl
  have hb : bytesTy? "index" = none := by
    have hb : "index".startsWith "bytes" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "index".data "bytes".data
    unfold bytesTy?
    rw [hb]
    rfl
  have effect : (RawExpr.call "index" []).hasIncDec = true := by
    simp only [RawExpr.hasIncDec, RawExpr.any, List.attach_nil, List.any_nil,
      Bool.or_false, hc, hb, Option.isNone_none, Bool.true_and, Bool.and_true, bytesLitName]
    decide
  simp only [hashIndexPrefix, effect, ↓reduceIte, RawExpr.any, List.attach_nil,
    List.any_nil, Bool.or_false, Bool.and_false, captureExpr, RawExpr.isLit]
  rfl

/-- The selected index callback runs after the base's fresh-counter change. -/
example : (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (indexKnot C))).hoist
    (.index (.call "base" []) (.call "index" [])) sc st memo =
    .ok ((([], .index (.num 7) (.num 2)), (st.1, (st.2 + 3) * 2)), memo) := by
  rw [hashIndexCallsHoist_cut_run C _ _ (indexKnot C) sc st memo _ _ _ _
    (Nat.zero_lt_succ 0) (by intros; exact Nat.zero_lt_succ 0)]
  rw [hashIndexCalls_run]
  simp only [indexKnot, bind_assoc, pure_bind, indexLiteralPrefix, ↓reduceIte, List.nil_append]
  rfl

/-- Keeping only the base below the cut refuses a reached index callback. -/
example : (callBodyRec C (ElabV2.cut indexBaseOnly 1 (indexKnot C))).hoist
    (.index (.call "base" []) (.call "index" [])) sc st memo = .error "" := by
  rw [hashIndexCalls_run]
  rw [show ElabV2.cut indexBaseOnly 1 (indexKnot C) (.hoist (.call "base" [])) =
      indexKnot C (.hoist (.call "base" [])) from rfl]
  rw [show ElabV2.cut indexBaseOnly 1 (indexKnot C) (.hoist (.call "index" [])) =
      (throw "" : ElabM (SProg C × RawExpr)) from rfl]
  simp only [indexKnot, bind_assoc, pure_bind, indexLiteralPrefix, ↓reduceIte]
  rfl

/-- A literal byte expression does not reach the index callback. -/
private theorem indexBytesPrefix : hashIndexPrefix C (.num 7) (.bytesLit []) =
    pure ([], .num 7, false) := by
  simp only [hashIndexPrefix, RawExpr.bytesLit, bytesLitName, RawExpr.hasIncDec,
    RawExpr.hasIdxLen, RawExpr.hasCast, RawExpr.any, hasNarrow, checkedNarrow?,
    powerDataNeeded, List.map_nil, List.attach_nil, List.any_nil, Bool.or_false, Bool.and_false]
  have cast : castTy? "#bytes" = none := by
    unfold castTy?
    have hu : "#bytes".startsWith "uint" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "#bytes".data "uint".data
    have hi : "#bytes".startsWith "int" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "#bytes".data "int".data
    unfold narrowTy?
    rw [hu, hi]
    rfl
  simp only [cast, Option.isNone_none, Option.isSome_none, Bool.true_and, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and]
  rfl

/-- The excluded index request is harmless when the production prelude skips it. -/
example : (callBodyRec C (ElabV2.cut indexBaseOnly 1 (indexKnot C))).hoist
    (.index (.call "base" []) (.bytesLit [])) sc st memo =
    .ok ((([], .index (.num 7) (.bytesLit [])), (st.1, st.2 + 3)), memo) := by
  change (callBodyRec C (ElabV2.cut indexBaseOnly 1 (indexKnot C))).hoist
    (.index (.call "base" []) (.call "#bytes" [])) sc st memo = _
  rw [hashIndexCalls_run]
  rw [show ElabV2.cut indexBaseOnly 1 (indexKnot C) (.hoist (.call "base" [])) =
      indexKnot C (.hoist (.call "base" [])) from rfl]
  simp only [indexKnot, bind_assoc, pure_bind,
    show RawExpr.call "#bytes" [] = .bytesLit [] from rfl, indexBytesPrefix]
  rfl

/-- This knot rejects an incorrect result type, member, or transformed input. -/
private def unaryKnot (ty member : String) : DecodeKnot C
  | .hoist (.call "payload" []) => pure ([], .num 7)
  | .stmt (.declMemory (.named "bytes") _ (some (.num 7))) => pure []
  | .stmt (.decl (.named t) _ (some (.field (.name _) m))) =>
    if t == ty && m == member then pure [] else throw "wrong hash result"
  | .hoist _ => throw "wrong payload"
  | .stmt _ => throw "wrong declaration"
  | .callRet .. => throw "unexpected call"

private theorem unarySuccess (f ty member : String) (hf : f ≠ "ecrecover")
    (ht : (if f == "ripemd160" then "bytes20" else "bytes32") = ty)
    (hm : hashMember ((HashKind.ofName? f).getD .keccak) = member)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (unaryKnot C ty member))
      f [.call "payload" []] sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 1)))), (st.1, st.2 + 2)), memo) := by
  rw [hashUnary_cut_run C _ _ _ sc st memo f (.call "payload" []) hf
    (by intros; exact Nat.zero_lt_succ 0) (by intros; exact Nat.zero_lt_succ 0)
    (by intros; exact Nat.zero_lt_succ 0)]
  have he : (f == "ecrecover") = false := by simpa only [beq_eq_false_iff_ne] using hf
  simp only [hashWithKnot, hoistHashWith, he, Bool.false_eq_true, ↓reduceIte, pure_bind, ht, hm]
  change (do
    let R ← elabStmtsPWith C (fun s => unaryKnot C ty member (.stmt s))
      [.decl (.named ty) (toString (Var.fresh "se" (st.2 + 1)))
        (some (.field (.name (toString (Var.fresh "mv" st.2))) member))]
    pure (R, RawExpr.name (toString (Var.fresh "se" (st.2 + 1)))))
    sc (st.1, st.2 + 2) memo = _
  simp only [elabStmtsPWith, unaryKnot, BEq.rfl, Bool.true_and, ↓reduceIte, pure_bind]
  rfl

/-- Each ordinary hash kind emits its exact member and result type. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (unaryKnot C "bytes32" "#keccak256"))
      "keccak256" [.call "payload" []] sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 1)))), (st.1, st.2 + 2)), memo) :=
  unarySuccess C "keccak256" "bytes32" "#keccak256" (by decide) rfl rfl sc st memo

example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (unaryKnot C "bytes32" "#sha256"))
      "sha256" [.call "payload" []] sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 1)))), (st.1, st.2 + 2)), memo) :=
  unarySuccess C "sha256" "bytes32" "#sha256" (by decide) rfl rfl sc st memo

example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hashWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (unaryKnot C "bytes20" "#ripemd160"))
      "ripemd160" [.call "payload" []] sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 1)))), (st.1, st.2 + 2)), memo) :=
  unarySuccess C "ripemd160" "bytes20" "#ripemd160" (by decide) rfl rfl sc st memo

/-- A structural conditional stops at its failing condition, before either probe. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (statementKnot C))).hoist
      (.ternary (.call "fail" []) (.call "left" []) (.call "right" [])) sc st memo =
      .error "unexpected hoist" := by
  rw [hashHoist_cut_run C _ _ _ _ sc st memo (by intros; exact Nat.zero_lt_succ 0)]
  rfl

/-- Probe effects must be undone before the generated declaration allocates its name. -/
private def probeKnot : DecodeKnot C
  | .hoist (.call "condition" []) => fun _ st memo =>
    .ok ((([], .bool true), (st.1, st.2 + 3)), memo)
  | .hoist (.call "payload" []) => fun _ st memo =>
    .ok ((([], .bool false), (st.1, st.2 + 5)), memo)
  | .stmt _ => pure []
  | .hoist _ => throw "unselected branch"
  | .callRet .. => throw "unexpected call"

example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (probeKnot C))).hoist
      (.ternary (.call "condition" []) (.call "payload" []) (.call "unselected" [])) sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 3)))), (st.1, st.2 + 3 + 1)), memo) := by
  rw [hashHoist_cut_run C _ _ _ _ sc st memo (by intros; exact Nat.zero_lt_succ 0)]
  change hoistWith C
    {(callBodyRec C (probeKnot C)) with hoist := fun e => probeKnot C (.hoist e), elabStmtsP := fun _ => pure []}
    (.ternary (.call "condition" []) (.call "payload" []) (.call "unselected" [])) sc st memo = _
  change ((if (_ : Bool) then _ else _) : ElabM (SProg C × RawExpr))
    sc (st.1, st.2 + 3) memo = _
  simp only [RawExpr.hasCall, RawExpr.any, List.attach_nil, List.any_nil,
    Bool.true_or, Bool.or_true, ↓reduceIte]
  have hb : synthM C (.bool false) = (do
      let Γ ← nctx
      pure ⟨Γ, TExpr.val .bool (.simple (.bool false))⟩) := by
    simp only [synthM, synth]
    rfl
  change (synthM C (.bool false) sc (st.1, st.2 + 3 + 5) memo >>= _) = _
  rw [hb]
  rfl

end Solidity.Examples.ElabTotal.HoistHashConditional
