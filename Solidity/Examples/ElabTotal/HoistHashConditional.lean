import Solidity.Correctness.Elab.KnotStable.HoistHashConditional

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

end Solidity.Examples.ElabTotal.HoistHashConditional
