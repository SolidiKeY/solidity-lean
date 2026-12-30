import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Decode
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.RefDecl

/-! The two slice forms that the surface pass writes. The base of a calldata slice is hoisted
and declared at the array type it is read at; a tuple from `abi.decode(b[i:j], …)` opens the
slice by statements of its own and is then decoded from the view. Each continues in the
production stage of the statement it becomes, still below the slice form itself. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} {sc : ElabScope}

/-- **The base of a slice**: the base's hoist, then `T[] memory x = e';` at what it
returns. That declaration is charged at every element type, more than production requests, and
its captures are bounded as in `RefDecl`, whose header says what that asks of `R`. -/
theorem anySliceBase (out : Within C R p) (x : String) (e : RawExpr) (st memo)
    (base : ∀ i, Requests C R e i → p i sc < p (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc)
    (low : ∀ e', R e e' → ∀ T Γ r, Prepared C sc Γ (.declMemory (.array T) x (some e')) (.declMemory (.array T) x (some r)) →
      ∀ i, Reaches C R r i → p i sc < p (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc)
    (called : ∀ e', R e e' → ∀ T Γ r, Prepared C sc Γ (.declMemory (.array T) x (some e')) (.declMemory (.array T) x (some r)) →
      ∀ f as, LeftRef sc R r (.call f as) →
        CallBelow C sc f as fun i => p i sc < p (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.declMemory (.named "#sliceBase") x (some e)) sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.declMemory (.named "#sliceBase") x (some e)) sc)
    (fun K => elabStmtPClosedWith C (callBodyRec C K) (.declMemory (.named "#sliceBase") x (some e))) sc st memo
  simp only [elabStmtPClosedWith_sliceBase, sliceBasePrefix, sliceBaseContinue, bind_assoc, pure_bind]
  refine .bind (low_hoists out base _ _) fun v _ _ run => .bind (.const _ _ _ _) fun Γ _ _ _ => ?_
  have returned := outputs_of out e _ _ _ _ _ _ run
  refine .bind (.const _ _ _ _) fun t _ _ _ => ?_
  split
  · simp only [rawTyW_array]
    exact .bind (memoryDecl_stage out _ _ x v.2 sc _ _ nofun (low _ returned _) (called _ returned _))
      fun _ _ _ _ => .const _ _ _ _
  · exact .const _ _ _ _

/-- The view that an opened slice is decoded from. -/
def viewOf (v : SliceView) : RawExpr := .call sliceViewName [.name v.base, v.off, v.len]

/-- Production opens the slice, then runs the statement `w` at its view. -/
private theorem opened_below {w : RawExpr → RawStmt} {view : RawExpr} {rest : List RawExpr} {st memo}
    (route : ∀ K, knotF C K (.stmt (w (.call "#sliceDecode" (view :: rest)))) = freshCapture "mv" >>= fun t =>
      ElabM.lift (inlineSliceOpen (toString t) view) >>= fun o => (callBodyRec C K).elabStmtsP o.2 >>= fun P =>
        elabStmtPWith C (callBodyRec C K) (w (.call "abi.decode" (viewOf o.1 :: rest))) >>= fun Q => pure (P ++ Q))
    (opened : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) →
      ∀ q ∈ pre, p (.stmt q) sc < p (.stmt (w (.call "#sliceDecode" (view :: rest)))) sc)
    (stage : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ st memo,
      Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (w (.call "#sliceDecode" (view :: rest))) sc)
        (fun K => elabStmtPWith C (callBodyRec C K) (w (.call "abi.decode" (viewOf v :: rest)))) sc st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (w (.call "#sliceDecode" (view :: rest))) sc st memo := by
  refine Below.transfer (fun K => by rw [route K]) ?_
  refine .bind (.const _ _ _ _) fun t _ _ _ => .bind (.const _ _ _ _) fun ⟨v, pre⟩ _ _ run => ?_
  have opening := (lift_ok run).1
  refine .bind (stmts_below _ sc _ _ fun q m _ _ => Prod.Lex.right _ (opened _ v pre opening q m)) fun _ _ _ _ => ?_
  exact .bind (stage _ v pre opening _ _) fun _ _ _ _ => .const _ _ _ _

/-- **`(l, m) = abi.decode(b[i:j], (T, U));`**: the statements that open the slice, then the
statements that decode its view, at every name production may choose. -/
theorem anySliceDecodeAssign (out : Within C R p) (ls : List (Option RawExpr)) (view : RawExpr) (rest : List RawExpr) (st memo)
    (opened : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) →
      ∀ q ∈ pre, p (.stmt q) sc < p (.stmt (.tupleAssign ls (.call "#sliceDecode" (view :: rest)))) sc)
    (low : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ Γ r₁ ls₁ ls₂ d ts,
      (RawStmt.tupleAssign ls (.call "abi.decode" (viewOf v :: rest))).mapExprsM (·.orderNamed sc.funs) =
        .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ls₂.length = ts.length → ∀ x, ∀ s ∈ decodeAssigns C x ls₂ d ts,
        p (.stmt s) sc < p (.stmt (.tupleAssign ls (.call "#sliceDecode" (view :: rest)))) sc)
    (plain : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ Γ ls' r', Undecoded C sc Γ (.call "abi.decode" (viewOf v :: rest)) →
      Prepared C sc Γ (.tupleAssign ls (.call "abi.decode" (viewOf v :: rest))) (.tupleAssign ls' r') →
        TupleBelow C R sc false ls' r' fun i => p i sc < p (.stmt (.tupleAssign ls (.call "#sliceDecode" (view :: rest)))) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) sc st memo :=
  opened_below (w := .tupleAssign ls) (fun _ => rfl) opened fun t v pre opening st _ =>
    (decode_cases C sc st.1 (.call "abi.decode" (viewOf v :: rest))).elim
      (fun un => tupleAssign_stage out _ ls _ _ _ rfl un fun ls' r' => plain t v pre opening st.1 ls' r' un)
      fun ⟨free, decode⟩ => tupleDecodeAssign_stage _ ls _ _ _ rfl free decode (low t v pre opening)

/-- **`(T x, U y) = abi.decode(b[i:j], (T, U));`**, likewise. -/
theorem anySliceDecodeDecl (out : Within C R p) (vs : List (Option (RawTy × String))) (view : RawExpr) (rest : List RawExpr) (st memo)
    (opened : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) →
      ∀ q ∈ pre, p (.stmt q) sc < p (.stmt (.tupleDecl vs (.call "#sliceDecode" (view :: rest)))) sc)
    (low : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ Γ r₁ d ts,
      (RawExpr.call "abi.decode" (viewOf v :: rest)).orderNamed sc.funs = .ok r₁ →
      fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      vs.length = ts.length → ∀ x, ∀ s ∈ decodeDecls C x vs d ts,
        p (.stmt s) sc < p (.stmt (.tupleDecl vs (.call "#sliceDecode" (view :: rest)))) sc)
    (declared : ∀ T x, some (T, x) ∈ vs → p (.stmt (.decl T x none)) sc < p (.stmt (.tupleDecl vs (.call "#sliceDecode" (view :: rest)))) sc)
    (plain : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → ∀ Γ r', Undecoded C sc Γ (.call "abi.decode" (viewOf v :: rest)) →
      Prepared C sc Γ (.tupleDecl vs (.call "abi.decode" (viewOf v :: rest))) (.tupleDecl vs r') →
        TupleBelow C R sc true (vs.map fun v => v.map fun (_, x) => .name x) r'
          fun i => p i sc < p (.stmt (.tupleDecl vs (.call "#sliceDecode" (view :: rest)))) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) sc st memo :=
  opened_below (w := .tupleDecl vs) (fun _ => rfl) opened fun t v pre opening st _ =>
    (decode_cases C sc st.1 (.call "abi.decode" (viewOf v :: rest))).elim
      (fun un => tupleDecl_stage out _ vs _ _ _ rfl un declared fun r' => plain t v pre opening st.1 r' un)
      fun ⟨free, decode⟩ => tupleDecodeDecl_stage _ vs _ _ _ rfl free decode (low t v pre opening)

end Solidity.ElabAgree.StmtDecreases
