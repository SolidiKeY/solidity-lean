import Solidity.Examples.ElabTotal.MeasureV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Correctness.Elab.KnotEdges
import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Correctness.Elab.HoistPowerCongruence
import Solidity.Correctness.Elab.HoistArrayCongruence
import Solidity.Correctness.Elab.HoistBranchCongruence
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Leaves

/-!
# The v3 measure's synthetic-edge boundary

The actual loop-lowering edge is `forT → blk`. Its reverse in the older
counterexample comes from replacing `hoistStmt` by an arbitrary callback.
The real helper preserves a block, independently of its expression callbacks.
Likewise, actual assignment hoisting cannot manufacture `revert E(x = 0);`.
These boundary checks do not yet establish a rank for every real knot call.
-/

namespace Solidity.Examples.ElabTotalMeasureV3

/-- The actual unchecked increment rewrite selects a strictly smaller assignment. -/
example (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel
      (ElabV2.rank C (.stmt (.opAssign .addW (.name "x") (.num 1)))
        {sc with unchecked := true, top := false})
      (ElabV2.rank C (.stmt (.unchecked [.incDec .postInc (.name "x")])) sc) := by
  have uname : (RawExpr.name "x").uncheck = .ok (.name "x") := by
    unfold RawExpr.uncheck RawExpr.mapM
    cases h : RawExpr.mapMSlack + (RawExpr.name "x").fuel with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel => rfl
  exact ElabV3.rank_unchecked_child C sc [.incDec .postInc (.name "x")]
    [.opAssign .addW (.name "x") (.num 1)] _ (by simp [uncheckStmts, uname, IncDec.isIncrement]; rfl) (by simp)

open Solidity Semantics
open Solidity.Examples.ElabTotalMeasure Solidity.Examples.ElabTotalGuard

/-- Hoisting `{ ... }` preserves the block, so it cannot produce a source
`for` loop through the synthetic callback used by the earlier counterexample. -/
theorem block_hoist_keeps [FreshNames] (C : Contract) (rc : ElabRec C)
    (body : List RawStmt) :
    hoistStmtWith C rc (.block body) = pure ([], .block body) := rfl

/-- The actual helper at `{ e; loop (true) {} }` differs from the synthetic
callback returning `for (e; ; ) {}`; the actual lowering edge remains required. -/
example [FreshNames] (rc : ElabRec C0) :
    hoistStmtWith C0 rc blk ≠ pure ([], forT) := by
  intro h
  have he := congrArg (fun action => action.runFrom' sc0 ([], 0)) h
  cases he

/-- Actual hoisting of `x = 0;` cannot return the synthetic
`revert E(x = 0);`, even with an arbitrary expression callback. -/
example [FreshNames] (hoist : RawExpr → ElabM (SProg C0 × RawExpr))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (P : SProg C0) :
    (((hoistAssignWith C0 hoist (.name "x") (.num 0)).run sc).run st).run m ≠
      .ok (((P, sS), st'), m') := by
  intro h
  obtain ⟨l, r, he⟩ := hoistAssignWith_shape C0 hoist (.name "x") (.num 0)
    sc st st' m m' (P, sS) h
  cases he

/-- Width metadata for bytes1 and bytes2 names causes implicit widening.
This checks preprocessing growth, not successful typed elaboration. -/
example : let C := { C0 with widths := [("a#bytes", 1), ("b#bytes", 2)] }
    ∃ out, bytesPure C {} (.binop .eqB (.name "a") (.name "b")) = .ok out ∧
      3 < out.nodes ∧ out.nodes + 3 ≤ 4 * 3 := by
  intro C
  let a := RawExpr.name "a"
  let b := RawExpr.name "b"
  let out := RawExpr.binop .eqB (widenBytes 1 2 a) b
  have ha : bytesPure C {} a = .ok a := (bytesPure_other C {}).2.1 "a"
  have hb : bytesPure C {} b = .ok b := (bytesPure_other C {}).2.1 "b"
  have hwa : bytesOf? C {} a = some 1 := rfl
  have hwb : bytesOf? C {} b = some 2 := rfl
  have he : bytesPure C {} (.binop .eqB a b) = .ok out := by
    rw [bytesPure_binop, ha, hb]
    simp [joinBytes, hwa, hwb, toBytesAt?, toBytesAt, a, b, RawExpr.bytesLit?] at *
    rfl
  refine ⟨out, he, by decide, ?_⟩
  exact ElabV3.bytesPure_binop_nodes C {} .eqB a b out
    (fun a' h => by rw [ha] at h; cases h; decide)
    (fun b' h => by rw [hb] at h; cases h; decide) he

/-- A symbolic byte index introduces a builtin call; node count alone is
not a preprocessing nonincrease measure. -/
example : ∃ out, bytesAt 2 (.name "b") (.name "i") = .ok out ∧
    3 < out.nodes ∧ out.nodes ≤ 6 := by
  let out := RawExpr.call "uint8" [.call bytesIndexName [.name "b", .name "i", .num 2]]
  have he : bytesAt 2 (.name "b") (.name "i") = .ok out := rfl
  exact ⟨out, he, by decide, ElabV3.bytesAt_nodes 2 (.name "b") (.name "i") out he⟩

/-- The extra tuple reserve pays for ABI markers on every surviving member,
using the bound on the marker map over its paired members. -/
example (C : Contract) (Γ : ECtx) (args outs : List RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b → b.nodes + 3 ≤ 4 * a.nodes)
    (h : bytesPure C Γ (.tuple args) = .ok (.tuple outs)) :
    (RawExpr.tuple ((args.zip outs).map fun p =>
      RawExpr.call (abiBytesMark 1) [p.2])).nodes + 3 ≤ 4 * (RawExpr.tuple args).nodes := by
  have ht := ElabV3.bytesPure_tuple_nodes C Γ args (.tuple outs) hb h
  have hm := ElabV3.zip_map_nodes_bound
    (fun (_ : RawExpr) a => RawExpr.call (abiBytesMark 1) [a])
    (by intro _ a; simp only [RawExpr.nodes, RawExpr.nodesList]; omega) args outs
  simp only [RawExpr.nodes] at ht ⊢
  omega


/-- For `x.slot = c ? ~a : b[i]`, the field, complement, byte-index and
ternary reserves compose through assignment widening in every byte context.
The premise is preprocessing success, not successful typed elaboration. -/
example (C : Contract) (Γ : ECtx) (out : RawExpr)
    (h : bytesPure C Γ
      (.assign (.field (.name "x") "slot")
        (.ternary (.name "c") (.unop .bnot (.name "a"))
          (.index (.name "b") (.name "i")))) = .ok out) :
    out.nodes + 3 ≤ 40 := by
  have leaf (x : String) (e : RawExpr) (he : bytesPure C Γ (.name x) = .ok e) :
      e.nodes + 3 ≤ 4 * (RawExpr.name x).nodes := by
    rw [(bytesPure_other C Γ).2.1 x] at he
    cases he
    simp only [RawExpr.nodes]
    decide
  have hl := ElabV3.bytesPure_field_nodes C Γ (.name "x")
  have hr := ElabV3.bytesPure_ternary_nodes C Γ (.name "c")
    (.unop .bnot (.name "a")) (.index (.name "b") (.name "i"))
  have ha := ElabV3.bytesPure_unop_nodes C Γ .bnot (.name "a")
  have hb := ElabV3.bytesPure_index_nodes C Γ (.name "b") (.name "i")
  exact (ElabV3.bytesPure_assignment_nodes C Γ _ _
    (fun e he => hl e "slot" (leaf "x") he)
    (fun e he => hr e (leaf "c")
      (fun a h => ha a (leaf "a") h)
      (fun b h => hb b (leaf "b") (leaf "i") h) he)).1 out h


/-- A bytes1 argument converted for a bytes2 parameter uses all three
reserved nodes. This checks the call's conversion pipeline, not typing. -/
example : let C := { C0 with widths := [("a#bytes", 1)] }
    let a := RawExpr.name "a"
    let out := widenBytes 1 2 a
    ((["p"].zip [a]).zip [a]).mapM (fun p =>
      toBytesAt? C {} (some 2) p.1.2 p.2) = .ok [out] ∧
      (RawExpr.call "f" [out]).nodes + 3 = 8 ∧
      (RawExpr.call "f" [out]).nodes + 3 ≤ 4 * (RawExpr.call "f" [a]).nodes := by
  intro C a out
  have hs : [a].mapM (bytesPure C {}) = .ok [a] := by
    rw [List.mapM_cons, (bytesPure_other C {}).2.1 "a"]
    rfl
  have hc : ((["p"].zip [a]).zip [a]).mapM (fun p =>
      toBytesAt? C {} (some 2) p.1.2 p.2) = .ok [out] := rfl
  refine ⟨hc, rfl, ElabV3.bytesPure_call_args_nodes C {} "f" ["p"]
    (fun _ => some 2) [a] [a] [out] ?_ hs hc⟩
  intro x hx b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  rw [(bytesPure_other C {}).2.1 "a"] at hb
  cases hb
  decide


private theorem nestedPrefixOne : "bytes1".startsWith "#bytesPrefix" = false := by
  rw [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
  decide

private theorem nestedPrefixTwo : "bytes2".startsWith "#bytesPrefix" = false := by
  rw [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
  decide

private theorem nestedPrefixAbi : "abi.encode".startsWith "#bytesPrefix" = false := by
  rw [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
  decide

private theorem nestedTypeOne : bytesTy? "bytes1" = some 1 := by
  rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.bytesTy?_mk]
  decide

private theorem nestedTypeTwo : bytesTy? "bytes2" = some 2 := by
  rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.bytesTy?_mk]
  decide

private theorem nestedTypeAbi : bytesTy? "abi.encode" = none := by
  rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.bytesTy?_mk]
  decide

private theorem nestedWidthOne : bytesOf? C0 {} (.call "bytes1" [.num 0]) = some 1 := by
  rw [bytesOf?_call, nestedTypeOne]

private theorem nestedWidthTwo : bytesOf? C0 {} (.call "bytes2" [.call "bytes1" [.num 0]]) = some 2 := by
  rw [bytesOf?_call, nestedTypeTwo]

private theorem nestedConvertOne : bytesPure C0 {} (.call "bytes1" [.num 0]) =
    .ok (.call "uint8" [.num 0]) := by
  rw [bytesPure_call C0 {} "bytes1" _ (by decide)]
  simp only [nestedPrefixOne, nestedTypeOne, Bool.false_and, Bool.false_eq_true, if_false,
    List.mapM_cons, List.mapM_nil, (bytesPure_other C0 {}).1 0, pure_bind]
  rfl

private theorem nestedConvertTwo : bytesPure C0 {} (.call "bytes2" [.call "bytes1" [.num 0]]) =
    .ok (widenBytes 1 2 (.call "uint8" [.num 0])) := by
  rw [bytesPure_call C0 {} "bytes2" _ (by decide)]
  simp only [nestedPrefixTwo, nestedTypeTwo, Bool.false_and, Bool.false_eq_true, if_false,
    List.mapM_cons, List.mapM_nil, nestedConvertOne, bind, Except.bind, pure, Except.pure, nestedWidthOne]
  rfl

private theorem nestedTuple : bytesPure C0 {} (.tuple [.call "bytes2" [.call "bytes1" [.num 0]]]) =
    .ok (.tuple [widenBytes 1 2 (.call "uint8" [.num 0])]) := by
  rw [bytesPure_tuple]
  simp only [List.mapM_cons, List.mapM_nil, nestedConvertTwo, pure_bind]
  rfl

/-- `abi.encode((bytes2(bytes1(0)),))` combines nested byte conversion
with tuple-member marking. The complete preprocessing bound needs no child
hypotheses and permits the actual node growth. -/
example : let e := RawExpr.call "abi.encode" [.tuple [.call "bytes2" [.call "bytes1" [.num 0]]]]
    let out := RawExpr.call "abi.encode" [.tuple [.call (abiBytesMark 2) [widenBytes 1 2 (.call "uint8" [.num 0])]]]
    bytesPure C0 {} e = .ok out ∧ e.nodes < out.nodes ∧ out.nodes + 3 ≤ 4 * e.nodes := by
  intro e out
  have h : bytesPure C0 {} e = .ok out := by
    rw [bytesPure_call C0 {} "abi.encode" _ (by decide)]
    simp only [nestedPrefixAbi, nestedTypeAbi, Bool.false_and, Bool.false_eq_true, if_false,
      List.mapM_cons, List.mapM_nil, nestedTuple, bind, Except.bind, pure, Except.pure,
      List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, nestedWidthTwo]
    rfl
  exact ⟨h, by decide, ElabV3.bytesPure_nodes C0 {} e out h⟩

/-- The actual named-normalization pass pads missing values with zero;
the potential bound includes this behavior, even though node count grows. -/
example : let fs : List (Name × FunDecl) :=
    [("f", { params := [("a", .prim .uint), ("b", .prim .uint)], body := [] })]
    let e := RawExpr.named "f" ["a", "b"] []
    let out := RawExpr.call "f" [.num 0, .num 0]
    e.orderNamed fs = .ok out ∧ e.nodes < out.nodes ∧
      ElabCallHeight.height out ≤ ElabCallHeight.height e := by
  intro fs e out
  have h : e.orderNamed fs = .ok out := rfl
  exact ⟨h, by decide, ElabV3.orderNamed_height fs e out h⟩

/-- Duplicate declaration names can duplicate a selected actual; the maximum
potential remains bounded without asserting that the inputs are a permutation. -/
example : let fs : List (Name × FunDecl) :=
    [("f", { params := [("a", .prim .uint), ("a", .prim .uint)], body := [] })]
    let e := RawExpr.named "f" ["a", "a"] [.binop .addW (.num 1) (.num 2)]
    let out := RawExpr.call "f" [.binop .addW (.num 1) (.num 2), .binop .addW (.num 1) (.num 2)]
    e.orderNamed fs = .ok out ∧ e.nodes < out.nodes ∧
      ElabCallHeight.height out ≤ ElabCallHeight.height e := by
  intro fs e out
  have h : e.orderNamed fs = .ok out := rfl
  exact ⟨h, by decide, ElabV3.orderNamed_height fs e out h⟩

/-- Builtin modular calls normalize to their intrinsic expression constructor. -/
example : let e := RawExpr.call "addmod" [.num 1, .num 2, .num 3]
    let out := RawExpr.modular .addmod (.num 1) (.num 2) (.num 3)
    e.orderNamed [] = .ok out ∧ ElabCallHeight.height out ≤ ElabCallHeight.height e := by
  intro e out
  have h : e.orderNamed [] = .ok out := rfl
  exact ⟨h, ElabV3.orderNamed_height [] e out h⟩

/-- A classified external function selector duplicates its operand in the
actual arithmetic expansion, while the complete preprocessing bound holds. -/
example (C : Contract) (Γ : ECtx) (ty : String)
    (ht : fnTyOfExpr C Γ (.name "h") = some ty)
    (hp : fnParts? ty = some ([], [], true)) :
    let e := RawExpr.field (.name "h") "selector"
    let out := RawExpr.binop .sub (.name "h")
      (.binop .mul (.binop .div (.name "h") (.num selShift)) (.num selShift))
    fnPure C Γ e = .ok out ∧ e.nodes < out.nodes ∧
      ElabCallHeight.height out ≤ 12 * e.nodes := by
  intro e out
  have h : fnPure C Γ e = .ok out := by
    rw [fnPure_field]
    simp only [extMember?, ht, hp, (fnPure_other C Γ).2.1, pure_bind]
    rfl
  exact ⟨h, by decide, ElabV3.fnPure_height C Γ e out h⟩

/-- The untouched assignment target can have the largest call reserve;
the theorem bounds it without requiring a recursive preprocessing result. -/
example (C : Contract) (Γ : ECtx) :
    let e := RawExpr.assign (.call "#callValue" []) (.num 1)
    fnPure C Γ e = .ok e ∧ ElabCallHeight.height e ≤ 12 * e.nodes := by
  intro e
  have h : fnPure C Γ e = .ok e := by
    rw [fnPure_assign, (fnPure_other C Γ).1]
    rfl
  exact ⟨h, ElabV3.fnPure_height C Γ e e h⟩


/-- Quantified invariant expressions survive a mapper that replaces every
visited expression by zero; their call height still contributes to `exprs`. -/
example :
    let spec : RawLoopSpec := { qinv := [.expr (.call "#callValue" [])] }
    let s := RawStmt.whileLoop spec (.num 1) []
    let out := RawStmt.whileLoop spec (.num 0) []
    s.mapExprsM (fun _ => (Except.ok (.num 0) : Except String RawExpr)) = .ok out ∧
      ElabCallHeight.heights out.exprs = 9 := by
  constructor <;> rfl

/-- A declaring send's target is absent from `exprs` but still visited:
mapping its expression list can succeed while the statement map fails. -/
example :
    let reject : RawExpr → Except String RawExpr := fun e =>
      match e with | .name "hidden" => .error "target" | _ => .ok e
    let s := RawStmt.send (some (.named "uint")) (.name "hidden") (.num 0) (.num 0) false
    s.exprs.mapM reject = .ok [.num 0, .num 0] ∧
      s.mapExprsM reject = .error "target" := by
  constructor <;> rfl


/-- Successful byte and narrow passes on `255 + 1` retain the byte reserve,
independently of the contexts in which the passes accept the expression. -/
example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (b out : RawExpr)
    (hb : bytesPure C Γb (.binop .add (.num 255) (.num 1)) = .ok b)
    (hn : narrowPure C unc Γn b = .ok out) :
    ElabCallHeight.height out + 66 ≤ 264 := by
  simpa only [RawExpr.nodes] using ElabV3.bytes_narrow_height C Γb Γn unc _ b out hb hn

/-- Writing the same expression at an expected byte width consumes its
reserve without increasing the final multiplicative budget. -/
example (C : Contract) (Γb Γc Γn : ECtx) (unc : Bool) (n : Option Nat)
    (o b converted out : RawExpr)
    (hb : bytesPure C Γb (.binop .add (.num 255) (.num 1)) = .ok b)
    (hc : toBytesAt? C Γc n o b = .ok converted)
    (hn : narrowPure C unc Γn converted = .ok out) :
    ElabCallHeight.height out ≤ 264 := by
  simpa only [RawExpr.nodes] using
    ElabV3.bytes_convert_narrow_height C Γb Γc Γn unc n o _ b converted out hb hc hn

/-- The suffix budget includes a quantified invariant even though the
statement mapper leaves it unchanged. The loop body is outside this bound. -/
example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (b out : RawStmt)
    (body : List RawStmt)
    (hb : bytesStmt C Γb
      (.whileLoop { qinv := [.expr (.call "#callValue" [])] } (.bool true) body) = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 176 := by
  simpa only [RawStmt.exprs, RawLoopSpec.exprs, RawInv.exprs, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.cons_append, Option.toList_none,
    RawExpr.nodesList, RawExpr.nodes] using
    ElabV3.bytesStmt_narrow_height C Γb Γn unc _ b out hb hn


/-- A call-through-value receiver is rebuilt with one field level. A known
external member does not require preprocessing the whole member expression. -/
example (C : Contract) (Γ : ECtx) (e r b : RawExpr) (g : String)
    (hm : extMember? C Γ e = some (r, g)) (hb : fnPure C Γ r = .ok b)
    (height : ElabCallHeight.height b ≤ 5) :
    let out := RawExpr.field b g
    (match extMember? C Γ e with
      | some (r, g) => do pure (RawExpr.field (← fnPure C Γ r) g)
      | none => fnPure C Γ e) = .ok out ∧ ElabCallHeight.height out ≤ 6 := by
  intro out
  have hs : (match extMember? C Γ e with
      | some (r, g) => do pure (RawExpr.field (← fnPure C Γ r) g)
      | none => fnPure C Γ e) = .ok out := by simp only [hm, hb]; rfl
  refine ⟨hs, ElabV3.fnPure_receiver_limit C Γ e out 5 ?_ ?_ hs⟩
  · intro hn; rw [hm] at hn; cases hn
  · intro r' g' hr b' hb'
    rw [hm] at hr; cases hr
    rw [hb] at hb'; cases hb'
    exact height

/-- The selector arm consumes a height-based induction hypothesis without
assuming a node bound on its duplicated output expression. -/
example (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.field e "selector").nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ 3 * ElabCallHeight.height a)
    (h : fnPure C Γ (.field e "selector") = .ok out) :
    ElabCallHeight.height out ≤ 3 * ElabCallHeight.height (.field e "selector") :=
  ElabV3.fnPure_field_height_step C Γ e out "selector" 3 (by decide) ih h

/-- An accepted ABI argument conversion whose actual recursive output has
height at most seven fits height nine after the optional bytes24 marker. -/
example (C : Contract) (Γ : ECtx) (T : String) (out : RawExpr)
    (ih : ∀ a, encodeCallArg C Γ T (.name "callback") = .ok a → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ 7)
    (h : (do
      let a ← encodeCallArg C Γ T (.name "callback")
      let b ← fnPure C Γ a
      if ((rawFnTyOfExpr? C Γ a).bind fnParts?).any (fun (x : List String × List String × Bool) => x.2.2)
        then return RawExpr.call "bytes24" [b]
      return b) = .ok out) : ElabCallHeight.height out ≤ 9 :=
  ElabV3.fnPure_encodeArg_limit C Γ T (.name "callback") out 7 ih h


/-- A changed ABI argument is a primitive conversion, not an arbitrary call. -/
example {C : Contract} {Γ : ECtx} {T : String} {a out : RawExpr}
    (h : encodeCallArg C Γ T a = .ok out) (hne : out ≠ a) :
    out = .call T [a] ∧
      ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") :=
  (ElabV3.encodeCallArg_primitive h).resolve_left hne

/-- Primitive casts reserve at most two levels even for arbitrary operands. -/
example (e : RawExpr) : ElabCallHeight.height (.call "bool" [e]) ≤
    ElabCallHeight.height e + 2 :=
  ElabV3.primitive_cast_height "bool" e (Or.inr (Or.inr (Or.inl rfl)))

/-- The selector bound no longer needs a recursive-output induction premise. -/
example (C : Contract) (Γ : ECtx) (out : RawExpr)
    (h : fnPure C Γ (.field (.name "callback") "selector") = .ok out) :
    ElabCallHeight.height out ≤ 24 :=
  ElabV3.fnPure_weighted_height C Γ _ out h

/-- ABI argument-list width does not enter the successful-output bound. -/
example (C : Contract) (Γ : ECtx) (args : List RawExpr) (out : RawExpr) (n : Nat)
    (ha : ElabCallHeight.heights args ≤ n)
    (h : fnPure C Γ (.call "abi.encodeCall" [.name "callback", .tuple args]) = .ok out) :
    ElabCallHeight.height out ≤ 12 * (n + 5) := by
  have := ElabV3.fnPure_weighted_height C Γ _ out h
  simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero] at this
  change ElabCallHeight.height out ≤ 12 * (4 + max 1 (1 + ElabCallHeight.heights args)) at this
  omega

/-- Successful implicit conversion has an unconditional additive height bound. -/
example (C : Contract) (Γ : ECtx) (T : String) (a out : RawExpr)
    (h : encodeCallArg C Γ T a = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height a + 2 :=
  ElabV3.encodeCallArg_height h

/-- Named selection and function preprocessing compose without a node-size premise. -/
example (C : Contract) (Γ : ECtx) (funs : List (Name × FunDecl)) (e ordered out : RawExpr)
    (ho : e.orderNamed funs = .ok ordered) (hf : fnPure C Γ ordered = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e :=
  ElabV3.orderNamed_fnPure_height C Γ funs e ordered out ho hf

/-- Implicit byte widening has a height bound independent of operand width. -/
example (C : Contract) (Γ : ECtx) (n : Option Nat) (o e out : RawExpr)
    (h : toBytesAt? C Γ n o e = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 :=
  ElabV3.toBytesAt?_height C Γ n o e out h

/-- Byte indexing bounds both literal and symbolic index outputs. -/
example (n : Nat) (b i out : RawExpr) (h : bytesAt n b i = .ok out) :
    ElabCallHeight.height out ≤ max (ElabCallHeight.height b) (ElabCallHeight.height i) + 15 :=
  ElabV3.bytesAt_height n b i out h

/-- The comparison arm transports both operand bounds through implicit widening. -/
example (C : Contract) (Γ : ECtx) (a b out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.binop .eqB a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop .eqB a b) :=
  ElabV3.bytesPure_binop_height_step C Γ .eqB a b out ha hb h

/-- The complete byte pass discharges both index-operand induction premises. -/
example (C : Contract) (Γ : ECtx) (out : RawExpr)
    (h : bytesPure C Γ (.index (.name "buffer") (.name "index")) = .ok out) :
    ElabCallHeight.height out ≤ 32 :=
  ElabV3.bytesPure_weighted_height C Γ _ out h

/-- Tuple width does not enter the complete successful byte-pass bound. -/
example (C : Contract) (Γ : ECtx) (args : List RawExpr) (out : RawExpr) (n : Nat)
    (ha : ElabCallHeight.heights args ≤ n)
    (h : bytesPure C Γ (.tuple args) = .ok out) :
    ElabCallHeight.height out ≤ 16 * (n + 1) := by
  have := ElabV3.bytesPure_weighted_height C Γ _ out h
  simp only [ElabCallHeight.height] at this
  omega

/-- The expression-pass composition needs no bound on either intermediate AST. -/
example (C : Contract) (unc : Bool) (Γ : ECtx) (e fnOut byteOut out : RawExpr)
    (hf : fnPure C Γ e = .ok fnOut) (hb : bytesPure C Γ fnOut = .ok byteOut)
    (hn : narrowPure C unc Γ byteOut = .ok out) :
    ElabCallHeight.height out ≤ 2112 * ElabCallHeight.height e :=
  ElabV3.fnPure_bytes_narrow_height C unc Γ e fnOut byteOut out hf hb hn

/-- Quantified invariants are not erased by mapping the loop's ordinary expressions. -/
example (qinv : List RawInv) :
    (RawStmt.loop { qinv := qinv } (.num 0) []).mapExprsM
      (fun _ => Except.ok (.num 1) : RawExpr → Except String RawExpr) =
      .ok (.loop { qinv := qinv } (.num 1) []) := rfl

/-- A declaring send still checks its destination even though `exprs` omits it. -/
example :
    (RawStmt.send (some (.named "uint256")) (.name "destination") (.num 0) (.num 0) false).mapExprsM
      (fun e => match e with | .name _ => Except.error "target" | _ => .ok e) =
      (Except.error "target" : Except String RawStmt) := rfl

/-- Replacing ordinary loop expressions by a literal still retains the height
of quantified invariants through the generic maximum bound. -/
example (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt) (out : RawStmt)
    (h : (RawStmt.loop spec c body).mapExprsM
      (fun _ => Except.ok (.num 0) : RawExpr → Except String RawExpr) = .ok out) :
    ElabCallHeight.heights out.exprs ≤
      ElabCallHeight.heights (RawStmt.loop spec c body).exprs := by
  have hb := ElabV3.mapExprsM_weighted_height 1 (by decide)
    (fun _ => Except.ok (.num 0)) (by
      intro a b hab
      cases hab
      have := ElabCallHeight.height_pos a
      simpa only [ElabCallHeight.height, Nat.one_mul] using this) _ out h
  simpa only [Nat.one_mul] using hb

/-- Statement byte conversion and narrowing compose without a node-sum premise. -/
example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s b out : RawStmt)
    (hb : bytesStmt C Γb s = .ok b) (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 176 * ElabCallHeight.heights s.exprs + 110 :=
  ElabV3.bytesStmt_narrow_weighted_height C Γb Γn unc s b out hb hn

/-- The empty function-value call actually succeeds and remains a call. Its
statement-height bound is checked using that execution, without a success premise
for an impossible non-call result. This does not claim to exercise the fallback. -/
example (C : Contract) (Γ : ECtx) :
    fnPure C Γ (.call callValueName []) = .ok (.call callValueName []) ∧
      ElabCallHeight.heights (RawStmt.call (.name callValueName) []).exprs ≤
        12 * ElabCallHeight.heights (RawStmt.call (.name callValueName) []).exprs + 108 := by
  have h : fnPure C Γ (.call callValueName []) = .ok (.call callValueName []) := by
    rw [fnPure_call_nil]
    rfl
  exact ⟨h, ElabV3.fnPure_statement_call_height C Γ callValueName [] _ h⟩

/-- Named ordering composes with the explicit mapped-function/byte/narrow
sequence without adding a height factor. Intervening statement rewrites are separate. -/
example (C : Contract) (funs : List (Name × FunDecl)) (Γf Γb Γn : ECtx) (unc : Bool)
    (s named f b out : RawStmt) (ho : s.mapExprsM (RawExpr.orderNamed funs) = .ok named)
    (hf : named.mapExprsM (fnPure C Γf) = .ok f) (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 2112 * ElabCallHeight.heights s.exprs + 110 := by
  have := ElabV3.orderNamed_statement_height funs s named ho
  have := ElabV3.fnStmt_bytes_narrow_weighted_height C Γf Γb Γn unc named f b out hf hb hn
  omega

/-- The actual function-value marker takes the whole-call preprocessing branch. -/
example (C : Contract) (Γ : ECtx) (args : List RawExpr) (out : RawStmt)
    (h : (do
      let e ← fnPure C Γ (.call callValueName args)
      pure (RawStmt.call (.name callValueName) (match e with | .call _ as => as | _ => args))) = .ok out) :
    ElabCallHeight.heights out.exprs ≤
      12 * ElabCallHeight.heights (RawStmt.call (.name callValueName) args).exprs + 108 := by
  apply ElabV3.fnStmt_entry_height C Γ _ out
  simpa only [beq_self_eq_true, if_true] using h

/-- Discarded `abi.encode(...)` is kept whole in an eval statement. -/
example (C : Contract) (args : List RawExpr) :
    ElabCallHeight.heights (RawStmt.eval [.call "abi.encode" args]).exprs ≤
      ElabCallHeight.heights (RawStmt.call (.field (.name "abi") "encode") args).exprs + 9 := by
  simpa only [show builtinMember "abi" "encode" = true from rfl, if_true] using
    ElabV3.builtin_statement_height C (.call (.field (.name "abi") "encode") args)

/-- Calling an indexed function value moves that expression into the argument
list without changing the maximum inspected expression height. -/
example (args : List RawExpr) :
    ElabCallHeight.heights
      (RawStmt.call (.name callValueName) (.index (.name "callbacks") (.num 0) :: args)).exprs =
      ElabCallHeight.heights (RawStmt.call (.index (.name "callbacks") (.num 0)) args).exprs := by
  exact ElabV3.value_call_statement_height (.call (.index (.name "callbacks") (.num 0)) args)

/-- Unknown custom errors keep their arguments in the guarded conversion slice. -/
example (C : Contract) (Γ : ECtx) (e : String) (args : List RawExpr)
    (missing : lookupBy e C.errors = none) :
    ElabCallHeight.heights args ≤ ElabCallHeight.heights args + 10 := by
  apply ElabV3.errorArgs_guarded_height C Γ e args args
  simp only [missing]
  rfl

/-- Retaining custom-error data inserts both the evaluation and revert branches;
these branches are counted even though they contain no source loops. -/
example (C : Contract) (c : RawExpr) (e : String) (args : List RawExpr)
    (known : (lookupBy e C.errors).isNone = false) :
    ElabV2.stmtHeight (.ite c [.eval args] [.revertErr e args]) ≤
        ElabV2.stmtHeight (.requireErr c e args) + 9 ∧
      ElabLoopMeasure.stmtCount (.ite c [.eval args] [.revertErr e args]) = 0 ∧
      CalleeKernel.stmtWeight (.ite c [.eval args] [.revertErr e args]) ≤ 4 := by
  simpa only [known, Bool.false_eq_true, ↓reduceIte] using
    ElabV3.requireErr_lower_bounds C c e args true false

private def errorBoundContract : Contract :=
  { vars := [], errors := [("E", { params := [("x", .prim .uint)], body := [] })] }

/-- The production local custom-error argument computation, including `unless`
and the context read, specialized only in the contract and error name. -/
private def errorBoundRun (args : List RawExpr) : ElabM (List RawExpr) := do
  let some d := lookupBy "E" errorBoundContract.errors | pure args
  unless d.params.length == args.length do
    throw s!"`E` takes {d.params.length} arguments, given {args.length}"
  let Γ ← ctx
  (d.params.zip args).mapM fun ((n, _), a) =>
    ElabM.lift (toBytesAt? errorBoundContract Γ (lookupBy (n ++ "#bytes") d.widths) a a)

/-- `E(7)` reaches a successful lifted conversion and preserves both states;
the observed bound is instantiated with that successful execution. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    errorBoundRun [.num 7] sc st memo = .ok (([.num 7], st), memo) ∧
      ElabCallHeight.heights [.num 7] ≤ ElabCallHeight.heights [.num 7] + 10 := by
  constructor
  · rfl
  · exact ElabV3.errorArgs_observed_height errorBoundContract "E" [.num 7]
      sc st memo [.num 7] st memo (by rfl)

/-- The same declared error rejects missing arguments before any conversion. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    errorBoundRun [] sc st memo = .error "`E` takes 1 arguments, given 0" := rfl

/-- The two local production stages, specialized to the declared error `E`. -/
private def requireErrorBoundRun (c : RawExpr) (args : List RawExpr) (self : Bool) :
    ElabM RawStmt := do
  let converted ← errorBoundRun args
  if (lookupBy "E" errorBoundContract.errors).isNone then
    pure (RawStmt.requireReason c (.call "E" converted))
  else do
    let total ← converted.allM (canDiscardArg errorBoundContract)
    pure (if self then RawStmt.ite c (if total then [] else [.eval converted])
        [.revertErr "E" converted]
      else if total then RawStmt.require c else RawStmt.requireWith c converted)

/-- A call argument cannot be discarded. Both retention settings preserve its
explicit evaluation; the successful local execution witnesses the composed bound. -/
example (c : RawExpr) (self : Bool) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let args := [RawExpr.call "f" []]
    let out := if self then RawStmt.ite c [.eval args] [.revertErr "E" args]
      else RawStmt.requireWith c args
    requireErrorBoundRun c args self sc st memo = .ok ((out, st), memo) ∧
      (ElabV2.stmtHeight out ≤ ElabV2.stmtHeight (.requireErr c "E" args) + 19 ∧
        ElabLoopMeasure.stmtCount out = 0 ∧ CalleeKernel.stmtWeight out ≤ 4) := by
  constructor
  · rfl
  · exact ElabV3.requireErr_preprocess_observed_bounds errorBoundContract c "E" _ self
      sc st memo _ st memo (by rfl)

/-- A numeric argument is actually discarded on the success branch, while
retained failure data still contains its converted value. -/
example (c : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    requireErrorBoundRun c [.num 7] true sc st memo =
        .ok ((.ite c [] [.revertErr "E" [.num 7]], st), memo) ∧
      requireErrorBoundRun c [.num 7] false sc st memo = .ok ((.require c, st), memo) := by
  have hs (Γ : NCtx) : synth errorBoundContract Γ (.num 7) =
      .ok (.val .uint (.simple (.lit 7 (by decide)))) := by
    rw [synth]
    rfl
  have hd : canDiscardArg errorBoundContract (.num 7) = pure true := by
    funext sc st memo
    simp only [canDiscardArg, hs]
    rfl
  have ha : errorBoundRun [.num 7] = pure [.num 7] := rfl
  have he : (lookupBy "E" errorBoundContract.errors).isNone = false := rfl
  constructor <;>
    simp only [requireErrorBoundRun, ha, pure_bind, he, Bool.false_eq_true, ↓reduceIte,
      List.allM, hd, pure_bind] <;> rfl

/-- A captured bytes argument and a tuple hole use the actual decoder indices.
The declaration list has the same arity as its three type expressions. -/
example :
    let ts : List RawExpr := [.name "uint256", .name "uint256", .name "bytes"]
    let vs : List (Option (RawTy × String)) :=
      [some (.named "uint256", "a"), none, some (.named "bytes", "b")]
    let one := (abiDecodeHeads errorBoundContract "data" ts (.name "data")).2
    ElabV2.listHeight [.declMemory (.named "bytes") "data" (some (.name "input")),
        .decl (.named "uint256") "a" (some (one 0)),
        .declMemory (.named "bytes") "b" (some (one 2))] <
      ElabV2.stmtHeight (.tupleDecl vs (.call "abi.decode" [.name "input", .tuple ts])) := by
  exact ElabV3.abiDecode_tupleDecl_height errorBoundContract "data"
    [.name "uint256", .name "uint256", .name "bytes"] (.name "input")
    [some (.named "uint256", "a"), none, some (.named "bytes", "b")]

/-- Inline slice views need no data capture. The component and complete
single-declaration output both strictly decrease the original decode height. -/
example (C : Contract) (a b c : RawExpr) :
    let d := RawExpr.call sliceViewName [a, b, c]
    let ts : List RawExpr := [.name "bytes"]
    let one := (abiDecodeHeads C "unused" ts d).2 0
    ElabCallHeight.height one < ElabCallHeight.height (.call "abi.decode" [d, .tuple ts]) ∧
      ElabV2.listHeight [.declMemory (.named "bytes") "out" (some one)] <
        ElabV2.stmtHeight (.tupleDecl [some (.named "bytes", "out")]
          (.call "abi.decode" [d, .tuple ts])) := by
  constructor
  · exact ElabV3.abiDecodeHeads_component_lt C "unused" [.name "bytes"]
      (.call sliceViewName [a, b, c]) 0
  · exact ElabV3.abiDecode_tupleDecl_height C "unused" [.name "bytes"]
      (.call sliceViewName [a, b, c]) [some (.named "bytes", "out")]

/-- Tuple assignment keeps a taller left-hand side unchanged: the height
bound is non-strict, even though its decoder request decreases. This is a
syntactic stress case, not an assertion that this left-hand side typechecks. -/
example :
    let l := RawExpr.call "f" [.call "f" [.call "f" [.call "f" [.name "x"]]]]
    let one := (abiDecodeHeads errorBoundContract "data" [.name "uint256"] (.name "data")).2 0
    let out := [RawStmt.declMemory (.named "bytes") "data" (some (.name "input")), .assign l one]
    let src := RawStmt.tupleAssign [some l] (.call "abi.decode" [.name "input", .tuple [.name "uint256"]])
    ElabV2.listHeight out ≤ ElabV2.stmtHeight src ∧
      ElabV2.listHeight out = ElabV2.stmtHeight src := by
  constructor
  · exact ElabV3.abiDecode_tupleAssign_height errorBoundContract "data" [.name "uint256"]
      (.name "input") [some (.call "f" [.call "f" [.call "f" [.call "f" [.name "x"]]]])]
  · rfl

-- Export checks expose the arbitrary FreshNames binder, not a default instance.
#check @ElabV3.fnPure_weighted_height_fresh
#check @ElabV3.fnPure_statement_call_height_fresh
#check @ElabV3.errorArgs_observed_height_fresh

/-- The three local passes really succeed on this nested block. Its own
expression list is empty, while its whole-statement height is positive; the
composition bound therefore also covers the retained child blocks. -/
example :
    let s : RawStmt := .block [.block [.eval [.num 7]]]
    s.mapExprsM (fnPure C0 []) = .ok s ∧
      bytesStmt C0 [] s = .ok s ∧
      s.mapExprsM (narrowPure C0 false []) = .ok s ∧
      s.exprs = [] ∧ 0 < ElabV2.stmtHeight s ∧
      ElabV2.stmtHeight s ≤ 2112 * ElabV2.stmtHeight s + 119 := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · decide
  · exact ElabV3.fnStmt_bytes_narrow_stmtHeight C0 [] [] [] false
      _ _ _ _ rfl rfl rfl

/-- The two passes before loop lowering succeed on the documented `forT`.
The existing actual-lowering equation supplies its output, rather than a
hypothesis about a substituted callback. The composed decrease is still a
local V2 fact, not the unfinished all-edge V3 result. -/
example :
    forT.mapExprsM (fnPure C0 []) = .ok forT ∧
      bytesStmt C0 [] forT = .ok forT ∧
      WellFoundedRelation.rel (ElabV2.rank C0 (.stmt blk) sc0)
        (ElabV2.rank C0 (.stmt forT) sc0) := by
  have hf : forT.mapExprsM (fnPure C0 []) = .ok forT := by
    simp [forT, RawStmt.mapExprsM, RawLoopSpec.mapM]
    rfl
  have hb : bytesStmt C0 [] forT = .ok forT := by
    simp [bytesStmt, forT, RawStmt.mapExprsM, RawLoopSpec.mapM]
    rfl
  refine ⟨hf, hb, ?_⟩
  apply ElabV3.rank_lowered_after_fnStmt_bytes C0 [] [] forT forT forT
    hf hb rfl none sc0 ([], 0) ([], 0) {} {} [blk] ?_ sc0 sc0 (.inl rfl) blk
      (List.mem_cons_self)
  change (((lowerLoops none [.forLoop {} [.eval []] none [] []]).run sc0).run
    ([], 0)).run {} = .ok (([blk], ([], 0)), {})
  rw [ElabAgree.lower_for_init_eval]
  rfl


/-- A nonzero weighting for power and slice-copy syntax loses its credit in
successful raw-slice bounds. This checks an instance of the output theorem,
not execution of a new slice input or decrease of its emitted prelude. -/
example (t : String) (b i j : RawExpr) (v : SliceView) (pre : List RawStmt)
    (h : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 1 else 0,
        ternary := 0, assignment := 0, compound := fun op => if op == .pow then 1 else 0,
        call := fun f => if f == "#sliceCopy" then 1 else 0, named := 0, tuple := 0 }
    ElabV3.exprPotential w (.binop .pow (.num 2) (.num 3)) = 1 ∧
      ElabV3.exprPotential w (.call "#sliceCopy" []) = 1 ∧
      ElabV3.exprPotential w v.off = 0 ∧ ElabV3.exprPotential w v.fin = 0 ∧
      ElabV3.exprPotential w v.len = 0 := by
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  exact ElabV3.inlineSliceOpen_raw_potential_zero _ rfl rfl rfl t b i j v pre h


/-- The fixed-primitive-row branch includes its nested copy loop in the
zero-expression-credit result. Fresh names, reached scope, state and memo are
arbitrary. This remains a successful-run instance, not a strict rank decrease. -/
example [FreshNames] (t : String) (b lo hi : RawExpr) (v : SliceView)
    (pre : List RawStmt)
    (hopen : inlineSliceOpen t (.call "#sliceRaw" [b, lo, hi]) = .ok (v, pre))
    (p : PrimTy) (n : Nat) (ws : List (String × Nat)) (j r : String)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy (.ref (.fixed (.prim p) n)) ws
      (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m')) :
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 1 else 0,
        ternary := 0, assignment := 0, compound := fun op => if op == .pow then 1 else 0,
        call := fun f => if f == "#sliceCopy" then 1 else 0, named := 0, tuple := 0 }
    ElabV3.exprPotential w (.binop .pow (.num 2) (.num 3)) = 1 ∧
      ElabV3.exprPotentials w (copy.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) = 0 ∧
      ElabV3.exprPotential w v.len = 0 := by
  dsimp only
  refine ⟨rfl, ?_⟩
  exact ElabV3.raw_sliceElementCopy_potential_zero _ rfl rfl rfl rfl rfl
    t b lo hi v pre hopen (.ref (.fixed (.prim p) n)) ws j r sc st st' m m' copy hcopy


/-- With three units reserved for slice-copy syntax, every statement in the
actual generated body has smaller local budget, for either opening form.
This does not cover the prelude or instantiate a complete knot rank. -/
example [FreshNames] (t : String) (view : RawExpr) (v : SliceView) (pre : List RawStmt)
    (hopen : inlineSliceOpen t view = .ok (v, pre))
    (T : RawTy) (L j r : String) (E : Ty) (ws : List (String × Nat))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m'))
    (s : RawStmt) (hs : s ∈ ElabAgree.sliceCopyBody v T L j r copy) :
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 2 else 0,
        ternary := 0, assignment := 0, compound := fun op => if op == .pow then 2 else 0,
        call := fun f => if f == "#sliceCopy" then 3 else 0, named := 0, tuple := 0 }
    ElabLoopMeasure.stmtCount s +
      ElabV3.exprPotentials w (s.flatMapDeep RawStmt.exprs) <
      ElabV3.exprPotential w (.call "#sliceCopy" [view]) := by
  dsimp only
  exact ElabV3.sliceCopyBody_member_budget_lt _ rfl rfl rfl rfl rfl (by decide)
    t view v pre hopen T L j r E ws sc st st' m m' copy hcopy s hs

/-- Binding the concrete bound `2 ** 3` adds no loop and retains at most its
v2 expression potential, even with positive atom and unary weights. -/
example (t base sfx : String) :
    let pre := (ElabSliceOpen.bindBound t base sfx
      (.binop .pow (.num 2) (.num 3)) #[]).2.toList
    ElabLoopMeasure.listCount pre = 0 ∧
      ElabV3.exprPotentials ElabV3.v2Weights
        (pre.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) ≤ 2 := by
  simpa [ElabLoopMeasure.listCount, ElabV3.exprPotentials, ElabV3.exprPotential,
    ElabV3.v2Weights] using ElabV3.bindBound_prelude_budget ElabV3.v2Weights
      t base sfx (.binop .pow (.num 2) (.num 3)) #[]

/-- The actual checked-power overflow payload carries no potential when
literal bytes and atoms have zero reserves; this does not bound its loop. -/
example (w : ElabV3.ExprWeights) (ha : w.atom = 0) (hb : w.call bytesLitName = 0) :
    ElabV3.exprPotential w (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat)) = 0 := by
  have h := ElabV3.bytesLit_potential_le w ((Semantics.encodePanic 0x11).map UInt8.toNat)
  simp only [ha, hb, Nat.zero_add] at h
  omega

/-- Negative literals are genuine capture atoms; their unary reserve cannot be
silently dropped from the general captured-potential bound. -/
example : ElabCaptureProof.CaptureAtom (.unop .neg (.num 7)) ∧
    ElabV3.exprPotential ElabV3.v2Weights (.unop .neg (.num 7)) = 2 := by
  constructor
  · exact Or.inl rfl
  · rfl

/-- The guarded power body is inhabited, including its nonempty panic payload.
This control uses a positive power reserve and zero generated-operation reserves. -/
example (n : Nat) (r i : String) :
    let ss := [
      RawStmt.decl (.named (tyName .uint n)) r (some (.num 1)),
      .ite (.binop .le (.num 2) (.num 1))
        [.assign (.name r) (.ternary (.binop .eqB (.num 3) (.num 0)) (.num 1) (.num 2))]
        [.ite (.binop .lt (.num 3) (.num 256)) []
           [.revertRaw (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat))],
         .decl (.named "uint") i (some (.num 0)),
         .whileLoop {} (.binop .lt (.name i) (.num 3))
           [.assign (.name r) (.binop .mul (.name r) (.num 2)),
            .assign (.name i) (.binop .add (.name i) (.num 1))]]]
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 2 else 0,
        ternary := 0, assignment := 0, compound := fun _ => 0,
        call := fun _ => 0, named := 0, tuple := 0 }
    ElabAgree.PowerBody (.num 2) (.num 3) ss ∧
      ElabLoopMeasure.listCount ss +
        ElabV3.exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
        ElabV3.exprPotential w (.binop .pow (.num 2) (.num 3)) := by
  dsimp only
  constructor
  · exact .intro n r i
  · have body := ElabAgree.PowerBody.intro (a := .num 2) (b := .num 3) n r i
    have count := body.loopCount
    have pot := ElabV3.powerBody_potential_zero
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 2 else 0,
        ternary := 0, assignment := 0, compound := fun _ => 0,
        call := fun _ => 0, named := 0, tuple := 0 }
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (.num 2) (.num 3) _ (Or.inl rfl) (Or.inl rfl) body
    rw [count, pot]
    decide

/-- A concrete successful forceArg run on a negative literal exercises the
production-run bound without an assumed success premise. -/
example [FreshNames] (C : Contract) (w : ElabV3.ExprWeights)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    ElabV3.exprPotential w (.unop .neg (.num 7)) ≤
      max w.unary (w.call bytesLitName) + w.atom := by
  exact ElabV3.forceArg_potential_le w C (.unop .neg (.num 7)) .uint
    sc st st m m ([], .unop .neg (.num 7)) rfl

/-- The selected power reserve pays for the actual captured guarded body under
both evaluation orders; successful capture and the exact body remain explicit. -/
example [FreshNames] (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (a b first last : RawExpr) (captured : SProg C × List RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss) :
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 2 else 0,
        ternary := 0, assignment := 0, compound := fun _ => 0,
        call := fun _ => 0, named := 0, tuple := 0 }
    ElabLoopMeasure.listCount ss +
      ElabV3.exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      ElabV3.exprPotential w (.binop .pow a b) := by
  exact ElabV3.powerBody_budget_lt_of_capture _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) C rc sc a b captured first last ss hout hpair hbody

/-- Zero addition credit makes scalar descent false, while the structural
component still decreases for both operands. -/
example : let w : ElabV3.ExprWeights :=
    { ElabV3.v2Weights with atom := 0, binary := fun _ => 0 }
    let a : RawExpr := .num 1
    let b : RawExpr := .num 2
    ¬ ElabV3.exprPotential w a < ElabV3.exprPotential w (.binop .add a b) ∧
    WellFoundedRelation.rel (ElabV3.exprPotential w a, a.nodes)
      (ElabV3.exprPotential w (.binop .add a b), (RawExpr.binop .add a b).nodes) ∧
    WellFoundedRelation.rel (ElabV3.exprPotential w b, b.nodes)
      (ElabV3.exprPotential w (.binop .add a b), (RawExpr.binop .add a b).nodes) := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · exact ElabV3.binary_operand_potential_nodes_lt _ _ _ _ _ (.inl rfl)
  · exact ElabV3.binary_operand_potential_nodes_lt _ _ _ _ _ (.inr rfl)

/-- Duplicated arguments of a zero-reserve call still descend structurally,
although scalar potential alone gives no strict decrease. -/
example : let w : ElabV3.ExprWeights :=
    { ElabV3.v2Weights with atom := 0, call := fun _ => 0 }
    let a : RawExpr := .num 7
    ¬ ElabV3.exprPotential w a < ElabV3.exprPotential w (.call "f" [a, a]) ∧
    WellFoundedRelation.rel (ElabV3.exprPotential w a, a.nodes)
      (ElabV3.exprPotential w (.call "f" [a, a]), (RawExpr.call "f" [a, a]).nodes) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  exact ElabV3.call_argument_potential_nodes_lt _ _ _ _ (by simp)

/-- The generic part theorem includes named calls with zero named/call reserves. -/
example : let w : ElabV3.ExprWeights :=
    { ElabV3.v2Weights with atom := 0, named := 0, call := fun _ => 0 }
    let a : RawExpr := .num 7
    let e : RawExpr := .named "f" ["x"] [a]
    ¬ ElabV3.exprPotential w a < ElabV3.exprPotential w e ∧
    WellFoundedRelation.rel (ElabV3.exprPotential w a, a.nodes)
      (ElabV3.exprPotential w e, e.nodes) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  exact ElabV3.part_potential_nodes_lt _ _ _ (by simp [RawExpr.parts])

/-- The selected power reserve also pays for each requested body statement;
actual successful capture and membership remain explicit conditions. -/
example [FreshNames] (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (a b first last : RawExpr) (captured : SProg C × List RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss)
    (s : RawStmt) (hs : s ∈ ss) :
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun op => if op == .pow then 2 else 0,
        ternary := 0, assignment := 0, compound := fun _ => 0,
        call := fun _ => 0, named := 0, tuple := 0 }
    ElabLoopMeasure.stmtCount s +
      ElabV3.exprPotentials w (s.flatMapDeep RawStmt.exprs) <
      ElabV3.exprPotential w (.binop .pow a b) := by
  exact ElabV3.powerBody_member_budget_lt_of_capture _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) C rc sc a b captured first last ss hout hpair hbody s hs

/-- Unannotated forced capture really returns the negative literal unchanged;
its nonzero unary reserve need not be discarded by the output bound. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    let w : ElabV3.ExprWeights := { ElabV3.v2Weights with atom := 0, unary := 7 }
    let e : RawExpr := .unop .neg (.num 3)
    (((forceArg C e none).run sc).run st).run m = .ok ((([], e), st), m) ∧
      ElabV3.exprPotential w e ≤ ElabV3.exprPotential w e := by
  dsimp only
  refine ⟨rfl, ?_⟩
  exact ElabV3.forceArg_potential_bound
    { ElabV3.v2Weights with atom := 0, unary := 7 } rfl C (.unop .neg (.num 3)) none
    sc st m ([], .unop .neg (.num 3)) st m rfl

/-- Identity operand hoisting supplies both output premises; the production
binary preparer still performs its real capture policy in either evaluation order. -/
example [FreshNames] (C : Contract) (w : ElabV3.ExprWeights) (hz : w.atom = 0) :
    ElabControlProof.Obs
      (hoistBinopWith C (fun e => pure ([], e)) .add (.num 2) (.num 3))
      (fun out => ElabV3.exprPotential w out.2 ≤
        ElabV3.exprPotential w (.binop .add (.num 2) (.num 3))) := by
  apply ElabV3.binop_output_potential w hz C
  · exact ElabControlProof.obs_pure (Nat.le_refl _)
  · exact ElabControlProof.obs_pure (Nat.le_refl _)

/-- Boolean negation bypasses narrow capture with state and memo unchanged;
the successful execution retains its nonzero unary potential. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    let w : ElabV3.ExprWeights := { ElabV3.v2Weights with atom := 0, unary := 7 }
    let e : RawExpr := .unop .not (.bool true)
    (((narrowCapture C e).run sc).run st).run m = .ok ((([], e), st), m) ∧
      ElabV3.exprPotential w e ≤ ElabV3.exprPotential w e := by
  dsimp only
  refine ⟨rfl, ?_⟩
  exact ElabV3.narrowCapture_potential_bound
    { ElabV3.v2Weights with atom := 0, unary := 7 } rfl C (.unop .not (.bool true))
    sc st m ([], .unop .not (.bool true)) st m rfl

/-- The actual block edge needs a structural tie-breaker beyond the assembled budget. -/
theorem block_budget_obstruction (w : ElabV3.ExprWeights) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)) :
    let μ := fun s : RawStmt => (sc0.callRank C0, ElabLoopMeasure.stmtCount s + ElabV3.exprPotentials w (s.flatMapDeep RawStmt.exprs))
    ElabAgree.Agree sc0 (knotF C0 k (.stmt (.block [.eval []])))
      (elabBranchWith C0 (fun s => k (.stmt s)) [.eval []]) ∧
      ¬ WellFoundedRelation.rel (μ (.eval [])) (μ (.block [.eval []])) := by
  refine ⟨ElabAgree.knotF_block C0 k [.eval []] sc0, ?_⟩
  simp [RawStmt.flatMapDeep, RawStmt.exprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount, ElabV3.exprPotentials]; decide
/-- The actual block arm selects only children with a smaller additive
statement rank, in precisely the branch reader used by `elabBranchWith`.
This covers arbitrary blocks and weights, not just the zero-budget witness. -/
theorem block_statementBudget_descent [FreshNames] (C : Contract)
    (w : ElabV3.ExprWeights) (sc : ElabScope) (ss : List RawStmt)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabAgree.Agree sc (knotF C k (.stmt (.block ss)))
      (elabBranchWith C (fun s => k (.stmt s)) ss) ∧
    ∀ child ∈ ss, WellFoundedRelation.rel
      (ElabV3.statementBudgetRank w C { sc with top := false } child)
      (ElabV3.statementBudgetRank w C sc (.block ss)) := by
  refine ⟨ElabAgree.knotF_block C k ss sc, ?_⟩
  intro child hc
  exact ElabV3.statementBudgetRank_child w C (ElabV2.callRank_branch C sc)
    (by simp [RawStmt.blocks]) hc

/-- The retained scalar-budget obstruction now strictly descends even when
all expression reserves are zero; structural weight pays for the block edge. -/
example :
    let w : ElabV3.ExprWeights :=
      { atom := 0, unary := 0, binary := fun _ => 0, ternary := 0,
        assignment := 0, compound := fun _ => 0, call := fun _ => 0,
        named := 0, tuple := 0 }
    WellFoundedRelation.rel
      (ElabV3.statementBudgetRank w C0 { sc0 with top := false } (.eval []))
      (ElabV3.statementBudgetRank w C0 sc0 (.block [.eval []])) := by
  exact ElabV3.statementBudgetRank_child _ C0 (b := [.eval []])
    (ElabV2.callRank_branch C0 sc0)
    (by simp [RawStmt.blocks]) (by simp)

/-- The production-capture budget permits positive reserves on every generated
operation, including ternary and multiplication. Power reserve ten pays for
the body budget eight and its one loop, in either evaluation order. -/
example [FreshNames] (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (a b first last : RawExpr) (captured : SProg C × List RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss) :
    let w : ElabV3.ExprWeights :=
      { atom := 1, unary := 1, binary := fun op => if op == .pow then 10 else 1,
        ternary := 1, assignment := 1, compound := fun _ => 1,
        call := fun _ => 1, named := 1, tuple := 1 }
    ElabLoopMeasure.listCount ss +
      ElabV3.exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      ElabV3.exprPotential w (.binop .pow a b) := by
  exact ElabV3.powerBody_budget_lt_of_capture_general _ (by decide)
    C rc sc a b captured first last ss hout hpair hbody

/-- The production power helper selects generated bodies below this budget.
Operand and binary-fallback agreement remain separate obligations; this is
conditional callback agreement, not complete knot stability or prelude descent. -/
theorem hoist_pow_agree_of_bodyBudget [FreshNames] (C : Contract)
    (w : ElabV3.ExprWeights)
    (reserve : 1 + ElabV3.powerBodyPotentialBudget w < w.binary .pow)
    (rc rd : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (ha : ElabAgree.Agree sc (rc.hoist a) (rd.hoist a))
    (hb : ElabAgree.Agree sc (rc.hoist b) (rd.hoist b))
    (hbin : ElabAgree.Agree sc (rc.hoistBinop .pow a b) (rd.hoistBinop .pow a b))
    (hbody : ∀ ss, ElabLoopMeasure.listCount ss +
      ElabV3.exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      ElabV3.exprPotential w (.binop .pow a b) →
      ElabAgree.Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    ElabAgree.Agree sc (hoistWith C rc (.binop .pow a b))
      (hoistWith C rd (.binop .pow a b)) := by
  apply ElabAgree.hoistWith_pow_agree C rc rd sc a b ha hb hbin
  intro captured first last ss hout hpair
  dsimp only
  intro hp
  exact hbody ss (ElabV3.powerBody_budget_lt_of_capture_general w reserve
    C rc sc a b captured first last ss hout hpair hp)

/-- The actual source-loop arm selects its lowering block. A loop reserve
larger than the introduced boolean pays for this edge with arbitrary expression
weights. This does not assert descent for the synthetic reverse callback. -/
theorem for_lowering_loopBudget_descent (w : ElabV3.ExprWeights)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)) :
    ElabAgree.Agree sc0 (knotF C0 k (.stmt forT))
      (elabStmtsPWith C0 (fun s => k (.stmt s)) [blk]) ∧
    WellFoundedRelation.rel
      (ElabV3.statementLoopBudgetRank (w.atom + 1) w C0 sc0 blk)
      (ElabV3.statementLoopBudgetRank (w.atom + 1) w C0 sc0 forT) := by
  refine ⟨ElabAgree.knotF_for_init_eval C0 k sc0, ?_⟩
  apply Prod.Lex.right
  apply Prod.Lex.left
  simp [forT, blk, eS,
    ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs,
    ElabV3.exprPotentials, ElabV3.exprPotential]
  exact Nat.lt_succ_self _

/-- The same positive loop reserve supports the actual block arm, including
its branch reader. Thus loop lowering does not lose arbitrary child descent. -/
theorem block_loopBudget_descent [FreshNames] (C : Contract)
    (loopCost : Nat) (hloop : 0 < loopCost) (w : ElabV3.ExprWeights)
    (sc : ElabScope) (ss : List RawStmt)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabAgree.Agree sc (knotF C k (.stmt (.block ss)))
      (elabBranchWith C (fun s => k (.stmt s)) ss) ∧
    ∀ child ∈ ss, WellFoundedRelation.rel
      (ElabV3.statementLoopBudgetRank loopCost w C { sc with top := false } child)
      (ElabV3.statementLoopBudgetRank loopCost w C sc (.block ss)) := by
  refine ⟨ElabAgree.knotF_block C k ss sc, ?_⟩
  intro child hc
  exact ElabV3.statementLoopBudgetRank_child loopCost hloop w C
    (ElabV2.callRank_branch C sc) (by simp [RawStmt.blocks]) hc

/-- Every statement selected by the production power body is below the
source budget at the same loop cost used for source lowering. Operand and
fallback agreement, and capture preludes, are still separate obligations. -/
theorem hoist_pow_agree_of_loopBudget [FreshNames] (C : Contract)
    (loopCost : Nat) (w : ElabV3.ExprWeights)
    (reserve : loopCost + ElabV3.powerBodyPotentialBudget w < w.binary .pow)
    (rc rd : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (ha : ElabAgree.Agree sc (rc.hoist a) (rd.hoist a))
    (hb : ElabAgree.Agree sc (rc.hoist b) (rd.hoist b))
    (hbin : ElabAgree.Agree sc (rc.hoistBinop .pow a b) (rd.hoistBinop .pow a b))
    (hbody : ∀ ss, (∀ s ∈ ss, loopCost * ElabLoopMeasure.stmtCount s +
      ElabV3.exprPotentials w (s.flatMapDeep RawStmt.exprs) <
      ElabV3.exprPotential w (.binop .pow a b)) →
      ElabAgree.Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    ElabAgree.Agree sc (hoistWith C rc (.binop .pow a b))
      (hoistWith C rd (.binop .pow a b)) := by
  apply ElabAgree.hoistWith_pow_agree C rc rd sc a b ha hb hbin
  intro captured first last ss hout hpair
  dsimp only
  intro hp
  apply hbody ss
  intro s hs
  exact Nat.lt_of_le_of_lt (ElabV3.stmt_loopBudget_le_list loopCost w ss s hs)
    (ElabV3.powerBody_loopBudget_lt_of_capture loopCost w reserve
      C rc sc a b captured first last ss hout hpair hp)

/-- The actual slice-copy arm selects body statements below the same weighted
loop budget. Both view-opening forms are covered; the producer's existing
shape checks and the separate opening-prelude agreement remain intact. -/
theorem hoist_sliceCopy_agree_of_loopBudget [FreshNames] (C : Contract)
    (loopCost : Nat) (w : ElabV3.ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hsub : w.binary .sub = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (reserve : loopCost * 2 < w.call "#sliceCopy")
    (rc rd : ElabRec C) (sc : ElabScope) (view : RawExpr)
    (hpre : ∀ t opened, ElabAgree.Out sc (freshCapture "mv") t →
      inlineSliceOpen (toString t) view = .ok opened →
      ElabAgree.Agree sc (rc.elabStmtsP opened.2) (rd.elabStmtsP opened.2))
    (hbody : ∀ ss, (∀ s ∈ ss, loopCost * ElabLoopMeasure.stmtCount s +
      ElabV3.exprPotentials w (s.flatMapDeep RawStmt.exprs) <
      ElabV3.exprPotential w (.call "#sliceCopy" [view])) →
      ElabAgree.Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    ElabAgree.Agree sc (hoistWith C rc (.call "#sliceCopy" [view]))
      (hoistWith C rd (.call "#sliceCopy" [view])) := by
  apply ElabAgree.hoistWith_sliceCopy_agree C rc rd sc view hpre
  intro t opened P Γ E p L j r copy hopen ht hP hΓ hsynth hL hj hr
  dsimp only
  intro hws hout
  obtain ⟨st, m, st', m', hrun⟩ := hout
  apply hbody
  intro s hs
  exact Nat.lt_of_le_of_lt (ElabV3.stmt_loopBudget_le_list loopCost w _ s hs)
    (ElabV3.sliceCopyBody_loopBudget_lt loopCost w ha hu hsub hlt had reserve
      (toString t) view opened.1 opened.2 hopen _ (toString L) (toString j)
      (toString r) E (exprShape C Γ (.name opened.1.base)) sc st st' m m' copy hrun)

/-- The two generated-body reserves are simultaneously satisfiable at loop
cost two, even with a nonzero ternary reserve. This is a local budget witness,
not a choice of weights proved adequate for every elaborator arm. -/
example : ∃ w : ElabV3.ExprWeights,
    w.atom = 0 ∧ w.unary = 0 ∧ w.binary .sub = 0 ∧ w.binary .lt = 0 ∧
    w.binary .add = 0 ∧ w.ternary = 1 ∧
    2 + ElabV3.powerBodyPotentialBudget w < w.binary .pow ∧
    2 * 2 < w.call "#sliceCopy" := by
  refine ⟨{
    atom := 0, unary := 0, binary := fun op => if op == .pow then 5 else 0,
    ternary := 1, assignment := 1, compound := fun _ => 0,
    call := fun f => if f == "#sliceCopy" then 5 else 0, named := 0, tuple := 0 }, ?_⟩
  decide

/-- Named-call arguments occur in two roots but are charged only by the maximum. -/
example (loopCost : Nat) (w : ElabV3.ExprWeights) (C : Contract)
    (sc : ElabScope) (f : String) (args : List RawExpr) :
    (ElabV3.statementCallBudgetRank loopCost w C sc (.call (.name f) args)).2.1 =
      max w.atom (w.call f + ElabV3.exprPotentials w args) := by
  simp [ElabV3.statementCallBudgetRank, ElabV3.statementCallExprs,
    RawStmt.flatMapDeep, RawStmt.exprs, ElabLoopMeasure.stmtCount,
    ElabV3.exprPotentials, ElabV3.exprPotential] <;> omega

/-- The actual block arm preserves child descent after adding named-call roots. -/
theorem block_callBudget_descent [FreshNames] (C : Contract)
    (loopCost : Nat) (w : ElabV3.ExprWeights) (sc : ElabScope) (ss : List RawStmt)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabAgree.Agree sc (knotF C k (.stmt (.block ss)))
      (elabBranchWith C (fun s => k (.stmt s)) ss) ∧
    ∀ child ∈ ss, WellFoundedRelation.rel
      (ElabV3.statementCallBudgetRank loopCost w C { sc with top := false } child)
      (ElabV3.statementCallBudgetRank loopCost w C sc (.block ss)) := by
  refine ⟨ElabAgree.knotF_block C k ss sc, ?_⟩
  intro child hc
  exact ElabV3.statementCallBudgetRank_child loopCost w C
    (ElabV2.callRank_branch C sc) (by simp [RawStmt.blocks]) hc

/-- The exact power template has no named statement calls, so its potential is unchanged. -/
example (w : ElabV3.ExprWeights) (a b : RawExpr) (ss : List RawStmt)
    (hbody : ElabAgree.PowerBody a b ss) :
    ElabV3.exprPotentials w (ss.flatMap (RawStmt.flatMapDeep ElabV3.statementCallExprs)) =
      ElabV3.exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) := by
  cases hbody
  simp [RawStmt.flatMapDeep, ElabV3.statementCallExprs]

/-- Unrelated siblings contribute a maximum, not the sum of their reserves. -/
example : (ElabV3.statementCallBudgetRank 0
    { ElabV3.v2Weights with atom := 0, unary := 20, call := fun _ => 10 }
    C0 sc0 (.block [.eval [.unop .not (.bool true)], .call (.name "f") []])).2.1 = 20 := by
  simp [ElabV3.statementCallBudgetRank, RawStmt.flatMapDeep, ElabV3.statementCallExprs,
    RawStmt.exprs, ElabV3.exprPotentials, ElabV3.exprPotential]

/-- The actual array arm selects only statements below its input potential;
type checking and fresh-name selection retain their production behavior. -/
theorem array_callBudget_agree [FreshNames] (C : Contract)
    (loopCost : Nat) (w : ElabV3.ExprWeights)
    (reserve : w.unary + w.atom < w.call "#array")
    (rc rd : ElabRec C) (sc : ElabScope) (args : List RawExpr)
    (hbody : ∀ T x,
      (∀ s ∈ ElabAgree.inlineArrayBody T args x,
        (ElabV3.statementCallBudgetRank loopCost w C sc s).2.1 <
          ElabV3.exprPotential w (.call "#array" args)) →
      ElabAgree.Agree sc (rc.elabStmtsP (ElabAgree.inlineArrayBody T args x))
        (rd.elabStmtsP (ElabAgree.inlineArrayBody T args x))) :
    ElabAgree.Agree sc (hoistWith C rc (.call "#array" args))
      (hoistWith C rd (.call "#array" args)) := by
  apply ElabAgree.hoistWith_array_agree
  intro Γ T x hΓ hT hx
  apply hbody
  intro s hs
  exact ElabV3.arrayWritten_callBudget_lt loopCost w reserve C sc T args _ s hs

/-- Successful bytes recognition exposes precisely the bounded allocation and
writes; this does not assert agreement for unrecognized calls. -/
theorem bytes_callBudget_agree [FreshNames] (C : Contract)
    (loopCost : Nat) (w : ElabV3.ExprWeights) (f : String)
    (reserve : w.unary + w.atom < w.call f)
    (rc rd : ElabRec C) (sc : ElabScope) (args : List RawExpr) (bs : List Nat)
    (hb : (RawExpr.call f args).bytesLit? = some bs)
    (hbody : ∀ x,
      (∀ s ∈ ElabAgree.bytesLiteralBody bs x,
        (ElabV3.statementCallBudgetRank loopCost w C sc s).2.1 <
          ElabV3.exprPotential w (.call f args)) →
      ElabAgree.Agree sc (rc.elabStmtsP (ElabAgree.bytesLiteralBody bs x))
        (rd.elabStmtsP (ElabAgree.bytesLiteralBody bs x))) :
    ElabAgree.Agree sc (hoistWith C rc (.call f args))
      (hoistWith C rd (.call f args)) := by
  apply ElabAgree.hoistWith_bytesLiteral_agree C rc rd sc f args bs hb
  intro x hx
  apply hbody
  intro s hs
  exact ElabV3.bytesWritten_callBudget_lt loopCost w f reserve C sc args bs _ s hs

/-- Literal reserves coexist with the retained power and slice-copy reserves.
This witness covers these body budgets only, not the unfinished all-call rank. -/
example : ∃ w : ElabV3.ExprWeights,
    w.atom = 0 ∧ w.unary = 0 ∧ w.binary .sub = 0 ∧ w.binary .lt = 0 ∧
    w.binary .add = 0 ∧ w.ternary = 1 ∧
    2 + ElabV3.powerBodyPotentialBudget w < w.binary .pow ∧
    2 * 2 < w.call "#sliceCopy" ∧
    w.unary + w.atom < w.call "#array" ∧
    w.unary + w.atom < w.call bytesLitName := by
  refine ⟨{
    atom := 0, unary := 0,
    binary := fun op => if op == .pow then 6 else 0,
    ternary := 1, assignment := 1, compound := fun _ => 0,
    call := fun f => if f == "#sliceCopy" then 5 else 1, named := 0, tuple := 0 }, ?_⟩
  decide

/-- Each selected statement in the exact power template is below the power
on its captured operands. This consumes the atom-level list bound separately
from the raw-input capture theorem; capture preludes remain outside the claim. -/
example (w : ElabV3.ExprWeights)
    (reserve : 1 + ElabV3.powerBodyPotentialBudget w < w.binary .pow)
    (C : Contract) (sc : ElabScope) (a b : RawExpr) (ss : List RawStmt)
    (ha : ElabCaptureProof.CaptureAtom a) (hb : ElabCaptureProof.CaptureAtom b)
    (hbody : ElabAgree.PowerBody a b ss) :
    ∀ s ∈ ss, (ElabV3.statementBudgetRank w C sc s).2.1 <
      ElabV3.exprPotential w (.binop .pow a b) := by
  intro s hs
  exact Nat.lt_of_le_of_lt (ElabV3.stmt_budget_le_list w ss s hs)
    (ElabV3.powerBody_budget_lt_of_atoms w reserve a b ss ha hb hbody)

/-- The actual short-circuit producer consumes the selected-statement bound.
Left-hoist agreement and its output invariant remain explicit obligations. -/
theorem shortCircuit_callBudget_agree [FreshNames] (C : Contract)
    (loopCost : Nat) (w : ElabV3.ExprWeights) (op : BinOp)
    (reserve : w.unary + w.atom < w.binary op)
    (rc rd : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (hshort : op.shortCircuits = true)
    (ha : ElabAgree.Agree sc (rc.hoist a) (rd.hoist a))
    (houtput : ∀ captured, ElabAgree.Out sc (rc.hoist a) captured →
      ElabV3.exprPotential w captured.2 ≤ ElabV3.exprPotential w a)
    (hbody : ∀ captured fresh,
      ElabAgree.Out sc (rc.hoist a) captured →
      ElabAgree.Out sc (freshCapture "se") fresh →
      let x := toString fresh
      let body := [RawStmt.decl (.named "bool") x (some captured.2),
        .ite (if op == .and then .name x else .unop .not (.name x))
          [.assign (.name x) b] []]
      (∀ s ∈ body, (ElabV3.statementCallBudgetRank loopCost w C sc s).2.1 <
        ElabV3.exprPotential w (.binop op a b)) →
      ElabAgree.Agree sc (rc.elabStmtsP body) (rd.elabStmtsP body)) :
    ElabAgree.Agree sc (hoistWith C rc (.binop op a b))
      (hoistWith C rd (.binop op a b)) := by
  apply ElabAgree.hoistWith_shortCircuit_agree C rc rd sc op a b hshort ha
  intro captured fresh hout hfresh
  apply hbody captured fresh hout hfresh
  intro s hs
  exact ElabV3.shortCircuitWritten_callBudget_lt loopCost w op reserve C sc a
    captured.2 b (toString fresh) (houtput captured hout) s hs

/-- The literal and generated-loop reserves also permit both short-circuit
reserves. This remains a local consistency witness, not a complete rank. -/
example : ∃ w : ElabV3.ExprWeights,
    w.atom = 0 ∧ w.unary = 0 ∧ w.binary .sub = 0 ∧ w.binary .lt = 0 ∧
    w.binary .add = 0 ∧ w.ternary = 1 ∧
    2 + ElabV3.powerBodyPotentialBudget w < w.binary .pow ∧
    2 * 2 < w.call "#sliceCopy" ∧
    w.unary + w.atom < w.call "#array" ∧
    w.unary + w.atom < w.call bytesLitName ∧
    w.unary + w.atom < w.binary .and ∧ w.unary + w.atom < w.binary .or := by
  refine ⟨{
    atom := 0, unary := 0,
    binary := fun op => if op == .pow then 6 else if op == .and || op == .or then 1 else 0,
    ternary := 1, assignment := 1, compound := fun _ => 0,
    call := fun f => if f == "#sliceCopy" then 5 else 1, named := 0, tuple := 0 }, ?_⟩
  decide


/-- The struct arm's primitive/reference prepass and unchanged-argument final
list share one reserve. Threaded IR capture outputs remain a separate obligation. -/
example (loopCost : Nat) (w : ElabV3.ExprWeights) (f : String)
    (reserve : w.unary + w.atom < w.call f) (C : Contract) (sc : ElabScope)
    (args : List RawExpr) (x : String) :
    (∀ a ∈ args, ∀ T : RawTy, ∀ s : RawStmt,
      s = .decl T x (some a) ∨ s = .declMemory T x (some a) →
      (ElabV3.statementCallBudgetRank loopCost w C sc s).2.1 <
        ElabV3.exprPotential w (.call f args)) ∧
    (∀ s ∈ RawStmt.declMemory (.named f) x none ::
      ((C.structFields f).zip args).map (fun ((g, _), a) =>
        RawStmt.assign (.field (.name x) g) a),
      (ElabV3.statementCallBudgetRank loopCost w C sc s).2.1 <
        ElabV3.exprPotential w (.call f args)) := by
  constructor
  · intro a ha T s hs
    exact ElabV3.structInput_callBudget_lt loopCost w f (by omega) C sc args a ha T x s hs
  · intro s hs
    exact ElabV3.structWritten_callBudget_lt loopCost w f reserve C sc
      (C.structFields f) args x s hs


/-- The actual reason-preserving helper site consumes requirement credit.
No claim is made here about the earlier preprocessing or hoist outputs. -/
example [FreshNames] (C : Contract) (loopCost : Nat) (w : ElabV3.ExprWeights)
    (reserve : 0 < w.ternary) (sc : ElabScope) (c m : RawExpr) (child : RawStmt)
    (hsite : ElabAgree.Stmt1Site C sc (.requireReason c m) (.stmt1 child)) :
    WellFoundedRelation.rel (ElabV3.requirementRank loopCost w C sc child)
      (ElabV3.requirementRank loopCost w C sc (.requireReason c m)) := by
  cases hsite <;> simp_all
  exact ElabV3.requirementRank_reason loopCost w reserve C sc _ _

/-- Both frame-sensitive message helper sites decrease; their actual routing
conditions are retained by Stmt1Site rather than replaced by a frame assumption. -/
example [FreshNames] (C : Contract) (loopCost : Nat) (w : ElabV3.ExprWeights)
    (reserve : 0 < w.ternary) (sc : ElabScope) (c : RawExpr) (m : String)
    (child : RawStmt)
    (hsite : ElabAgree.Stmt1Site C sc (.requireMsg c m) (.stmt1 child)) :
    WellFoundedRelation.rel (ElabV3.requirementRank loopCost w C sc child)
      (ElabV3.requirementRank loopCost w C sc (.requireMsg c m)) := by
  cases hsite <;> simp_all
  all_goals first
    | exact ElabV3.requirementRank_message loopCost w reserve C sc _ _ _ (.inl rfl)
    | exact ElabV3.requirementRank_message loopCost w reserve C sc _ _ _ (.inr rfl)

/-- A block still strictly dominates each selected child under requirement
credit, without requiring positive loop or expression reserves. -/
example (C : Contract) (loopCost : Nat) (w : ElabV3.ExprWeights)
    (sc : ElabScope) (ss : List RawStmt) (child : RawStmt) (h : child ∈ ss) :
    WellFoundedRelation.rel (ElabV3.requirementRank loopCost w C sc child)
      (ElabV3.requirementRank loopCost w C sc (.block ss)) := by
  exact ElabV3.requirementRank_child loopCost w C (.inl rfl)
    (by simp [RawStmt.blocks]) h


/-- The selected signed wrapping-add call-shaped output routes to stmtP.
Its assigned RHS fits the operator-root reserve; installing that root in the
full statement rank and proving the original-input invariant remain open. -/
example [FreshNames] (C : Contract) (w : ElabV3.ExprWeights) (loopCost : Nat)
    (sc : ElabScope) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (hctx : ElabAgree.Out sc ctx Γ)
    (typed : intTyOf C Γ (.binop .addW a b) = some (.int, n))
    (hwrap : ElabAgree.Out sc
      (ElabM.lift (narrowWrapNode C sc.unchecked Γ (.binop .addW a b))) out)
    (hcall : (out matches .call ..) = true)
    (reserve : w.call (tyName .int n) + max (w.binary .addW) (w.binary .subW) +
      w.call "uint" + w.atom < w.compound .addW) :
    ElabAgree.Stmt1Site C sc (.opAssign .addW a b) (.stmtP (.assign a out)) ∧
    (ElabV3.statementCallBudgetRank loopCost w C sc (.assign a out)).2.1 <
      ElabV3.exprPotential w (.opAssign .addW a b) := by
  refine ⟨.opAssignP rfl (by decide) hctx hwrap ?_, ?_⟩
  · cases out <;> simpa using hcall
  · obtain ⟨st, memo, st', memo', run⟩ := hwrap
    have success := ElabControlProof.obs_lift (fun _ h => h) sc st memo out st' memo' run
    have bound := ElabV3.narrowWrapNode_addW_potential w C sc.unchecked Γ a b out n typed success
    simp only [ElabV3.statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, ElabV3.statementCallExprs, RawStmt.exprs,
      ElabV3.exprPotentials, ElabV3.exprPotential, List.append_nil] <;> omega


/-- Uniform call credit satisfies the signed-add cast reserve at every width
alongside the retained local loop/literal/requirement reserves. Other rank
obligations are not asserted by this finite consistency witness. -/
example : ∃ w : ElabV3.ExprWeights,
    w.atom = 0 ∧ w.unary = 0 ∧ w.ternary = 1 ∧
    w.binary .sub = 0 ∧ w.binary .lt = 0 ∧ w.binary .add = 0 ∧
    2 + ElabV3.powerBodyPotentialBudget w < w.binary .pow ∧
    4 < w.call "#sliceCopy" ∧ (∀ f, 1 + w.unary + w.atom < w.call f) ∧
    w.unary + w.atom < w.binary .and ∧ w.unary + w.atom < w.binary .or ∧
    ∀ n, w.call (tyName .int n) + max (w.binary .addW) (w.binary .subW) +
      w.call "uint" + w.atom < w.compound .addW := by
  refine ⟨{
    atom := 0, unary := 0,
    binary := fun op => if op == .pow then 10 else if op == .and || op == .or then 1 else 0,
    ternary := 1, assignment := 1, compound := fun _ => 13,
    call := fun _ => 6, named := 0, tuple := 0 },
    rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, ?_, by decide, by decide, ?_⟩ <;>
    intro _ <;> dsimp <;> decide

/-- The selected signed wrapping-subtraction call-shaped output routes to stmtP.
Its assigned RHS fits the operator-root reserve; installing that root in the
full statement rank and proving the original-input invariant remain open. -/
example [FreshNames] (C : Contract) (w : ElabV3.ExprWeights) (loopCost : Nat)
    (sc : ElabScope) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (hctx : ElabAgree.Out sc ctx Γ)
    (typed : intTyOf C Γ (.binop .subW a b) = some (.int, n))
    (hwrap : ElabAgree.Out sc
      (ElabM.lift (narrowWrapNode C sc.unchecked Γ (.binop .subW a b))) out)
    (hcall : (out matches .call ..) = true)
    (reserve : w.call (tyName .int n) + max (w.binary .addW) (w.binary .subW) +
      w.call "uint" + w.atom < w.compound .subW) :
    ElabAgree.Stmt1Site C sc (.opAssign .subW a b) (.stmtP (.assign a out)) ∧
    (ElabV3.statementCallBudgetRank loopCost w C sc (.assign a out)).2.1 <
      ElabV3.exprPotential w (.opAssign .subW a b) := by
  refine ⟨.opAssignP rfl (by decide) hctx hwrap ?_, ?_⟩
  · cases out <;> simpa using hcall
  · obtain ⟨st, memo, st', memo', run⟩ := hwrap
    have success := ElabControlProof.obs_lift (fun _ h => h) sc st memo out st' memo' run
    have bound := ElabV3.narrowWrapNode_subW_potential w C sc.unchecked Γ a b out n typed success
    simp only [ElabV3.statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, ElabV3.statementCallExprs, RawStmt.exprs,
      ElabV3.exprPotentials, ElabV3.exprPotential, List.append_nil] <;> omega


/-- Uniform call credit satisfies the signed-add/subtract cast reserves at every width
alongside the retained local loop/literal/requirement reserves. Other rank
obligations are not asserted by this finite consistency witness. -/
example : ∃ w : ElabV3.ExprWeights,
    w.atom = 0 ∧ w.unary = 0 ∧ w.ternary = 1 ∧
    w.binary .sub = 0 ∧ w.binary .lt = 0 ∧ w.binary .add = 0 ∧
    2 + ElabV3.powerBodyPotentialBudget w < w.binary .pow ∧
    4 < w.call "#sliceCopy" ∧ (∀ f, 1 + w.unary + w.atom < w.call f) ∧
    w.unary + w.atom < w.binary .and ∧ w.unary + w.atom < w.binary .or ∧
    ∀ n, w.call (tyName .int n) + max (w.binary .addW) (w.binary .subW) +
      w.call "uint" + w.atom < min (w.compound .addW) (w.compound .subW) := by
  refine ⟨{
    atom := 0, unary := 0,
    binary := fun op => if op == .pow then 10 else if op == .and || op == .or then 1 else 0,
    ternary := 1, assignment := 1, compound := fun _ => 13,
    call := fun _ => 6, named := 0, tuple := 0 },
    rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, ?_, by decide, by decide, ?_⟩ <;>
    intro _ <;> dsimp <;> decide

/-- The generated tuple ternary branch decreases for arbitrary targets;
no bound on target size or potential is imposed. -/
example (loopCost : Nat) (w : ElabV3.ExprWeights) (h : 0 < w.ternary)
    (C : Contract) (sc : ElabScope) (ts : List (Option RawExpr)) (c a b : RawExpr) :
    WellFoundedRelation.rel
      (ElabV3.tupleBudgetRank loopCost w C sc (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
      (ElabV3.tupleBudgetRank loopCost w C sc (.tupleAssign ts (.ternary c a b))) :=
  ElabV3.tupleBudgetRank_ternary loopCost w h C sc ts c a b

/-- The same component keeps every block child, with no positivity assumption. -/
example (loopCost : Nat) (w : ElabV3.ExprWeights) (C : Contract) (sc : ElabScope)
    (s child : RawStmt) (b : List RawStmt) (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (ElabV3.tupleBudgetRank loopCost w C sc child)
      (ElabV3.tupleBudgetRank loopCost w C sc s) :=
  ElabV3.tupleBudgetRank_child loopCost w C (.inl rfl) hb hc

example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (op : BinOp)
    (a b out : RawExpr) (n : Nat) (hop : op = .addW ∨ op = .subW)
    (hctx : ElabAgree.Out sc ctx Γ) (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (hw : ElabAgree.Out sc (ElabM.lift (narrowWrapNode C sc.unchecked Γ (.binop op a b))) out)
    (hc : (out matches .call ..) = true) :
    ElabAgree.Stmt1Site C sc (.opAssign op a b) (.stmtP (.assign a out)) ∧
    WellFoundedRelation.rel (ElabV3.compoundBudgetRank 2 ElabV3.signedCompoundWeights C sc (.assign a out))
      (ElabV3.compoundBudgetRank 2 ElabV3.signedCompoundWeights C sc (.opAssign op a b)) := by
  refine ⟨.opAssignP rfl ?_ hctx hw ?_, ?_⟩
  · rcases hop with rfl | rfl <;> decide
  · cases out <;> simpa using hc
  · obtain ⟨st, memo, st', memo', run⟩ := hw
    exact ElabV3.compoundBudgetRank_signed 2 C sc Γ op a b out n hop typed
      (ElabControlProof.obs_lift (fun _ h => h) sc st memo out st' memo' run)

end Solidity.Examples.ElabTotalMeasureV3
