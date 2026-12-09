import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Correctness.Elab.CallValueCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-!
# Actual callback boundary of the elaborator knot

These equations concern the bodies of `knotF`, before any measure cut. They
assert neither stability of the knot nor a decrease for every recursive call.
-/
namespace Solidity.ElabAgree

open Semantics
open ElabCallHeight (implicitByteCast_height)

private theorem byteBind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (run : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases run
  | ok a => exact ⟨a, rfl, run⟩

section FunctionPreprocessing

open ElabV3 (primitive_cast_height encodeCallActual_height mapM_height_limit call_cost_le
  bytes24_cost_le)

variable [FreshNames]

/-- The actual external receiver has smaller weighted height than its member.
The special spelling `this` becomes the equally high self-address leaf. -/
private theorem extMember_height {C : Contract} {Γ : ECtx} {e r : RawExpr} {g : String}
    (h : extMember? C Γ e = some (r, g)) :
    ElabCallHeight.height r < ElabCallHeight.height e := by
  apply ElabV3.FreshBounds.extMember_height <;> assumption

/-- Member preprocessing adds at most three levels over the actual recursive
outputs. No bound on unrelated smaller-node expressions is assumed. -/
private theorem fnPure_field_limit (C : Contract) (Γ : ECtx) (e out : RawExpr) (m : String)
    (lim : Nat)
    (he : ∀ b, fnPure C Γ e = .ok b → ElabCallHeight.height b ≤ lim)
    (hr : ∀ r g, (extMember? C Γ e = some (r, g) ∨
        extMember? C Γ (.field e m) = some (r, g)) → ∀ b,
      fnPure C Γ r = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ lim + 3 := by
  apply ElabV3.FreshBounds.fnPure_field_limit <;> assumption

/-- An ABI argument's optional fixed-byte marker adds two levels after
preprocessing the actual successful conversion, not every smaller expression. -/
private theorem fnPure_encodeArg_limit (C : Contract) (Γ : ECtx) (T : String)
    (a out : RawExpr) (lim : Nat)
    (ih : ∀ a', encodeCallArg C Γ T a = .ok a' → ∀ b,
      fnPure C Γ a' = .ok b → ElabCallHeight.height b ≤ lim)
    (h : (do
      let a' ← encodeCallArg C Γ T a
      let lowered ← fnPure C Γ a'
      if ((rawFnTyOfExpr? C Γ a').bind fnParts?).any (fun (x : List String × List String × Bool) => x.2.2) then
        return RawExpr.call "bytes24" [lowered]
      return lowered) = .ok out) : ElabCallHeight.height out ≤ lim + 2 := by
  apply ElabV3.FreshBounds.fnPure_encodeArg_limit <;> assumption

/-- The member arm consumes a height-based structural induction hypothesis.
It only instantiates that hypothesis at its operand or actual receiver. -/
private theorem fnPure_field_height_step (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (m : String) (k : Nat) (hk : 3 ≤ k)
    (ih : ∀ a, a.nodes < (RawExpr.field e m).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ k * ElabCallHeight.height (.field e m) := by
  apply ElabV3.FreshBounds.fnPure_field_height_step <;> assumption

/-- Every inserted ABI argument cast has a recognized primitive conversion name. -/
private theorem encodeCallArg_primitive {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    out = a ∨ (out = .call T [a] ∧
      ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address")) := by
  apply ElabV3.FreshBounds.encodeCallArg_primitive <;> assumption

/-- Successful implicit ABI conversion adds at most two height levels. -/
private theorem encodeCallArg_height {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height a + 2 := by
  rcases encodeCallArg_primitive h with rfl | ⟨rfl, hp⟩
  · omega
  · exact primitive_cast_height T a hp

/-- The ABI call consumes only smaller nodes within its actual input-height
allowance, including successful implicit conversions. -/
private theorem fnPure_encodeCall_limit (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (lim : Nat)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes →
      ElabCallHeight.height a ≤ ElabCallHeight.heights (head :: args) + 2 → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ lim + 11 := by
  apply ElabV3.FreshBounds.fnPure_encodeCall_limit C Γ ⟨encodeCallArg_height, ElabV3.encodeCallActual_height⟩ <;> assumption

/-- The actual ABI call branch satisfies height induction, including casts. -/
private theorem fnPure_encodeCall_height_step (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (k : Nat) (hk : 6 ≤ k)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ k * ElabCallHeight.height (.call f (head :: args)) := by
  apply ElabV3.FreshBounds.fnPure_encodeCall_height_step C Γ ⟨encodeCallArg_height, ElabV3.encodeCallActual_height⟩ <;> assumption

/-- ABI builtins add at most a fixed-byte marker to each lowered argument. -/
private theorem fnPure_encodeBuiltin_height (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr) (lim : Nat)
    (hf : ¬(f == "abi.encodeCall") = true)
    (hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true)
    (ih : ∀ a, a ∈ head :: args → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ lim + 11 := by
  apply ElabV3.FreshBounds.fnPure_encodeBuiltin_height <;> assumption

/-- Every nonempty call branch transports the weighted-height induction bound. -/
private theorem fnPure_call_height_step (C : Contract) (Γ : ECtx) (f : String)
    (head : RawExpr) (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f (head :: args)).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ 12 * ElabCallHeight.height a)
    (h : fnPure C Γ (.call f (head :: args)) = .ok out) :
    ElabCallHeight.height out ≤ 12 * ElabCallHeight.height (RawExpr.call f (head :: args)) := by
  apply ElabV3.FreshBounds.fnPure_call_height_step C Γ ⟨encodeCallArg_height, ElabV3.encodeCallActual_height⟩ <;> assumption

/-- Successful function preprocessing multiplies weighted source height by at most
twelve for any fresh-name spelling and any number of arguments. -/
theorem fnPure_weighted_height_fresh (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : fnPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 12 * ElabCallHeight.height e := by
  apply ElabV3.fnPure_weighted_height_fresh <;> assumption

/-- The special function-value statement branch retains only the rewritten
call arguments, or the original arguments if the expression ceased to be a call.
Its whole-expression reserve is bounded for every callee name. -/
theorem fnPure_statement_call_height_fresh (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (h : fnPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.heights
      (RawStmt.call (.name f) (match out with | .call _ as => as | _ => args)).exprs ≤
      12 * ElabCallHeight.heights (RawStmt.call (.name f) args).exprs + 108 := by
  have bound := ElabV3.fnPure_statement_call_height_fresh C Γ f args out h
  cases out <;> exact bound

/-- Both branches of the actual function pass bound the whole statement at the
context read by that pass, including the direct callee's cost. -/
theorem fnStmt_entry_stmtHeight_fresh (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : (match s with
      | .call (.name f) args => if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9 := by
  apply ElabV3.fnStmt_entry_stmtHeight_fresh <;> assumption

end FunctionPreprocessing

section BytePreprocessing

open ElabV3 (widenBytes_height bytesAt_height bytes_marked_args_height prefix_rebuild_height
  mapM_height_limit call_cost_le)

variable [FreshNames]

/-- The byte binary arm pays for both implicit widenings with one source level. -/
private theorem bytesPure_binop_height_step (C : Contract) (Γ : ECtx) (op : BinOp) (a b out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.binop op a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop op a b) := by
  apply ElabV3.bytesPure_binop_height_step_fresh <;> assumption

/-- The byte index arm transports its actual operand height bounds. -/
private theorem bytesPure_index_height_step (C : Contract) (Γ : ECtx) (b i out : RawExpr)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (hi : ∀ i', bytesPure C Γ i = .ok i' → ElabCallHeight.height i' ≤ 16 * ElabCallHeight.height i)
    (h : bytesPure C Γ (.index b i) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.index b i) := by
  apply ElabV3.bytesPure_index_height_step_fresh <;> assumption

/-- The byte ternary arm transports its actual operand height bounds. -/
private theorem bytesPure_ternary_height_step (C : Contract) (Γ : ECtx) (c a b out : RawExpr)
    (hc : ∀ c', bytesPure C Γ c = .ok c' → ElabCallHeight.height c' ≤ 16 * ElabCallHeight.height c)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.ternary c a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.ternary c a b) := by
  apply ElabV3.bytesPure_ternary_height_step_fresh <;> assumption

/-- The byte assignment arm transports its actual operand height bounds. -/
private theorem bytesPure_assignment_height_step (C : Contract) (Γ : ECtx) (l r : RawExpr)
    (hl : ∀ l', bytesPure C Γ l = .ok l' → ElabCallHeight.height l' ≤ 16 * ElabCallHeight.height l)
    (hr : ∀ r', bytesPure C Γ r = .ok r' → ElabCallHeight.height r' ≤ 16 * ElabCallHeight.height r) :
    (∀ out, bytesPure C Γ (.assign l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.assign l r)) ∧
    (∀ op out, bytesPure C Γ (.opAssign op l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.opAssign op l r)) := by
  apply ElabV3.bytesPure_assignment_height_step_fresh <;> assumption

/-- The byte unop arm transports its actual operand height bounds. -/
private theorem bytesPure_unop_height_step (C : Contract) (Γ : ECtx) (op : UnOp) (a out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.unop op a) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.unop op a) := by
  apply ElabV3.bytesPure_unop_height_step_fresh <;> assumption

/-- The byte field arm transports its actual operand height bounds. -/
private theorem bytesPure_field_height_step (C : Contract) (Γ : ECtx) (b out : RawExpr) (f : String)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.field b f) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.field b f) := by
  apply ElabV3.bytesPure_field_height_step_fresh <;> assumption

/-- A rewritten tuple retains nine levels for later ABI argument markers. -/
private theorem bytesPure_tuple_height_reserve (C : Contract) (Γ : ECtx)
    (args : List RawExpr) (out : RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.tuple args) = .ok out) :
    ElabCallHeight.height out + 9 ≤ 16 * ElabCallHeight.height (.tuple args) := by
  apply ElabV3.bytesPure_tuple_height_reserve_fresh <;> assumption

/-- Function-parameter byte conversions fit a sixteenfold source-call bound. -/
private theorem bytesPure_call_args_height {α : Type} (C : Contract) (Γ : ECtx)
    (f : String) (params : List α) (width : α → Option Nat)
    (args outs converted : List RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (hs : args.mapM (bytesPure C Γ) = .ok outs)
    (hc : ((params.zip args).zip outs).mapM (fun p =>
      toBytesAt? C Γ (width p.1.1) p.1.2 p.2) = .ok converted) :
    ElabCallHeight.height (.call f converted) ≤ 16 * ElabCallHeight.height (.call f args) := by
  apply ElabV3.bytesPure_call_args_height_fresh <;> assumption

/-- A validated byte-prefix call rewrites only its witness's backing expression. -/
private theorem bytesPure_prefix_height_step (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : (do
      let [witness] := args | throw "a fixed byte prefix takes one bytes argument"
      unless dynamicBytesExpr C Γ witness do
        throw "a fixed byte prefix takes bytes, not another reference type"
      let backing ← match witness with
        | .call "bytes" [value] => bytesPure C Γ value
        | value => bytesPure C Γ value
      pure (RawExpr.call f [.call "bytes" [backing]])) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
  apply ElabV3.bytesPure_prefix_height_step_fresh <;> assumption

/-- Every non-array byte call transports the weighted-height induction bound. -/
private theorem bytesPure_call_nonarray_height_step (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (hf : f ≠ "#array")
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
  apply ElabV3.bytesPure_call_nonarray_height_step_fresh <;> assumption

/-- Successful byte preprocessing multiplies weighted height by at most sixteen
for any fresh-name spelling, including calls of arbitrary arity. -/
theorem bytesPure_weighted_height_fresh (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 16 * ElabCallHeight.height e := by
  apply ElabV3.bytesPure_weighted_height_fresh <;> assumption

end BytePreprocessing

private theorem bytesStmt_own_height [FreshNames] (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : bytesStmt C Γ s = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 := by
  apply ElabV3.bytesStmt_own_height_fresh <;> assumption

/-- At the actual byte and narrow preprocessing boundary before hoisting, the
recursive byte-expression bound suffices for the whole statement. Child blocks
remain unchanged, and the bound includes the outgoing direct callee's cost. -/
theorem bytesStmt_narrow_stmtHeight_of_byteHeight [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 := by
  apply ElabV3.bytesStmt_narrow_stmtHeight_of_byteHeight <;> assumption

/-- Successful byte and narrow preprocessing bounds the whole statement
before hoisting for any fresh-name spelling. -/
theorem bytesStmt_narrow_stmtHeight_fresh [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 := by
  apply ElabV3.bytesStmt_narrow_stmtHeight_fresh <;> assumption

/-- The same statement-height bound for the default fresh-name spelling. -/
theorem bytesStmt_narrow_stmtHeight (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_fresh C Γb Γn unc s mid out bytes narrow

section UncheckedPush

open ElabControlProof ElabCallHeight
private def uncheckedPushLiteral (p : PrimTy) (n : Nat) (v : Int) : RawExpr :=
  let m : Int := 2 ^ n
  let w := if p == .int then ((v + m / 2) % m + m) % m - m / 2 else (v % m + m) % m
  if w < 0 then .unop .neg (.num w.natAbs) else .num w.toNat
private def uncheckedPushValue (p : PrimTy) (n : Nat) (op : BinOp) (r : RawExpr) : RawExpr :=
  match op with
  | .add => r
  | .mul => .binop .mul r (.num 0)
  | _ =>
    if p == .int then
      .ternary (.binop .eqB r (.unop .neg (.num (2 ^ (n - 1))))) r (.binop .sub (.num 0) r)
    else
      .ternary (.binop .eqB r (.num 0)) (.num 0)
        (.binop .add (.binop .sub (.num (2 ^ n - 1)) r) (.num 1))
private theorem uncheckedPushLiteral_height (p : PrimTy) (n : Nat) (v : Int) :
    height (uncheckedPushLiteral p n v) ≤ 2 := by
  let m : Int := 2 ^ n
  let w := if p == .int then ((v + m / 2) % m + m) % m - m / 2 else (v % m + m) % m
  change height (if w < 0 then .unop .neg (.num w.natAbs) else .num w.toNat) ≤ 2
  split
  · exact (show 2 ≤ 2 by decide)
  · exact (show 1 ≤ 2 by decide)
private theorem uncheckedPushValue_height (p : PrimTy) (n : Nat) (op : BinOp) (r : RawExpr) :
    height (uncheckedPushValue p n op r) ≤ height r + 3 := by
  have positive := height_pos r
  cases op <;> simp only [uncheckedPushValue] <;>
    first | omega | (simp only [height]; omega) | (split <;> simp only [height] <;> omega)

private def uncheckedPushOperandM [FreshNames] (T : String) (r : RawExpr) : ElabM (List RawStmt × RawExpr) :=
  if r.isPure then pure ([], .call T [r]) else do
    let y := toString (← freshCapture "pa")
    pure ([.decl (.named T) y (some r)], .name y)

private def uncheckedPushNumeric [FreshNames] (p : PrimTy) (n : Nat) (op : BinOp)
    (b r : RawExpr) : ElabM (List RawStmt) := do
  let T := tyName p n
  let push (pre : List RawStmt) (v : RawExpr) := pre ++ [.call (.field b "push") [v]]
  match op, r.litVal? with
  | .add, some v => pure (push [] (uncheckedPushLiteral p n v))
  | .sub, some v => pure (push [] (uncheckedPushLiteral p n (-v)))
  | .mul, some _ => pure (push [] (.num 0))
  | .add, none | .sub, none | .mul, none =>
    let (pre, R) ← uncheckedPushOperandM T r
    pure (push pre (uncheckedPushValue p n op R))
  | _, _ => pure (push [] (.binop op (.num 0) r))

/-- The selected unchecked-push arm threads the storage-array guard and width
read before producing the list for the statement callback. -/
def uncheckedPushList [FreshNames] (C : Contract) (op : BinOp) (b r : RawExpr) : ElabM (List RawStmt) := do
  let ⟨_, t⟩ ← synthM C b
  let .path (.ref (.array (.prim p))) _ := t
    | throw "push arithmetic needs a storage array of primitive numeric elements"
  if p.isNumeric then
    let n := widthIn C (← ctx) (.index b (.num 0))
    uncheckedPushNumeric p n op b r
  else throw s!"push arithmetic at {p.toStr}"

/-- The selected push callback bounds its whole list and has at most one
capture of the original operand before the plain push. -/
def UncheckedPushPayload (b r : RawExpr) (ss : List RawStmt) : Prop :=
  ElabV2.listHeight ss ≤ max (height b) (height r) + 12 ∧
    ElabLoopMeasure.listCount ss = 0 ∧
    ∃ v, ss = [.call (.field b "push") [v]] ∨
      ∃ T y, ss = [.decl (.named T) y (some r), .call (.field b "push") [v]]
private theorem uncheckedPush_emit (b r v : RawExpr) (pre : List RawStmt)
    (hp : pre = [] ∨ ∃ T y, pre = [.decl (.named T) y (some r)])
    (hv : height v ≤ height r + 12) :
    UncheckedPushPayload b r (pre ++ [.call (.field b "push") [v]]) := by
  rcases hp with rfl | ⟨T, y, rfl⟩
  · refine ⟨?_, rfl, v, Or.inl rfl⟩
    change max (max (1 + height b) (max (height v) 0)) 0 ≤ _
    omega
  · refine ⟨?_, rfl, v, Or.inr ⟨T, y, rfl⟩⟩
    change max (max (height r) 0) (max (max (1 + height b) (max (height v) 0)) 0) ≤ _
    omega
private theorem uncheckedPushOperand [FreshNames] (T : String) (r : RawExpr) :
    Obs (uncheckedPushOperandM T r)
      (fun result => (result.1 = [] ∨ ∃ T y, result.1 = [.decl (.named T) y (some r)]) ∧
        height result.2 ≤ height r + 9) := by
  unfold uncheckedPushOperandM
  split
  · apply obs_pure
    refine ⟨Or.inl rfl, ?_⟩
    have costBound := ElabV3.call_cost_le T
    simp only [height, heights, Nat.max_zero]
    omega
  · apply obs_any
    intro y
    apply obs_pure
    refine ⟨Or.inr ⟨T, toString y, rfl⟩, ?_⟩
    simp only [height]
    omega
private theorem uncheckedPushNumeric_observed [FreshNames] (p : PrimTy) (n : Nat) (op : BinOp)
    (b r : RawExpr) : Obs (uncheckedPushNumeric p n op b r) (UncheckedPushPayload b r) := by
  have finishLiteral (v : Int) :=
    uncheckedPush_emit b r (uncheckedPushLiteral p n v) [] (Or.inl rfl)
      (by have bound := uncheckedPushLiteral_height p n v; omega)
  have finishDynamic (T : String) :
      Obs (do
        let (pre, R) ← uncheckedPushOperandM T r
        pure (pre ++ [.call (.field b "push") [uncheckedPushValue p n op R]]))
        (UncheckedPushPayload b r) := by
    refine obs_bind (uncheckedPushOperand T r) ?_
    rintro ⟨pre, R⟩ ⟨hp, hR⟩
    apply obs_pure
    apply uncheckedPush_emit b r _ pre hp
    have bound := uncheckedPushValue_height p n op R
    dsimp at hR
    omega
  unfold uncheckedPushNumeric
  dsimp only
  split
  · exact obs_pure (finishLiteral _)
  · exact obs_pure (finishLiteral _)
  · exact obs_pure (uncheckedPush_emit b r (.num 0) [] (Or.inl rfl) (by simp [height]))
  all_goals first
    | exact finishDynamic _
    | exact obs_pure (uncheckedPush_emit b r _ [] (Or.inl rfl)
        (by have positive := height_pos r; simp only [height]; omega))

/-- The actual payload can grow in height. Its bound retains both the captured
initializer and the wrapping expression, and every emitted list is loop-free. -/
theorem uncheckedPushList_observed [FreshNames] (C : Contract) (op : BinOp) (b r : RawExpr) :
    Obs (uncheckedPushList C op b r) (UncheckedPushPayload b r) := by
  unfold uncheckedPushList
  refine obs_any (x := synthM C b) ?_
  rintro ⟨Γ, t⟩
  dsimp only
  split
  next p _ =>
    by_cases numeric : p.isNumeric = true
    · simp only [numeric, if_true]
      refine obs_any (x := ctx) ?_
      intro Γ'
      exact uncheckedPushNumeric_observed p (widthIn C Γ' (.index b (.num 0))) op b r
    · simp only [numeric, if_false]
      exact obs_throw
  next => exact obs_throw

/-- Factoring the list observation through any continuation preserves the exact
selected production arm, including failures and all context and memo threading. -/
theorem uncheckedPushList_bind [FreshNames] {α : Type} (C : Contract) (op : BinOp) (b r : RawExpr)
    (emit : List RawStmt → ElabM α) :
    (uncheckedPushList C op b r >>= emit) = (do
      let ⟨_, t⟩ ← synthM C b
      let .path (.ref (.array (.prim p))) _ := t
        | throw "push arithmetic needs a storage array of primitive numeric elements"
      unless p.isNumeric do throw s!"push arithmetic at {p.toStr}"
      let n := widthIn C (← ctx) (.index b (.num 0))
      let T := tyName p n
      let m : Int := 2 ^ n
      let lit (v : Int) : RawExpr :=
        let w := if p == .int then ((v + m / 2) % m + m) % m - m / 2 else (v % m + m) % m
        if w < 0 then .unop .neg (.num w.natAbs) else .num w.toNat
      let push (pre : List RawStmt) (v : RawExpr) : ElabM α :=
        emit (pre ++ [.call (.field b "push") [v]])
      match op, r.litVal? with
      | .add, some v => return ← push [] (lit v)
      | .sub, some v => return ← push [] (lit (-v))
      | .mul, some _ => return ← push [] (.num 0)
      | .add, none | .sub, none | .mul, none =>
        -- `r` at the element's type, captured where it is not a name
        let (pre, R) ← if r.isPure then pure ([], RawExpr.call T [r]) else do
          let y := toString (← freshCapture "pa")
          pure ([RawStmt.decl (.named T) y (some r)], RawExpr.name y)
        let v : RawExpr := match op with
          | .add => R
          | .mul => .binop .mul R (.num 0)
          | _ =>
            if p == .int then
              .ternary (.binop .eqB R (.unop .neg (.num (2 ^ (n - 1))))) R (.binop .sub (.num 0) R)
            else
              .ternary (.binop .eqB R (.num 0)) (.num 0)
                (.binop .add (.binop .sub (.num (2 ^ n - 1)) R) (.num 1))
        return ← push pre v
      | _, _ => return ← push [] (.binop op (.num 0) r)) := by
  unfold uncheckedPushList
  simp only [bind_assoc]
  congr 1
  funext input
  rcases input with ⟨Γ, t⟩
  dsimp only
  split
  next p _ =>
    by_cases numeric : p.isNumeric = true
    · simp only [numeric, if_true, pure_bind, bind_assoc]
      congr 1
      funext Γ'
      unfold uncheckedPushNumeric
      dsimp only
      split <;> try simp only [pure_bind, bind_pure]
      all_goals
        first | rfl | (unfold uncheckedPushOperandM; split <;> simp only [pure_bind, bind_pure, bind_assoc] <;> rfl)
    · simp only [numeric, if_false]
      funext sc st memo
      rfl
  next =>
    funext sc st memo
    rfl

end UncheckedPush

variable [FreshNames] (C : Contract)

omit [FreshNames] in
private theorem lift_ok {α : Type} (a : α) :
    ElabM.lift (pure a) = (pure a : ElabM α) := rfl

omit [FreshNames] in
private theorem liftM_ok {α : Type} (a : α) :
    (liftM (pure a : Except String α) : ElabM α) = pure a := rfl

attribute [local simp] lift_ok liftM_ok

omit [FreshNames] in
/-- Named-argument ordering leaves the three atomic inputs unchanged. -/
theorem orderNamed_leaves (fs : List (Name × FunDecl)) :
    (∀ n, RawExpr.orderNamed fs (.num n) = pure (.num n)) ∧
    (∀ x, RawExpr.orderNamed fs (.name x) = pure (.name x)) ∧
    (∀ b, RawExpr.orderNamed fs (.bool b) = pure (.bool b)) :=
by
  refine ⟨?_, ?_, ?_⟩ <;> intro a
  all_goals
    unfold RawExpr.orderNamed RawExpr.mapM
    cases h : RawExpr.mapMSlack + _ with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel => rfl

/-- Byte preprocessing cannot widen a numeric assignment's right-hand side. -/
theorem bytesStmt_assign_num (Γ : ECtx) (x : String) (n : Nat) :
    bytesStmt C Γ (.assign (.name x) (.num n)) =
      pure (.assign (.name x) (.num n)) := by
  have hb (w : Option Nat) : toBytesAt? C Γ w (.num n) (.num n) = pure (.num n) := by
    cases w <;> simp [toBytesAt?, toBytesAt, RawExpr.bytesLit?, (bytesOf?_other C Γ).1]
  simp [bytesStmt, RawStmt.mapExprsM, bytesPure_other, hb]

omit [FreshNames] in
private theorem map_block {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr)
    (ss : List RawStmt) : RawStmt.mapExprsM f (.block ss) = pure (.block ss) := rfl

omit [FreshNames] in
private theorem map_eval_nil {m : Type → Type} [Monad m] [LawfulMonad m] (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.eval []) = pure (.eval []) := by simp [RawStmt.mapExprsM]

omit [FreshNames] in
private theorem map_loop_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.loop {} (.bool true) []) =
      (do let c ← f (.bool true); pure (.loop {} c [])) := by
  simp [RawStmt.mapExprsM, RawLoopSpec.mapM]

private theorem bytes_block (Γ : ECtx) (ss : List RawStmt) :
    bytesStmt C Γ (.block ss) = pure (.block ss) := rfl

private theorem bytes_eval_nil (Γ : ECtx) :
    bytesStmt C Γ (.eval []) = pure (.eval []) := rfl

private theorem bytes_loop_nil (Γ : ECtx) :
    bytesStmt C Γ (.loop {} (.bool true) []) = pure (.loop {} (.bool true) []) := by
  simp [bytesStmt, map_loop_nil, bytesPure_other]

attribute [local simp] map_block map_eval_nil map_loop_nil bytes_block bytes_eval_nil bytes_loop_nil

private theorem stmtP_block (rc : ElabRec C) (ss : List RawStmt) (sc : ElabScope)
    (hh : rc.hoistStmt (.block ss) = pure ([], .block ss)) :
    Agree sc (elabStmtPWith C rc (.block ss)) (rc.elabStmt1 (.block ss)) := by
  intro st m
  simp [elabStmtPWith, RawStmt.mapExprsM, bytesStmt, RawStmt.exprs, hh]
  rfl

/-- A block enters its real children through the supplied statement callbacks,
with the branch's reader and local restoration discipline. -/
theorem knotF_block (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (ss : List RawStmt) (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.block ss)))
      (elabBranchWith C (fun s => k (.stmt s)) ss) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_block C _ ss sc (by rfl)

/-- Structural numeric leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_num
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (n : Nat) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.num n) =
      pure ([], .num n) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_num C _ n

/-- Structural name leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_name
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (x : String) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.name x) =
      pure ([], .name x) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_name C _ x

/-- Structural Boolean leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_bool
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (b : Bool) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.bool b) =
      pure ([], .bool b) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_bool C _ b

private theorem stmtP_eval (rc : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.eval []) = pure ([], .eval [])) :
    Agree sc (elabStmtPWith C rc (.eval [])) (rc.elabStmt1 (.eval [])) := by
  intro st m
  simp [elabStmtPWith, RawStmt.mapExprsM, bytesStmt, RawStmt.exprs, hh]
  rfl

/-- The empty evaluation leaf does not call any supplied callback. -/
theorem knotF_eval_nil (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) : Agree (α := SProg C) sc (knotF C k (.stmt (.eval []))) (pure []) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_eval C _ sc (by rfl)

omit [FreshNames] in
private theorem exprs_loop_nil :
    RawStmt.exprs (.loop {} (.bool true) []) = [.bool true] := rfl

private theorem stmtP_loop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.loop {} (.bool true) []) = pure ([], .loop {} (.bool true) []))
    (hh' : rd.hoistStmt (.loop {} (.bool true) []) = pure ([], .loop {} (.bool true) []))
    (h1 : Agree sc (rc.elabStmt1 (.loop {} (.bool true) []))
      (rd.elabStmt1 (.loop {} (.bool true) []))) :
    Agree sc (elabStmtPWith C rc (.loop {} (.bool true) []))
      (elabStmtPWith C rd (.loop {} (.bool true) [])) := by
  simp [elabStmtPWith, exprs_loop_nil,
    orderNamed_leaves, fnPure_other, narrowPure_other,
    narrowWholeUse?_other, hh, hh']
  agree_run
  all_goals exact h1

private theorem stmt1_loop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hc : ∀ Γ, Agree sc (rc.loopExpr Γ .bool (.bool true) "condition")
      (rd.loopExpr Γ .bool (.bool true) "condition"))
    (hb : ∀ Γ, Agree sc (rc.elabScope Γ []) (rd.elabScope Γ [])) :
    Agree sc (elabStmt1With C rc (.loop {} (.bool true) []))
      (elabStmt1With C rd (.loop {} (.bool true) [])) := by
  unfold elabStmt1With
  dsimp only
  agree_run
  all_goals first | exact hc _ | exact hb _

omit [FreshNames] in
/-- An empty branch has no statement callback, and leaves both states intact. -/
theorem elabBranchWith_nil (stmt : RawStmt → ElabM (SProg C)) :
    elabBranchWith C stmt [] = pure [] := rfl

/-- The empty true-loop leaf elaborates without consulting supplied callbacks. -/
theorem knotF_loop_nil (k k' : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.loop {} (.bool true) [])))
      (knotF C k' (.stmt (.loop {} (.bool true) []))) := by
  unfold knotF elabStmtPClosedWith
  apply stmtP_loop_agree C _ _ sc (by rfl) (by rfl)
  dsimp only [elabRecWithProducers, elabRecWithCallbacks]
  unfold elabStmt1ClosedWith
  apply stmt1_loop_agree C _ _ sc
  · intro Γ
    dsimp only [elabRecWithProducers, elabRecWithCallbacks]
    unfold loopExprWith
    simp only [hoistWithCallbacks_bool]
    exact agree_refl _ _
  · intro Γ
    dsimp only [elabRecWithProducers, elabRecWithCallbacks]
    unfold elabScopeWith
    simp only [elabBranchWith_nil]
    exact agree_refl _ _

private theorem hoistAssignWith_zero (H : RawExpr → ElabM (SProg C × RawExpr))
    (h0 : H (.num 0) = pure ([], .num 0))
    (hx : H (.name "x") = pure ([], .name "x")) :
    hoistAssignWith C H (.name "x") (.num 0) = pure ([], .assign (.name "x") (.num 0)) := by
  have ht : hoistTopWith C H (.num 0) = pure ([], .num 0) := by
    change H (.num 0) = _
    exact h0
  change (do
    let (P, l, r) ← (do
      let (P, r) ← hoistTopWith C H (.num 0)
      let (P, r) ← do
        let Γ ← nctx
        match synth C Γ (.name "x"), synth C Γ r with
        | .ok (.mpath (.ref _) (.loc _)), .ok (.path (.ref R) sp) =>
          match hm : (Ty.ref R).mapFree with
          | true => do
            let y ← captureRef C "mv" (.mem R) r
            pure (P ++ [SStmt.of Γ (.declMem R y (some (.copy sp hm)) rfl hm)], RawExpr.name (toString y))
          | false => throw "a copy into memory of a type that holds a mapping"
        | _, _ => pure (P, r)
      let (Pc, r) ← if (RawExpr.name "x").hasIncDec then captureExpr C r else pure ([], r)
      let (Q, l) ← H (.name "x")
      pure (P ++ Pc ++ Q, l, r))
    pure (P, RawStmt.assign l r)) = _
  simp only [ht, hx, pure_bind, RawExpr.hasIncDec, RawExpr.any, List.append_nil, List.nil_append]
  have hs (Γ : NCtx) : synth C Γ (.num 0) =
      .ok (.val .uint (.simple (.lit 0 (by decide)))) := by
    rw [synth]
    rfl
  simp [hs]
  funext sc st m
  rfl

omit [FreshNames] in
private theorem map_assign_zero {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.assign (.name "x") (.num 0)) =
      (do let l ← f (.name "x"); let r ← f (.num 0); pure (.assign l r)) := rfl

private theorem stmtP_assign_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.assign (.name "x") (.num 0)) = pure ([], .assign (.name "x") (.num 0)))
    (hh' : rd.hoistStmt (.assign (.name "x") (.num 0)) = pure ([], .assign (.name "x") (.num 0)))
    (h1 : Agree sc (rc.elabStmt1 (.assign (.name "x") (.num 0)))
      (rd.elabStmt1 (.assign (.name "x") (.num 0)))) :
    Agree sc (elabStmtPWith C rc (.assign (.name "x") (.num 0)))
      (elabStmtPWith C rd (.assign (.name "x") (.num 0))) := by
  simp [elabStmtPWith, map_assign_zero, orderNamed_leaves, fnPure_other,
    bytesStmt_assign_num, narrowPure_other, hh, hh']
  agree_run
  all_goals exact h1

/-- The actual `x = 0;` entry is independent of every supplied callback.
This includes a replacement at any statement entry, including a custom revert. -/
theorem knotF_assign_zero (k k' : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.assign (.name "x") (.num 0))))
      (knotF C k' (.stmt (.assign (.name "x") (.num 0)))) := by
  unfold knotF elabStmtPClosedWith
  apply stmtP_assign_agree C _ _ sc
  · change (do let _ ← nctx; hoistAssignWith C _ (.name "x") (.num 0)) = _
    rw [hoistAssignWith_zero C _ (hoistWithCallbacks_num C k 0) (hoistWithCallbacks_name C k "x")]
    rfl
  · change (do let _ ← nctx; hoistAssignWith C _ (.name "x") (.num 0)) = _
    rw [hoistAssignWith_zero C _ (hoistWithCallbacks_num C k' 0) (hoistWithCallbacks_name C k' "x")]
    rfl
  · dsimp only [elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
    intro st m
    rfl


/-- The frozen initializer-only `for` lowers to its real block, with no state change. -/
theorem lower_for_init_eval :
    lowerLoops none [.forLoop {} [.eval []] none [] []] =
      pure [.block [.eval [], .loop {} (.bool true) []]] := by
  funext sc st m
  simp [lowerLoops, LowerKernel.fixed.1, LowerKernel.fixed.2.1, LowerKernel.fixed.2.2,
    LowerKernel.listStep, LowerKernel.stmtStep, LowerKernel.loopStep, LowerKernel.loopFinish]

omit [FreshNames] in
private theorem map_for_init_eval {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.forLoop {} [.eval []] none [] []) =
      pure (.forLoop {} [.eval []] none [] []) := by
  simp [RawStmt.mapExprsM, RawLoopSpec.mapM]

private theorem bytes_for_init_eval (Γ : ECtx) :
    bytesStmt C Γ (.forLoop {} [.eval []] none [] []) =
      pure (.forLoop {} [.eval []] none [] []) := by
  simp [bytesStmt, map_for_init_eval]

private theorem stmtP_for_init_eval (rc : ElabRec C) (sc : ElabScope) :
    Agree sc (elabStmtPWith C rc (.forLoop {} [.eval []] none [] []))
      (rc.elabStmtsP [.block [.eval [], .loop {} (.bool true) []]]) := by
  intro st m
  simp [elabStmtPWith, map_for_init_eval, bytes_for_init_eval,
    lower_for_init_eval]
  rfl

/-- The real lowering edge is retained: the source `for` calls its lowered block. -/
theorem knotF_for_init_eval (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.forLoop {} [.eval []] none [] [])))
      (elabStmtsPWith C (fun s => k (.stmt s)) [.block [.eval [], .loop {} (.bool true) []]]) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_for_init_eval C _ sc

private theorem hoistWith_assign_zero (rc : ElabRec C)
    (h0 : rc.hoist (.num 0) = pure ([], .num 0)) :
    hoistWith C rc (.assign (.name "x") (.num 0)) =
      (do let Q ← rc.elabStmtsP [.assign (.name "x") (.num 0)]; pure (Q, .num 0)) := by
  have hf : (liftM (RawExpr.assign (.name "x") (.num 0)).foldConst : ElabM RawExpr) =
      pure (.assign (.name "x") (.num 0)) := rfl
  have hc : captureExpr C (.num 0) = pure ([], .num 0) := rfl
  have ha : forceArg C (.num 0) = pure ([], .num 0) := rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  rw [h0]
  simp only [pure_bind, hc, ha, ite_self, List.nil_append]
  funext sc st m
  rfl

/-- The expression-to-statement direction is real: evaluating `x = 0` writes
`x = 0;` through the supplied statement entry, and returns the numeric value. -/
theorem knotF_hoist_assign_zero (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    (knotF C k (.hoist (.assign (.name "x") (.num 0))) : ElabM (SProg C × RawExpr)) =
      (do let Q ← k (.stmt (.assign (.name "x") (.num 0))); pure (Q, .num 0)) := by
  unfold knotF
  dsimp only
  rw [hoistWith_assign_zero C _ (hoistWithCallbacks_num C k 0)]
  change (do let Q ← elabStmtsPWith C (fun s => k (.stmt s)) [.assign (.name "x") (.num 0)]
             pure (Q, RawExpr.num 0)) = _
  simp [elabStmtsPWith]

end Solidity.ElabAgree
