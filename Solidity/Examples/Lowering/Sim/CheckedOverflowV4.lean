import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt
import Solidity.Syntax.Elab.Panic
import Solidity.Correctness.Panic.Capture

/-!
Regression evidence boundaries:
* `empty_production` and `caller_production` prove actual public production,
  retaining the complete caller state and checked-overflow scope.
* `arithmeticReceiptControl` evaluates partial public elaboration at runtime;
  its Boolean result is not a kernel `ProductionV2` or `ElabReceipt` proof.
* Boolean, narrow/mixed-width, ordered-sequence and shadowed-caller producer
  theorems prove their stated decoder/Source contracts. Body-association
  controls retain their explicit production premises; structural body equality
  alone does not discharge those premises.
* Narrowing and overflow controls concern their stated substeps or model runs,
  not universal Source/target simulation. Negative policy and width controls
  remain restrictions of the existing encoding, not impossibility results for
  an additive Source representation.
-/

namespace Solidity.Examples.Lowering.Sim.CheckedOverflowV4
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open Solidity.Correctness.Lowering.Sim.CheckedOverflowV4
local instance : FreshNames := productionNames

private def scope : ElabScope := { funs := [], overflow := some .checking }
private def C : Contract := { vars := [] }
private def sourceContext : Source.Ctx :=
  { env := (Source.Syn.unit (.cons
      (.contract false Total.Decode.contractName .none .nil .nil) .nil)).env,
    scope := some Total.Decode.contractName, locals := [] }

def emptyBody : Body :=
  { Coverage.body with input := { Coverage.body.input with scope := scope } }
def emptyEmitted : Emitted :=
  { Coverage.uncheckedEmitted with output :=
    { Coverage.uncheckedEmitted.output with elabScope := scope } }
private def emptySource : Total.SourceProgram :=
  ⟨sourceContext.env, [], false, .body, [], [], .nil⟩

/-- The accepted empty loop retains `some .checking` in actual production. -/
theorem empty_production : @ProductionV2 productionNames emptyBody emptyEmitted := by
  refine ⟨⟨rfl, ?_⟩, ⟨?_, rfl⟩, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · simp only [emptyBody, Coverage.body, emptyEmitted, Coverage.uncheckedEmitted,
      lowerAt, lowerLoops, lowerList]
    rfl
  · change (((elabStmtsP emptyEmitted.C []).run _).run _).run _ = _
    rw [elabStmtsP_nil]
    rfl

/-- The emitted empty body `{}` remains accepted. -/
theorem empty_accepted : Accepted emptyEmitted := .nil

/-- The empty body `{}` is spelled under the retained checked scope. -/
theorem empty_produced : produce (request emptyBody emptyEmitted) = some emptySource := by
  exact produce_eq_some_iff.mpr ⟨⟨rfl, rfl, rfl, rfl⟩, sourceContext, [], .nil, [], .nil,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Actual producer success repairs the empty association without clearing scope. -/
theorem empty_associated : ∃ b' : Body, b'.SameInput emptyBody ∧
    @ProductionV2 productionNames b' emptyEmitted ∧ Accepted emptyEmitted ∧
    ∃ m, AssocV4 b' emptyEmitted m :=
  associated emptyBody emptyEmitted rfl empty_production.1
    empty_production.2.1 empty_production.2.2 empty_accepted emptySource empty_produced

example : Total.Decode.plain (request emptyBody emptyEmitted) = false := rfl
example (b' : Body) (same : b'.SameInput emptyBody) :
    b'.input.scope.overflow = some .checking := congrArg ElabScope.overflow same.2.2.2.1

/-- Ignoring overflow and unchecked scopes remain explicit producer gaps. -/
theorem ignoring_gap (r : Total.Request) (h : r.input.scope.overflow = some .ignoring) :
    produce r = none := by simp [produce, Policy, h]
/-- An `unchecked { … }` caller is a gap for this checked producer. -/
theorem unchecked_gap (r : Total.Request) (h : r.input.scope.unchecked = true) :
    produce r = none := by simp [produce, Policy, h]

private def locals : ECtx := [("x", .val .uint)]
private def raw : List RawStmt := [.assign (.name "x") (.binop .add (.name "x") (.name "x"))]
private def caller : NCtx := ECtx.toNCtx locals
private def arithmeticStmt : Stmt C caller.ctx caller.ctx :=
  .assignLocal .here (.binop .add rfl rfl (.simple (.local .here)) (.simple (.local .here)))
private def arithmeticBody : Body :=
  { emptyBody with input := { emptyBody.input with raw := raw, before := ⟨(locals, 7), {}⟩ } }
private def arithmeticEmitted : Emitted :=
  { C := C, Γ := caller.ctx, output :=
    { raw := raw, afterLower := ⟨(locals, 7), {}⟩, elabScope := scope,
      beforeElab := ⟨(locals, 7), {}⟩, afterElab := ⟨(locals, 7), {}⟩,
      elaborated := [.of caller arithmeticStmt], names := caller.names,
      program := ⟨_, .cons arithmeticStmt .nil⟩ } }
private def arithmeticSyntax : Source.Syn (.list (.item .body)) :=
  .cons (.stmtItem (.simpleStmt (.exprStmt (.assign .assign (.ident "x")
    (.addSub .add (.ident "x") (.ident "x")))))) .nil
private def L : List (String × Source.STy) := [("x", .int .u256)]
private def arithmeticDerivation : Source.ItemsD sourceContext L arithmeticSyntax L := by
  have x : Source.Typed (sourceContext.at L) (.ident "x") (.int .u256) := .loc rfl rfl
  exact .stmt (.expr
    (.assign (.loc rfl rfl) (.arith rfl x x rfl rfl rfl) rfl rfl) rfl) .nil
private def arithmeticSource : Total.SourceProgram :=
  ⟨sourceContext.env, [], false, .body, Source.tysOf L, Source.tysOf L, arithmeticDerivation.toR⟩

/-- `x = x + x;` is spelled from the original raw input in checked scope. -/
theorem arithmetic_produced : produce (request arithmeticBody arithmeticEmitted) =
    some arithmeticSource := by
  exact produce_eq_some_iff.mpr ⟨⟨rfl, rfl, rfl, rfl⟩, sourceContext, L, arithmeticSyntax,
    L, arithmeticDerivation, rfl, rfl, rfl, rfl, rfl⟩

/-- The exact production lowering equation for `x = x + x;`. -/
theorem arithmetic_lowered : Lowered arithmeticBody arithmeticEmitted :=
  ⟨rfl, Coverage.lowerAt_of_lowersTo ⟨4, rfl⟩⟩

/-- The expected target for `x = x + x;` remains accepted. -/
theorem arithmetic_accepted : Accepted arithmeticEmitted :=
  .cons (.assignLocal _ (.binop .add rfl rfl (.local _) (.local _))) .nil

/-- At the actual uint8 overflow boundary, checked policy emits an assertion.
This kernel producer-substep equation does not assert Source/target simulation. -/
theorem checked_narrowing : (narrowCheck C .uint 8 (.num 256)).runFrom scope ([], 0) =
    .ok ([.of [] (.assert (Solidity.Checked.cmpU .le rfl rfl
      (Solidity.Checked.litU 256 (by decide)) (Solidity.Checked.litU 255 (by decide))))], ([], 0)) := by
  simp [narrowCheck_source, scope, inTyCond, checkIn, check, checkVia, synth,
    RawExpr.constRat?, RawExpr.isLit, litAt]
  rfl

private def exactAdd {Γ Δ : Ctx} : Stmt C Γ Δ → Bool
  | .assignLocal (p := .uint) .here
      (.binop .add _ _ (.simple (.local .here)) (.simple (.local .here))) => true
  | _ => false
private def emptyMemo (memo : CallMemo) : Bool := memo.starts.isEmpty && memo.bodies.isEmpty

-- Run the actual chained production result, including a full-width overflow.
-- These are executable model controls, not a Source/target simulation proof.
private def arithmeticRuns {Δ : Ctx} (code : Prog C caller.ctx Δ) : Bool :=
  let state (x : Nat) : State C caller.ctx :=
    (State.init C).push (t := .val .uint) (uintOfNat x)
  (code.runF 0 (state 1)).halt? == none &&
    (code.runF 0 (state (2 ^ 255))).halt? == some .revert

-- Executable check of the full exact public loop-production equation. Public
-- elabStmtP is partial: this is external evaluation, never a kernel receipt.
private def arithmeticReceiptControl : Bool := Id.run do
  let b := arithmeticBody
  let u := arithmeticEmitted
  match (((lowerAt none b.input.raw).run b.input.scope).run b.input.before.locals).run
      b.input.before.memo with
  | .error _ => return false
  | .ok ((lowered, after), memo) =>
    if reprStr lowered != reprStr u.output.raw || reprStr after != reprStr u.output.afterLower.locals ||
        !emptyMemo memo then return false
    match (((elabStmtsP C lowered).run u.output.elabScope).run after).run memo with
    | .error _ => return false
    | .ok ((parts, afterElab), memo') =>
      if reprStr afterElab != reprStr u.output.afterElab.locals || !emptyMemo memo' then return false
      match parts with
      | [s] =>
        if s.Γ.ctx != caller.ctx || s.Γ.names != caller.names || s.Γ' != caller.ctx ||
            !exactAdd s.s then return false
        match SProg.chain u.output.names u.Γ parts with
        | .error _ => return false
        | .ok ⟨_, code@(.cons stmt .nil)⟩ => return exactAdd stmt && arithmeticRuns code
        | _ => return false
      | _ => return false

/-- info: true -/
#guard_msgs in
#eval arithmeticReceiptControl

/-- A checked caller retains every other ambient scope field. -/
def callerScope (sc : ElabScope) : ElabScope :=
  { sc with unchecked := false, overflow := some .checking }

/-- The empty actual input carries arbitrary caller locals, counter and memo. -/
def callerBody (Γ : ECtx) (next : Nat) (memo : CallMemo) (sc : ElabScope) : Body :=
  { emptyBody with input :=
    { emptyBody.input with scope := callerScope sc, before := ⟨(Γ, next), memo⟩ } }

/-- Correct caller placement with the full state retained at both stages. -/
def callerEmitted (contract : Contract) (Γ : ECtx) (next : Nat)
    (memo : CallMemo) (sc : ElabScope) : Emitted :=
  { C := contract, Γ := (ECtx.toNCtx Γ).ctx, output :=
    { raw := [], afterLower := ⟨(Γ, next), memo⟩, elabScope := callerScope sc,
      beforeElab := ⟨(Γ, next), memo⟩, afterElab := ⟨(Γ, next), memo⟩,
      elaborated := [], names := (ECtx.toNCtx Γ).names,
      program := ⟨_, .nil⟩ } }

/-- A kernel receipt for every empty caller, including callers outside the
canonical decoder's primitive family. No elaboration oracle is assumed. -/
theorem caller_production (contract : Contract) (Γ : ECtx) (next : Nat)
    (memo : CallMemo) (sc : ElabScope) :
    @ProductionV2 productionNames (callerBody Γ next memo sc)
      (callerEmitted contract Γ next memo sc) := by
  refine ⟨⟨rfl, ?_⟩, ⟨?_, rfl⟩, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · simp only [callerBody, emptyBody, Coverage.body, callerEmitted,
      lowerAt, lowerLoops, lowerList]
    rfl
  · change (((elabStmtsP contract []).run _).run _).run _ = _
    rw [elabStmtsP_nil]
    rfl

/-- Every parameterized empty target is accepted, including decoder gaps. -/
theorem caller_accepted (contract : Contract) (Γ : ECtx) (next : Nat)
    (memo : CallMemo) (sc : ElabScope) :
    Accepted (callerEmitted contract Γ next memo sc) := .nil

/-- This covers arbitrary primitive caller names (including shadowing), all
three primitive types, and every initial counter, memo and ambient scope. -/
theorem primitive_caller_associated (ps : List (String × PrimTy)) (next : Nat)
    (memo : CallMemo) (sc : ElabScope) :
    let Γ := ps.map (fun (x, p) => (x, .val p 256 []))
    let b := callerBody Γ next memo sc
    let u := callerEmitted C Γ next memo sc
    ∃ b' : Body, b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, AssocV4 b' u m := by
  dsimp only
  apply EmptyPrimitiveInput.associated rfl ?_
    (caller_production _ _ _ _ _) (caller_accepted _ _ _ _ _)
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[], rfl⟩, ps, rfl⟩

/-- Accepted empty checked production with a narrow local remains a genuine
gap. This is not an exclusion from universal same-input coverage. -/
theorem narrow_caller_gap (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 8 [])]
    let b := callerBody Γ next memo sc
    let u := callerEmitted C Γ next memo sc
    @ProductionV2 productionNames b u ∧ Accepted u ∧
      produce (request b u) = none := by
  refine ⟨caller_production _ _ _ _ _, caller_accepted _ _ _ _ _, ?_⟩
  simp [produce, Policy, request, siteCallee, callerBody, emptyBody, Coverage.body,
    callerEmitted, callerScope, Total.Decode.locals, Total.Decode.localTy]

/-- A nonempty nested Boolean sequence uses the already-owned grammar. -/
def booleanSequence : List RawStmt :=
  [.assign (.name "b") (.bool true),
   .whileLoop {} (.name "b")
     [.ite (.name "b") [.assign (.name "b") (.bool false), .cont] [.brk]],
   .block []]

private def mixedPrimitives : List (String × PrimTy) :=
  [("b", .bool), ("x", .uint), ("b", .int)]

/-- The first `b` is Boolean; a later signed binding does not replace it.
The counter, memo and other ambient scope fields remain arbitrary. -/
def booleanRequest (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  ⟨C, ⟨productionNames, none, booleanSequence, callerScope sc,
    ⟨(mixedPrimitives.map (fun (x, p) => (x, .val p 256 [])), next), memo⟩⟩, none⟩

/-- Structural membership uses actual first-binding lookup, not an inference
or producer-success assumption. -/
theorem boolean_sequence_input (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    BooleanSequenceInput (booleanRequest next memo sc) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl⟩,
    mixedPrimitives, ["b"], rfl, ?_, ?_⟩
  · exact .cons (.assign (by simp) (.bool true))
      (.cons (.whileLoop (.name (by simp))
        (.cons (.ite (.name (by simp))
          (.cons (.assign (by simp) (.bool false)) (.cons .cont .nil))
          (.cons .brk .nil)) .nil)) (.cons (.block .nil) .nil))
  · intro x hx
    have eq : x = "b" := by simpa using hx
    subst x
    rfl

/-- Nonempty fixed-producer success is kernel-proved. It is not a claim that
public partial elaboration supplies an unconditional production receipt. -/
theorem boolean_sequence_produced (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produce (booleanRequest next memo sc) = some s :=
  (boolean_sequence_input next memo sc).produced

/-- The nonempty Boolean control, including its mixed primitive and shadowed
locals, survives in the width producer with the same inferred Source program. -/
theorem boolean_sequence_width_preserved (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produce (booleanRequest next memo sc) = some s ∧
      produceWidths (booleanRequest next memo sc) = some s := by
  obtain ⟨s, h⟩ := boolean_sequence_produced next memo sc
  exact ⟨s, h, produceWidths_of_produce h⟩

/-- The original arithmetic regression keeps its exact Source spelling. -/
theorem arithmetic_width_preserved :
    produceWidths (request arithmeticBody arithmeticEmitted) = some arithmeticSource :=
  produceWidths_of_produce arithmetic_produced

/-- The regression really exercises nonempty raw input. -/
theorem boolean_sequence_nonempty (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    (booleanRequest next memo sc).input.raw ≠ [] := by
  intro h
  cases h

/-- Parameterized arithmetic callers preserve counter, memo and ambient scope.
The checked scope is constructed here, not claimed equal to another policy. -/
def arithmeticHeadRequest (x : String) (p : PrimTy) (ps : List (String × PrimTy))
    (op : BinOp) (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  ⟨C, ⟨productionNames, none, [.assign (.name x) (.binop op (.name x) (.name x))],
    callerScope sc, ⟨(((x, p) :: ps).map (fun (y, q) => (y, .val q 256 [])), next), memo⟩⟩,
    none⟩

/-- Every supported numeric/operator choice belongs to the structural family,
including arbitrary names, mixed primitive tails and shadowed later names. -/
theorem arithmetic_head_input (x : String) (p : PrimTy) (ps : List (String × PrimTy))
    (op : BinOp) (next : Nat) (memo : CallMemo) (sc : ElabScope)
    (hp : p = .uint ∨ p = .int) (hop : op = .add ∨ op = .sub ∨ op = .mul) :
    ArithmeticHeadInput (arithmeticHeadRequest x p ps op next memo sc) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl⟩,
    x, p, ps, op, hp, hop, rfl, rfl⟩

/-- Kernel producer success is distinct from public partial-elaboration receipts. -/
theorem arithmetic_head_produced (x : String) (p : PrimTy) (ps : List (String × PrimTy))
    (op : BinOp) (next : Nat) (memo : CallMemo) (sc : ElabScope)
    (hp : p = .uint ∨ p = .int) (hop : op = .add ∨ op = .sub ∨ op = .mul) :
    ∃ s, produce (arithmeticHeadRequest x p ps op next memo sc) = some s :=
  (arithmetic_head_input x p ps op next memo sc hp hop).produced

/-- A signed multiply sees the first signed binding despite a later Boolean. -/
theorem signed_mul_shadowed (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produce (arithmeticHeadRequest "x" .int [("x", .bool), ("y", .uint)]
      .mul next memo sc) = some s :=
  arithmetic_head_produced _ _ _ _ next memo sc (Or.inr rfl) (Or.inr (Or.inr rfl))

/-- Unsigned subtraction exercises a different operator/type combination. -/
theorem unsigned_sub_shadowed (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produce (arithmeticHeadRequest "x" .uint [("x", .int)] .sub next memo sc) = some s :=
  arithmetic_head_produced _ _ _ _ next memo sc (Or.inl rfl) (Or.inr (Or.inl rfl))

/-- The retained overflow control is a member of the new family. Its existing
external pipeline evaluation is still not a kernel production receipt. -/
theorem retained_arithmetic_input : ArithmeticHeadInput (request arithmeticBody arithmeticEmitted) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl⟩,
    "x", .uint, [], .add, Or.inl rfl, Or.inl rfl, rfl, rfl⟩

/-- Actual accepted empty checked production admits width-preserving local
alignment even though the retained full-width producer still has its gap. -/
theorem narrow_caller_alignment (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 8 [])]
    let b := callerBody Γ next memo sc
    let u := callerEmitted C Γ next memo sc
    @ProductionV2 productionNames b u ∧ Accepted u ∧
      Total.Decode.tablesW.locals Γ = some [("x", .int Source.IntTy.u8)] ∧
      ∃ m : Solidity.Lowering.V07.ContextMap [.int Source.IntTy.u8] u.Γ,
        Aligned m := by
  refine ⟨caller_production _ _ _ _ _, caller_accepted _ _ _ _ _, rfl, ?_⟩
  exact width_locals_aligned (Γ := [("x", .val .uint 8 [])])
    (L := [("x", .int Source.IntTy.u8)]) rfl

/-- Signed width is retained, independently of names and later bindings. -/
theorem signed_narrow_alignment :
    let Γ : ECtx := [("x", .val .int 8 []), ("x", .val .bool 256 [])]
    let L : List (String × Source.STy) :=
      [("x", .int { Source.IntTy.u8 with signed := true }), ("x", .bool)]
    Total.Decode.tablesW.locals Γ = some L ∧
      ∃ m : Solidity.Lowering.V07.ContextMap (Source.tysOf L) (ECtx.toNCtx Γ).ctx,
        Aligned m := ⟨rfl, width_locals_aligned rfl⟩

/-- Empty actual callers at every valid integer width are produced, including
shadowed names and arbitrary counters, memo and ambient scope. -/
theorem integer_caller_width_produced (ts : List (String × Source.IntTy)) (next : Nat)
    (memo : CallMemo) (sc : ElabScope) :
    let Γ := ts.map (fun (x, t) =>
      (x, .val (Solidity.Lowering.V07.integerPrim t) t.bits []))
    ∃ s, produceWidths (request (callerBody Γ next memo sc)
      (callerEmitted C Γ next memo sc)) = some s := by
  apply EmptyWidthInput.produced
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[], rfl⟩, ts, rfl⟩

/-- The reported accepted uint8 caller now has an exactly produced Source
body. The old producer-gap theorem remains true; diagram adoption is separate. -/
theorem narrow_caller_width_body (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 8 [])]
    let b := callerBody Γ next memo sc
    let u := callerEmitted C Γ next memo sc
    ∃ s b', b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : Solidity.Lowering.V07.ContextMap b'.ctx u.Γ,
        b'.site = .loop ∧ u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧ Solidity.Correctness.Lowering.Sim.CheckedOverflowV4.Reads b' s := by
  obtain ⟨s, hs⟩ := integer_caller_width_produced [("x", Source.IntTy.u8)] next memo sc
  exact ⟨s, width_produced_body _ _ rfl (caller_production _ _ _ _ _)
    (caller_accepted _ _ _ _ _) s hs⟩

def widthArithmeticRequest (t : Source.IntTy) (ts : List (String × Source.IntTy))
    (op : BinOp) (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  ⟨C, ⟨productionNames, none, [.assign (.name "x") (.binop op (.name "x") (.name "x"))],
    callerScope sc, ⟨((("x", t) :: ts).map (fun (x, t) =>
      (x, .val (Solidity.Lowering.V07.integerPrim t) t.bits [])), next), memo⟩⟩, none⟩

/-- The parameterized arithmetic fixture meets the structural width family. -/
theorem width_arithmetic_input (t : Source.IntTy) (ts : List (String × Source.IntTy))
    (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    WidthArithmeticHeadInput (widthArithmeticRequest t ts op next memo sc) := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[], rfl⟩, "x", t, ts, op, hop, rfl, rfl⟩

/-- Arithmetic spelling retains actual widths and derives fixed-producer
success; this is not a public partial-elaboration or execution receipt. -/
theorem width_arithmetic_produced (t : Source.IntTy) (ts : List (String × Source.IntTy))
    (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthArithmeticRequest t ts op next memo sc) = some s := by
  exact (width_arithmetic_input t ts op hop next memo sc).produced

/-- A nonempty primitive store and a later same-name local do not change the
first-binding arithmetic producer. These controls do not assert elaboration
receipts or execution simulation for the nonempty body. -/
def storedWidthArithmeticRequest (t : Source.IntTy) (op : BinOp)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  { widthArithmeticRequest t [("x", .u256)] op next memo sc with
    contract := { vars := [("stored", .prim .uint)] } }

/-- Primitive storage and a shadowed full-width tail satisfy the structural family. -/
theorem stored_width_arithmetic_input (t : Source.IntTy) (op : BinOp)
    (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    WidthArithmeticHeadInput (storedWidthArithmeticRequest t op next memo sc) := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[("stored", .uint)], rfl⟩, "x", t, [("x", .u256)], op, hop, rfl, rfl⟩

/-- Signed int8 multiplication produces a Source body with storage and shadowing. -/
theorem signed_narrow_stored_produced (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (storedWidthArithmeticRequest
      { Source.IntTy.u8 with signed := true } .mul next memo sc) = some s := by
  exact (stored_width_arithmetic_input _ _ (Or.inr (Or.inr rfl)) next memo sc).produced

/-- Unsigned uint8 subtraction produces a Source body with storage and shadowing. -/
theorem unsigned_narrow_stored_produced (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (storedWidthArithmeticRequest .u8 .sub next memo sc) = some s := by
  exact (stored_width_arithmetic_input _ _ (Or.inr (Or.inl rfl)) next memo sc).produced

/-- The model selects the same narrow width that the Source producer retains. -/
theorem narrow_add_selected :
    checkedNarrow? C [("x", .val .uint 8 [])]
      (.binop .add (.name "x") (.name "x")) = some (.uint, 8) := rfl

/-- Source checked uint8 addition overflows at 400; it is not full-width addition. -/
theorem narrow_source_add_overflow {D : Source.Layout} :
    Source.binVal true .add
      (.int 200 (by decide) : Source.Val D (.int Source.IntTy.u8))
      (.int 200 (by decide)) = Source.panic .arithmetic := by
  change Source.intRes Source.IntTy.u8 true 400 = Source.panic .arithmetic
  exact Source.intRes_overflow _ _ (by decide)

/-- The actual post-write producer emits the uint8 bound guard for x+x.
This substep receipt does not assert complete assignment/rollback simulation. -/
theorem narrow_add_post (next : Nat) :
    (narrowPost C (.name "x") (.binop .add (.name "x") (.name "x"))).runFrom
      scope ([("x", .val .uint 8 [])], next) =
    .ok ([.of (ECtx.toNCtx [("x", .val .uint 8 [])])
      (.assert (Solidity.Checked.cmpU .le rfl rfl (.simple (.local .here))
        (Solidity.Checked.litU 255 (by decide))))], ([("x", .val .uint 8 [])], next)) := by
  change (narrowCheck C .uint 8 (.name "x")).runFrom scope
    ([("x", .val .uint 8 [])], next) = _
  have checked : check C (ECtx.toNCtx [("x", .val .uint 8 [])]) .bool
      (inTyCond .uint 8 (.name "x")) = .ok
        (Solidity.Checked.cmpU .le rfl rfl (.simple (.local .here))
          (Solidity.Checked.litU 255 (by decide))) :=
    Solidity.Correctness.Panic.uint_narrow_condition_check [] "x" 8 (by decide)
  simp [narrowCheck_source, ElabM.runFrom, nctx, ctx, checkIn, ElabM.lift,
    checked, scope, bind, ReaderT.bind, StateT.bind, Except.bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, StateT.run', get,
    getThe, MonadStateOf.get, StateT.get, read, readThe, MonadReaderOf.read,
    ReaderT.read, StateT.lift, liftM, monadLift, MonadLift.monadLift]
  rfl

/-- The emitted post-write bound rejects 400, matching the Source overflow
boundary above. It is evaluated after the write, not at an operand value 200. -/
theorem narrow_add_guard_fails :
    (Solidity.Checked.cmpU .le rfl rfl (.simple (.local .here))
      (Solidity.Checked.litU 255 (by decide))).evalT
      ((State.init C).push (t := .val .uint) (uintOfNat 400)) = .ok false := by
  rfl

/-- Unused narrow integers and later shadowing coexist with a Boolean head. -/
def widthBooleanRequest (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  { booleanRequest next memo sc with input :=
      { (booleanRequest next memo sc).input with before :=
        ⟨([("b", .val .bool 256 []), ("x", .val .uint 8 []),
           ("b", .val .int 16 [])], next), memo⟩ } }

/-- The nonempty nested grammar uses the actual first Boolean binding. -/
theorem width_boolean_input (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    WidthBooleanSequenceInput (widthBooleanRequest next memo sc) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl⟩, ?_,
    ["b"], ?_, ?_⟩
  · intro q hq
    simp only [widthBooleanRequest, booleanRequest, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [WidthLocalShape]
  · exact .cons (.assign (by simp) (.bool true))
      (.cons (.whileLoop (.name (by simp))
        (.cons (.ite (.name (by simp))
          (.cons (.assign (by simp) (.bool false)) (.cons .cont .nil))
          (.cons .brk .nil)) .nil)) (.cons (.block .nil) .nil))
  · intro x hx
    have eq : x = "b" := by simpa using hx
    subst x
    rfl

/-- Kernel producer success only; no nonempty public elaboration receipt. -/
theorem width_boolean_produced (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthBooleanRequest next memo sc) = some s :=
  (width_boolean_input next memo sc).produced

/-- This nonempty width-family control lies outside the original producer. -/
theorem width_boolean_old_gap (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    produce (widthBooleanRequest next memo sc) = none := by
  cases h : produce (widthBooleanRequest next memo sc) with
  | none => rfl
  | some s =>
    obtain ⟨_, _, _, _, _, _, _, hL, _, _, _⟩ := produce_eq_some_iff.mp h
    simp [widthBooleanRequest, booleanRequest, Total.Decode.locals, Total.Decode.localTy] at hL

/-- Arbitrary structurally supported mixed caller locals retain genuine empty
production and all same-input produced-body evidence. -/
theorem scalar_caller_width_body (Γ : ECtx) (shape : ∀ q ∈ Γ, WidthLocalShape q.2)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let b := callerBody Γ next memo sc
    let u := callerEmitted C Γ next memo sc
    ∃ s b', b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m : Solidity.Lowering.V07.ContextMap b'.ctx u.Γ,
        b'.site = .loop ∧ u.Γ = (request b' u).context.ctx ∧
        u.output.names = (request b' u).context.names ∧
        Aligned m ∧ StorageTyped b'.E u.C ∧
        produceWidths (request b' u) = some s ∧
        Solidity.Correctness.Lowering.Sim.CheckedOverflowV4.Reads b' s := by
  apply WidthBooleanSequenceInput.produced_body rfl ?_
    (caller_production _ _ _ _ _) (caller_accepted _ _ _ _ _)
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl⟩,
    shape, [], .nil, by simp⟩

/-- The intrinsic target model admits this caller metadata even though seven
is not a Source integer width. Actual empty production and acceptance remain. -/
theorem invalid_width_caller_gap (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 7 [])]
    let b := callerBody Γ next memo sc
    let u := callerEmitted C Γ next memo sc
    @ProductionV2 productionNames b u ∧ Accepted u ∧
      produceWidths (request b u) = none := by
  refine ⟨caller_production _ _ _ _ _, caller_accepted _ _ _ _ _, ?_⟩
  cases h : produceWidths (request (callerBody [("x", .val .uint 7 [])] next memo sc)
      (callerEmitted C [("x", .val .uint 7 [])] next memo sc)) with
  | none => rfl
  | some s =>
    obtain ⟨_, _, _, _, _, _, _, hL, _, _, _⟩ := produceWidths_eq_some_iff.mp h
    simp [request, callerBody, emptyBody, Coverage.body, Total.Decode.Tables.locals,
      Total.Decode.tablesW, Total.Decode.localTyW, Total.Decode.primTy,
      Total.Decode.primElem] at hL

/-- Replacing only the resolved Source body cannot repair this producer gap:
all request fields are fixed by SameInput. No universal nonassociation is claimed. -/
theorem invalid_width_same_input_gap (next : Nat) (memo : CallMemo) (sc : ElabScope)
    (candidate : Body)
    (same : candidate.SameInput (callerBody [("x", .val .uint 7 [])] next memo sc)) :
    produceWidths (request candidate
      (callerEmitted C [("x", .val .uint 7 [])] next memo sc)) = none := by
  have eq : request candidate (callerEmitted C [("x", .val .uint 7 [])] next memo sc) =
      request (callerBody [("x", .val .uint 7 [])] next memo sc)
        (callerEmitted C [("x", .val .uint 7 [])] next memo sc) := by
    rcases same with ⟨site, raw, slots, scope, before⟩
    simp only [request, site, raw, slots, scope, before]
  rw [eq]
  exact (invalid_width_caller_gap next memo sc).2.2

/-- No existing Source integer type spells the target caller's exact seven bits.
This does not rule out a separately designed and proved encoding. -/
theorem no_source_integer_width_seven : ¬ ∃ t : Source.IntTy, t.bits = 7 := by
  rintro ⟨t, h⟩
  have valid := t.valid
  simp [h] at valid

#print axioms invalid_width_caller_gap
#print axioms invalid_width_same_input_gap
#print axioms no_source_integer_width_seven

#print axioms width_locals_decoded
#print axioms width_boolean_bound_names
#print axioms WidthBooleanSequenceInput.produced
#print axioms WidthBooleanSequenceInput.produced_body
#print axioms width_boolean_input
#print axioms width_boolean_old_gap
#print axioms width_boolean_produced
#print axioms scalar_caller_width_body

#print axioms WidthArithmeticHeadInput.produced
#print axioms WidthArithmeticHeadInput.produced_body
#print axioms width_arithmetic_input
#print axioms stored_width_arithmetic_input
#print axioms signed_narrow_stored_produced
#print axioms unsigned_narrow_stored_produced

#print axioms narrow_add_post
#print axioms narrow_add_guard_fails

#print axioms produceWidths_eq_some_iff
#print axioms produceWidths_aligned
#print axioms produceWidths_storageTyped
#print axioms width_produced_body
#print axioms integer_width_locals_decoded
#print axioms EmptyWidthInput.produced
#print axioms width_arithmetic_head_items
#print axioms integer_caller_width_produced
#print axioms narrow_caller_width_body
#print axioms width_arithmetic_produced
#print axioms narrow_add_selected
#print axioms narrow_source_add_overflow

#print axioms width_local_liftable
#print axioms width_locals_aligned
#print axioms narrow_caller_alignment
#print axioms signed_narrow_alignment

#print axioms ArithmeticHeadInput.produced
#print axioms ArithmeticHeadInput.associated
#print axioms arithmetic_head_input
#print axioms arithmetic_head_produced
#print axioms signed_mul_shadowed
#print axioms unsigned_sub_shadowed
#print axioms retained_arithmetic_input

#print axioms EmptyPrimitiveInput.booleanSequence
#print axioms BooleanSequenceInput.produced
#print axioms BooleanSequenceInput.associated
#print axioms boolean_sequence_input
#print axioms boolean_sequence_produced
#print axioms boolean_sequence_nonempty

#print axioms EmptyPrimitiveInput.produced
#print axioms EmptyPrimitiveInput.associated
#print axioms caller_production
#print axioms primitive_caller_associated
#print axioms narrow_caller_gap

#print axioms produce_spelling
#print axioms produce_eq_some_iff
#print axioms Spelling.aligned
#print axioms Spelling.storageTyped
#print axioms associated
#print axioms empty_production
#print axioms width_locals_preserve
#print axioms produceWidths_of_produce
#print axioms boolean_sequence_width_preserved
#print axioms arithmetic_width_preserved
#print axioms empty_produced
#print axioms empty_associated
#print axioms arithmetic_produced
#print axioms arithmetic_lowered
#print axioms arithmetic_accepted
#print axioms checked_narrowing

def mixedWidthArithmeticRequest (t : Source.IntTy) (tail : ECtx)
    (op : BinOp) (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  ⟨C, ⟨productionNames, none, [.assign (.name "x") (.binop op (.name "x") (.name "x"))],
    callerScope sc, ⟨(("x", .val (Solidity.Lowering.V07.integerPrim t) t.bits []) :: tail,
      next), memo⟩⟩, none⟩

/-- Arbitrary supported scalar tails, including repeated names, retain the
numeric head for checked x = x op x producer inference. -/
theorem mixed_width_arithmetic_produced (t : Source.IntTy) (tail : ECtx)
    (shape : ∀ q ∈ tail, WidthLocalShape q.2)
    (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (mixedWidthArithmeticRequest t tail op next memo sc) = some s := by
  apply MixedWidthArithmeticHeadInput.produced
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[], rfl⟩, "x", t, tail, op, hop, shape, rfl, rfl⟩

/-- uint8 subtraction keeps the numeric first x despite a later Boolean x
and signed int16 local. This proves producer success, not execution or a
nonempty public elaboration receipt. -/
theorem mixed_width_arithmetic_shadowed (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (mixedWidthArithmeticRequest Source.IntTy.u8
      [("x", .val .bool 256 []), ("y", .val .int 16 [])] .sub next memo sc) = some s := by
  apply mixed_width_arithmetic_produced
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [WidthLocalShape]
  · exact Or.inr (Or.inl rfl)

#print axioms MixedWidthArithmeticHeadInput.produced
#print axioms MixedWidthArithmeticHeadInput.produced_body
#print axioms mixed_width_arithmetic_produced
#print axioms mixed_width_arithmetic_shadowed

/-- Actual ordered raw updates for the finite arithmetic sequence controls. -/
def widthArithmeticSequenceRequest (t : Source.IntTy) (tail : ECtx)
    (ops : List BinOp) (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  { mixedWidthArithmeticRequest t tail .add next memo sc with
    input := { (mixedWidthArithmeticRequest t tail .add next memo sc).input with
      raw := ops.map (fun op => RawStmt.assign (.name "x") (.binop op (.name "x") (.name "x"))) } }

/-- Every finite list of supported arithmetic updates derives producer success;
there is no fixed length bound or public nonempty elaboration assumption. -/
theorem width_arithmetic_sequence_produced (t : Source.IntTy) (tail : ECtx)
    (shape : ∀ q ∈ tail, WidthLocalShape q.2) (ops : List BinOp)
    (allowed : ∀ op ∈ ops, op = .add ∨ op = .sub ∨ op = .mul)
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthArithmeticSequenceRequest t tail ops next memo sc) = some s := by
  apply WidthArithmeticSequenceInput.produced
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[], rfl⟩, "x", t, tail, ops, allowed, shape, rfl, rfl⟩

/-- Ordered uint8 updates include repetition and a later same-name Boolean.
This is producer inference, not overflow execution or rollback simulation. -/
theorem width_arithmetic_sequence_shadowed (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthArithmeticSequenceRequest Source.IntTy.u8
      [("x", .val .bool 256 [])] [.sub, .mul, .add, .sub] next memo sc) = some s := by
  apply width_arithmetic_sequence_produced
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    rfl
  · intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> simp

/-- The sequence family includes the empty list rather than requiring an update. -/
theorem width_arithmetic_sequence_empty (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthArithmeticSequenceRequest Source.IntTy.u8 [] [] next memo sc) = some s := by
  apply width_arithmetic_sequence_produced <;> simp

#print axioms width_arithmetic_sequence_items
#print axioms WidthArithmeticSequenceInput.produced
#print axioms WidthArithmeticSequenceInput.produced_body
#print axioms width_arithmetic_sequence_produced
#print axioms width_arithmetic_sequence_shadowed
#print axioms width_arithmetic_sequence_empty


/-- Raw caller locals and ordered updates remain parameters of this fixture. -/
def widthArithmeticLocalsRequest (locals : ECtx)
    (updates : List (String × Source.IntTy × BinOp))
    (next : Nat) (memo : CallMemo) (sc : ElabScope) : Total.Request :=
  ⟨C, ⟨productionNames, none, updates.map (fun q =>
    RawStmt.assign (.name q.1) (.binop q.2.2 (.name q.1) (.name q.1))),
    callerScope sc, ⟨(locals, next), memo⟩⟩, none⟩

/-- Structural caller shapes and first bindings derive producer success;
this is not a public nonempty elaboration or execution receipt. -/
theorem width_arithmetic_locals_produced (locals : ECtx)
    (shapes : ∀ q ∈ locals, WidthLocalShape q.2)
    (updates : List (String × Source.IntTy × BinOp))
    (bound : ∀ q ∈ updates, (q.2.2 = .add ∨ q.2.2 = .sub ∨ q.2.2 = .mul) ∧
      (locals.find? (fun v => v.1 == q.1)).map Prod.snd =
        some (.val (Solidity.Lowering.V07.integerPrim q.2.1) q.2.1.bits []))
    (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthArithmeticLocalsRequest locals updates next memo sc) = some s := by
  apply WidthArithmeticLocalsInput.produced
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[], rfl⟩, shapes, updates, bound, rfl⟩

/-- A Boolean prefix, two different numeric widths and later Boolean shadow
exercise actual nonzero first bindings, without an execution/simulation claim. -/
theorem width_arithmetic_locals_shadowed (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    ∃ s, produceWidths (widthArithmeticLocalsRequest
      [("flag", .val .bool 256 []), ("x", .val .uint 8 []),
        ("y", .val .uint 256 []), ("x", .val .bool 256 [])]
      [("x", Source.IntTy.u8, .sub), ("y", Source.IntTy.u256, .add),
        ("x", Source.IntTy.u8, .mul)] next memo sc) = some s := by
  apply width_arithmetic_locals_produced
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [WidthLocalShape]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

#print axioms width_local_index
#print axioms width_arithmetic_local_stmt
#print axioms width_arithmetic_locals_items
#print axioms WidthArithmeticLocalsInput.produced
#print axioms WidthArithmeticLocalsInput.produced_body
#print axioms width_arithmetic_locals_produced
#print axioms width_arithmetic_locals_shadowed

end Solidity.Examples.Lowering.Sim.CheckedOverflowV4
