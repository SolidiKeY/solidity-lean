import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt
import Solidity.Syntax.Elab.Panic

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

/-- H7535: the accepted empty loop retains `some .checking` in actual production. -/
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

#print axioms produce_spelling
#print axioms produce_eq_some_iff
#print axioms Spelling.aligned
#print axioms Spelling.storageTyped
#print axioms associated
#print axioms empty_production
#print axioms empty_produced
#print axioms empty_associated
#print axioms arithmetic_produced
#print axioms arithmetic_lowered
#print axioms arithmetic_accepted
#print axioms checked_narrowing
end Solidity.Examples.Lowering.Sim.CheckedOverflowV4
