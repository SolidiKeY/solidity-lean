import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Checked memory-return preparation, candidate/refusal and failure-policy cases. -/
namespace Solidity.Examples.ElabTotal.CallMemoryDispatch
open Solidity ElabAgree Semantics

private def C0 : Contract := { vars := [] }
private def memTy := "function()returns(bytesmemory)"
private def arrayTy := "function()returns(uint[]memory)"
private def g : FunDecl := {
  params := [], rets := [("r", .ref (.array (.prim .uint)))], retMem := true, body := [] }
private def C1 : Contract := { vars := [], funs := [("g", g)] }

private def error? {α : Type} (x : ElabM α) (sc : ElabScope := { funs := [] }) : Option String :=
  match x.runFrom sc ([], 1) with
  | .error e => some e
  | .ok _ => none

/-- A production refusal is independent of every callback and initial state. -/
example [FreshNames] (C : Contract) (rc : PanicProducerRec C) (h : RawExpr)
    (args : List RawExpr) :
    fnMemoryDispatchWith C rc h "uint" args =
      throw "memory dispatch needs an internal signature with one memory return" := by
  rfl

private theorem memParts : fnParts? memTy = some ([], ["bytesmemory"], false) := by
  rw [Correctness.Lowering.Total.FunctionTypeParserLaws.fnParts?_mk]
  decide

/-- Kernel-checked successful memory-return preparation, with its joint output. -/
example : (memoryDispatchPrefix C0 (.num 0) memTy []).runFrom { funs := [] } ([], 1) =
    .ok (⟨[.decl (.named memTy) "se1" (some (.num 0))], .named "bytes", "mv2", [],
      .name "se1", []⟩, ([], 3)) := by
  unfold memoryDispatchPrefix
  rw [memParts]
  rfl

-- Signature, return location/type, argument count, and unsupported parameter
-- refusals occur before either supplied callback can run.
#guard error? (memoryDispatchPrefix C0 (.num 0) "uint" []) ==
  some "memory dispatch needs an internal signature with one memory return"
#guard error? (memoryDispatchPrefix C0 (.num 0) "function()externalreturns(bytesmemory)" []) ==
  some "memory dispatch needs an internal signature with one memory return"
#guard error? (memoryDispatchPrefix C0 (.num 0) "function()returns(uint)" []) ==
  some "memory dispatch returns a uint, not a memory reference"
#guard error? (memoryDispatchPrefix C0 (.num 0) "function()returns(uint[]storage)" []) ==
  some "memory dispatch returns a uint[]storage, not a memory reference"
#guard error? (memoryDispatchPrefix C0 (.num 0) memTy [.num 1]) ==
  some "memory dispatch takes 0 arguments, not 1"
#guard error? (memoryDispatchPrefix C0 (.num 0) "function(mystery)returns(bytesmemory)" [.num 1]) ==
  some "memory dispatch: a function type with a mystery parameter is not modelled"

-- Zero arguments still capture the tag first, then allocate the memory
-- destination, advancing the counter twice and retaining the actual return type.
#guard match (memoryDispatchPrefix C0 (.num 0) memTy []).runFrom { funs := [] } ([], 1) with
  | .ok (d, ([], 3)) => match d.pre, d.dstTy, d.tag with
    | [.decl (.named ty) t (some (.num 0))], .named "bytes", .name tag =>
      ty == memTy && t == "se1" && tag == t && d.dst == "mv2" && d.cands.isEmpty
    | _, _, _ => false
  | _ => false

-- Nonzero arguments go through dispatchCaptures: the legacy schedule keeps
-- a pure tag in place; source order captures it before the argument.
#guard match (memoryDispatchPrefix C0 (.name "f") "function(uint)returns(bytesmemory)" [.num 7]).runFrom
    { funs := [] } ([], 1) with
  | .ok (d, ([], 3)) => match d.pre, d.tag, d.actuals with
    | [.decl (.named "uint") "se1" (some (.num 7))], .name "f", [.name "se1"] => d.dst == "mv2"
    | _, _, _ => false
  | _ => false

private def sourceOrder : Contract := { C0 with evalOrder := { binaryLeftToRight := true } }
#guard match (memoryDispatchPrefix sourceOrder (.name "f") "function(uint)returns(bytesmemory)" [.num 7]).runFrom
    { funs := [] } ([], 1) with
  | .ok (d, ([], 4)) => match d.pre, d.tag, d.actuals with
    | [.decl (.named _) "se1" (some (.name "f")), .decl (.named "uint") "se2" (some (.num 7))],
        .name "se1", [.name "se2"] => d.dst == "mv3"
    | _, _, _ => false
  | _ => false

-- Candidate tags are the positions in the actual contract, and the second
-- statement is its actual fold, including the selected memory-return call.
#guard match (memoryDispatchPrefix C1 (.name "g") arrayTy []).runFrom
    { funs := [("g", g)] } ([], 1) with
  | .ok (d, _) => d.cands == [("g", 1)] &&
    match d.dstTy, d.dispatch { funs := [("g", g)] } with
    | .array (.named "uint"),
        .ite (.binop .eqB (.name "se1") (.num 1))
          [.assign (.name "mv2") (.call "g" [])] [.revert] => true
    | _, _ => false
  | _ => false

private def taken : Contract := { C1 with inits := [("x", .name "g")] }
#guard error? (memoryDispatchPrefix taken (.name "g") arrayTy []) ==
  some "memory dispatch may call g, which is not declared before this function"

-- Both flags independently preserve the production Panic(0x51) payload.
private def fallback (selfFrame retainFailureData : Bool) : Bool :=
  match (memoryDispatchPrefix C0 (.num 0) memTy []).runFrom { funs := [] } ([], 1) with
  | .ok (d, _) =>
    match d.dispatch { funs := [], selfFrame, retainFailureData } with
    | .revertRaw e => e.bytesLit? == some ((encodePanic 0x51).map UInt8.toNat)
    | _ => false
  | _ => false
#guard fallback true false
#guard fallback false true
#guard fallback true true

/-- info: 'Solidity.ElabAgree.fnMemoryDispatchWith_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnMemoryDispatchWith_prefix
/-- info: 'Solidity.ElabAgree.fnMemoryDispatchWith_callbacks_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnMemoryDispatchWith_callbacks_agree
/-- info: 'Solidity.ElabAgree.elabRecWithCallbacks_fnMemoryDispatch_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms elabRecWithCallbacks_fnMemoryDispatch_agree

end Solidity.Examples.ElabTotal.CallMemoryDispatch
