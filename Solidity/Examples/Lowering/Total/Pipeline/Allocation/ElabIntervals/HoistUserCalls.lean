import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistUserCalls

/-! Concrete controls for the user-call floor helpers. The callbacks below
are stand-ins; these checks do not prove the parent's recursive obligations. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistUserCalls

open Semantics
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open ElabAgree.HoistStructConditional

variable [FreshNames]

example (name : Name) (a : RawExpr) :
    captureDecl name (("value", .prim .uint), a) "se7" =
      .decl (rawTyW (structWidths name) (.prim .uint) "value") "se7" (some a) := rfl

example (name : Name) (R : RefTy) (a : RawExpr) :
    captureDecl name (("value", .ref R), a) "mv7" =
      .declMemory (rawTyW (structWidths name) (.ref R) "value") "mv7" (some a) := rfl

/-- Scalar capture advances the actual caller counter and retains locals/memo. -/
example (C : Contract) (name : Name) (a : RawExpr) (sc : ElabScope)
    (Γ : ECtx) (m : CallMemo) :
    run (fieldCapture C (fun _ => pure []) name (("value", .prim .uint), a)
      ⟨[], []⟩) sc (Γ, 7) m =
      .ok ((.yield ⟨[], [.name (toString (Var.fresh "se" 7))]⟩, (Γ, 8)), m) := rfl

/-- Reference capture has a distinct base while retaining the complete state. -/
example (C : Contract) (name : Name) (R : RefTy) (a : RawExpr) (sc : ElabScope)
    (Γ : ECtx) (m : CallMemo) :
    run (fieldCapture C (fun _ => pure []) name (("value", .ref R), a)
      ⟨[], []⟩) sc (Γ, 7) m =
      .ok ((.yield ⟨[], [.name (toString (Var.fresh "mv" 7))]⟩, (Γ, 8)), m) := rfl

/-- Lookup refusal is exact and invokes no callback. -/
example (C : Contract) (rc : ElabRec C) (f : String) (P : SProg C)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    run (userCallResult C rc f P args) { sc with funs := [] } st m =
      .error s!"{f} is not a function declared before this one" := rfl

/-- A declared procedure refuses a value context before invoking a call. -/
example (C : Contract) (rc : ElabRec C) (P : SProg C) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) :
    run (userCallResult C rc "silent" P [])
      { sc with funs := [("silent", { params := [], body := [] })] } st m =
      .error "silent returns no value" := rfl

/-- Multiple return values retain the tuple-assignment refusal. -/
example (C : Contract) (rc : ElabRec C) (P : SProg C) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) :
    run (userCallResult C rc "pair" P [])
      { sc with funs := [("pair", { params := [], body := [], rets := [("a", .prim .uint), ("b", .prim .bool)] })] } st m =
      .error "pair returns 2 values, which a tuple assignment takes" := rfl

#print axioms hoistWith_struct_above
#print axioms userCallResult_above
#print axioms hoistWith_userCallSuffix
#print axioms userCallSuffix_declared_above

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistUserCalls
