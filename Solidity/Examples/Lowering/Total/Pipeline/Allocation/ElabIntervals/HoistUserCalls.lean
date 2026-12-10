import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistUserCalls

/-! Concrete controls for the user-call floor helpers. The callbacks below
are stand-ins; these checks do not prove the parent's recursive obligations. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistUserCalls

open Semantics
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open ElabAgree.HoistStructConditional

section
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

/-- A concrete floor application also checks the generated-declaration interface. -/
example (C : Contract) (n : Nat) (name : Name) (member : (Name × Ty) × RawExpr)
    (r : MProd (SProg C) (List RawExpr)) :
    Above n (fieldCapture C (fun _ => pure []) name member r) :=
  fieldCapture_above C n _ name member r (fun _ => above_pure _ _)

#print axioms hoistWith_struct_above
#print axioms userCallResult_above
#print axioms hoistWith_userCallSuffix
#print axioms userCallSuffix_declared_above
#print axioms userCallSuffix_named_above

end

namespace Controls
open Semantics Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def C : Contract := { vars := [], funs := [("push", {params := [], rets := [("r", .prim .uint)], body := []})] }
private def words : RefTy := .array .uint
private def tick {α : Type} (tag : String) (k : Nat) (a : α) : ElabM α := do
  modify fun (Γ, n) => (Γ, n + k)
  modifyThe CallMemo fun m => {m with starts := (tag, k) :: m.starts}
  pure a
private def rc : ElabRec C := { elabRec C () with
  hoist := fun e => tick "receiver" 2 ([], e)
  hoistCallArgs := fun _ args => tick "arguments" 1 ([], args)
  elabCall := fun _ _ _ _ _ => tick "scalar" 10 []
  elabStorageCall := fun _ _ _ bind => do tick "storage" 20 [← ElabM.lift (bind [] (.user "ret"))]
  elabMemCall := fun _ _ R bind => match R with
    | .array (.prim .uint) => do tick "memory" 30 [← ElabM.lift (bind [] (.user "ret") rfl)]
    | _ => throw "unexpected memory type"
  fnMemoryDispatch := fun _ _ _ => tick "dispatch" 40 ([], .name "dispatched")
  elabStmtsP := fun ss => match ss with
    | [.declStoragePush _ x _] => do declare C x (.alias words); tick "push" 50 []
    | _ => throw "unexpected statements" }
private def scope : ElabScope := {funs := [
  ("s", {params := [], rets := [("r", .prim .uint)], body := []}),
  ("a", {params := [], rets := [("r", .ref words)], retStorage := true, body := []}),
  ("m", {params := [], rets := [("r", .ref words)], retMem := true, body := []})]}
private def typed (ty : String) : ECtx := [("f", .val .uint 256 [("#" ++ ty, 0)])]
private def go (f : String) (args : List RawExpr) (Γ : ECtx := []) (sc := scope) :=
  run (userCallSuffix C rc f args) sc (Γ, 3) {}
example : go "s" [] = .ok ((([.of [] (.declLocal .uint (.fresh "se" 4) none)], .name "se4"),
    ([("se4", .val .uint 256)], 15)), {starts := [("scalar",10),("arguments",1)]}) := rfl
example : go "a" [] = .ok ((([.of [(.user "ret", .alias words)]
    (.declStorage words (.fresh "sp" 4) (some (.path (.alias .here))))], .name "sp4"), ([("sp4", .alias words)], 25)),
    {starts := [("storage",20),("arguments",1)]}) := rfl
example : go "m" [] = .ok ((([.of [(.user "ret", .mem words)]
    (.declMem words (.fresh "mv" 4) (some (.alias (.var .here rfl))) rfl rfl)], .name "mv4"), ([("mv4", .mem words)], 35)),
    {starts := [("memory",30),("arguments",1)]}) := rfl
private def success (f : String) (args : List RawExpr) (locals : ECtx) (sc : ElabScope)
    (x : String) (out : ECtx) (n : Nat) (tags : List (String × Nat)) (decl : Option Nat := none) : Bool :=
  match go f args locals sc with
  | .ok (((P, .name y), (Γ, k)), memo) =>
    let program := match decl, P with
      | none, [] => true
      | some i, [⟨_, _, .declLocal .uint (.fresh "se" j) none⟩] => i == j
      | _, _ => false
    program && y == x && Γ == out && k == n && memo.starts == tags && memo.bodies.isEmpty
  | _ => false
#guard [("f", []), (callValueName, [.name "f"])].all fun (f, args) => success f args (typed "function()returns(uint)") {funs := []} "se3"
  (("se3", .val .uint 256) :: typed "function()returns(uint)") 14 [("scalar",10)] (some 3)
#guard [("f", []), (callValueName, [.name "f"])].all fun (f, args) => success f args (typed "function()returns(bytesmemory)") {funs := []} "dispatched"
  (typed "function()returns(bytesmemory)") 43 [("dispatch",40)]
example : go callValueName [] = .error "internal: a call through a value with no callee" := rfl
private def refuses (f : String) (args : List RawExpr) (Γ : ECtx) (msg : String) : Bool :=
  match go f args Γ {funs := []} with | .error e => e == msg | _ => false
#guard ["function(", "function()", "function()returns(uint,bool)"].all fun ty =>
  refuses "f" [] (typed ty) "f(…) returns one value where a value stands"
#guard refuses "f" [] (typed "function()returns(Unknown)") "f(…) returns a Unknown, not a value type"
private def nested : ECtx := [("v", .alias (.array (.array .uint)) [("[][]",8),("[][]",8)])]
#guard success callValueName [.field (.name "v") "push"] nested {funs := []} "sp5"
  (("sp5", .alias words [("[]",8),("[]",8)]) :: nested) 56 [("push",50),("receiver",2)]
#guard success callValueName [.field (.num 0) "push"] [] {funs := []} "se5"
  [("se5", .val .uint 256)] 16 [("scalar",10),("receiver",2)] (some 5)
private def SC (ordered : Bool) : Contract := { vars := [], evalOrder := { binaryLeftToRight := ordered } }
private def fields (ordered : Bool) : List RawStmt → ElabM (SProg (SC ordered))
  | [.decl (.named "uint") "se0" (some (.num 1))] => pure []
  | [.declMemory (.named "Token") "mv1" (some (.name "t"))] => pure []
  | [.declMemory (.named "Account") "mv2" none,
      .assign (.field (.name "mv2") "balance") (.name "se0"),
      .assign (.field (.name "mv2") "token") (.name "mv1")] => pure []
  | [.declMemory (.named "Account") "mv0" none,
      .assign (.field (.name "mv0") "balance") (.num 1),
      .assign (.field (.name "mv0") "token") (.name "t")] => pure []
  | _ => throw "unexpected generated declarations or writes"
example (ordered : Bool) :
    run (structLiteral (SC ordered) (fields ordered) "Account" [.num 1, .name "t"]) {funs := []} ([], 0) {} =
      .ok ((([], .name (if ordered then "mv2" else "mv0")), ([], if ordered then 3 else 1)), {}) := by
  cases ordered <;> rfl
example : run (structLiteral (SC true) (fields true) "Account" [.num 1]) {funs := []} ([], 0) {} =
    .error "Account has 2 members, not 1" := rfl
end Controls

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistUserCalls
