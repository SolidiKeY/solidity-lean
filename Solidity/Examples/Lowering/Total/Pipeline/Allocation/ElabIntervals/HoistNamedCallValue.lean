import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistNamedCallValue

/-! Executed controls of the original `hoistWith` named-value route.
Callbacks check argument order, entry locals/counter and selected scope fields,
then deliberately alter context and memo. These controls are model computations, not external EVM tests. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistNamedCallValue
open Semantics
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistNamedCallValue

private def C0 : Contract := {vars := []}
private def initial (ty : String) : ECtx :=
  [("fp", .val .uint 256 [("#" ++ ty, 0)])]
private def scalarTy := "function(uint,uint)returns(bytes2)"
private def memoryTy := "function(uint,uint)returns(bytesmemory)"
private def args : List RawExpr := [.num 19, .num 23]
private def scope : ElabScope := {funs := [], top := true, unchecked := true}
private def memo : CallMemo := {starts := [("seed", 3)]}

private def argsGood : List RawExpr → Bool
  | [.num 19, .num 23] => true
  | _ => false
private def calleeGood : RawExpr → Bool
  | .name "fp" => true
  | _ => false

private def scalar : ElabRec C0 := {(default : ElabRec C0) with
  elabCall := fun f as result width new => do
    if f != "fp" || !(argsGood as) || result != some (.fresh "se" 7, .uint) ||
        width != 16 || !new then throw "scalar request changed"
    let sc ← read
    if !sc.top || !sc.unchecked || !sc.funs.isEmpty then throw "scalar scope changed"
    if (← get) != (initial scalarTy, 8) then throw "scalar state changed"
    if (← getThe CallMemo).starts != memo.starts || !(← getThe CallMemo).bodies.isEmpty then throw "scalar memo changed"
    modify fun (Γ, k) => (("kept", .val .bool 256 []) :: Γ, k + 2)
    modifyThe CallMemo fun m => {m with starts := ("scalar", 8) :: m.starts}
    pure []}

private def scalarDecl {Γ Γ' : Ctx} (s : Stmt C0 Γ Γ') : Bool :=
  match s with
  | .declLocal p x value => p == .uint && x == .fresh "se" 7 && value.isNone
  | _ => false

#guard match hoistWith C0 scalar (.call "fp" args) scope (initial scalarTy, 7) memo with
  | .ok ((([statement], .name result), (locals, k)), m) =>
    statement.Γ == (initial scalarTy).toNCtx && scalarDecl statement.s &&
      result == "se7" && k == 10 &&
      locals == [("se7", .val .uint 16 [("#bytes", 2)]),
        ("kept", .val .bool 256 []), ("fp", .val .uint 256 [("#" ++ scalarTy, 0)])] &&
      m.starts == [("scalar", 8), ("seed", 3)] && m.bodies.isEmpty
  | _ => false

private def memory : ElabRec C0 := {(default : ElabRec C0) with
  fnMemoryDispatch := fun h ty as => do
    if !(calleeGood h) || ty != memoryTy || !(argsGood as) then throw "memory request changed"
    let sc ← read
    if !sc.top || !sc.unchecked || !sc.funs.isEmpty then throw "memory scope changed"
    if (← get) != (initial memoryTy, 7) then throw "memory state changed"
    if (← getThe CallMemo).starts != memo.starts || !(← getThe CallMemo).bodies.isEmpty then throw "memory memo changed"
    set (([("memory-result", .mem (.array .uint) [])] : ECtx), 12)
    modifyThe CallMemo fun m => {m with starts := ("memory", 7) :: m.starts}
    pure ([], .name "memory-result")}

#guard match hoistWith C0 memory (.call "fp" args) scope (initial memoryTy, 7) memo with
  | .ok ((([], .name "memory-result"), (locals, k)), m) =>
    locals == [("memory-result", .mem (.array .uint) [])] && k == 12 &&
      m.starts == [("memory", 7), ("seed", 3)] && m.bodies.isEmpty
  | _ => false

private def refused (ty error : String) : Bool :=
  match hoistWith C0 (default : ElabRec C0) (.call "fp" args) scope (initial ty, 7) memo with
  | .error actual => actual == error
  | _ => false

#guard refused "function()" "fp(…) returns one value where a value stands"
#guard refused "function()returns(uint,uint)" "fp(…) returns one value where a value stands"
#guard refused "function()returns(mystery)" "fp(…) returns a mystery, not a value type"

-- Check the exported branch API and reject nonstandard transitive axioms.
-- These reports concern the branch lemmas, not the parent whole-run goal.
#print axioms namedValue_memory_eq
#print axioms namedValue_scalar_eq
#print axioms namedDecision_typed_run
#print axioms namedDecision_untyped_run
#print axioms namedValue_memory_above
#print axioms scalarTail_above
#print axioms namedValue_no_parts
#print axioms namedValue_wrong_arity
#print axioms namedValue_nonvalue
#print axioms namedDecision_memory_floor
#print axioms namedDecision_scalar_floor

open Lean Elab Command in
run_elab do
  for target in [``namedValue_memory_eq,
      ``namedValue_scalar_eq,
      ``namedDecision_typed_run,
      ``namedDecision_untyped_run,
      ``namedValue_memory_above,
      ``scalarTail_above,
      ``namedValue_no_parts,
      ``namedValue_wrong_arity,
      ``namedValue_nonvalue,
      ``namedDecision_memory_floor,
      ``namedDecision_scalar_floor] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistNamedCallValue
