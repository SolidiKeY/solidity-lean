import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistStoragePush

/-! Production `hoistWith` controls with observable receiver/statement callbacks.
These check elaboration state and refusals, not execution of the emitted program. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistStoragePush
open Semantics
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def C : Contract := { vars := [] }
private def R : RefTy := .array (.prim .uint)
private def seed : ECtx := [("keep", .val .bool)]
private def rows : ECtx := ("rows", .alias (.array (.ref R))
  [("[][]", 8), ("[]#string", 0)]) :: seed
private def shape : List (String × Nat) := [("[]", 8), ("#string", 0)]
private def x : String := toString (Var.fresh "sp" 9)
private def callbacks (mode : Nat) : ElabRec C := { (default : ElabRec C) with
  hoist := fun e => do
    if mode == 1 then throw "receiver refused"
    let .num 23 := e | throw "wrong receiver expression"
    unless (← get).2 == 7 && decide ((← get).1 = seed) &&
        !(← read).top && (← getThe CallMemo).starts == [("seed", 4)] do
      throw "wrong receiver input"
    set (rows, 9)
    modifyThe CallMemo fun m => { m with starts := ("receiver", 9) :: m.starts }
    pure ([.of [] .assumeFalse], .name "rows")
  elabStmtsP := fun ss => do
    let [.declStoragePush (.array (.named "uint8")) y (.name "rows")] := ss
      | throw "wrong generated declaration"
    unless y == x && (← get).2 == 10 && decide ((← get).1 = rows) &&
        !(← read).top && (← getThe CallMemo).starts == [("receiver", 9), ("seed", 4)] do
      throw "wrong generated state"
    if mode == 2 then throw "generated statement refused"
    if mode != 3 then
      modify fun (Γ, n) => ((y, .alias R [("[]", 16)]) :: Γ, n + 3)
    modifyThe CallMemo fun m => { m with starts := ("generated", 13) :: m.starts }
    pure [.of [] .revert] }
private def call (mode : Nat) :=
  hoistWith C (callbacks mode) (.call callValueName [.field (.num 23) "push"])
    { funs := [], top := false } (seed, 7) { starts := [("seed", 4)] }

/- The actual early return preserves the ordered prefixes, exact capture, full
locals/counter/memo and the shape restored after the generated callback. -/
#guard match call 0 with
  | .ok ((([.of _ .assumeFalse, .of _ .revert], .name y), (Γ, n)), m) =>
    y == x && n == 13 && decide (Γ = (x, .alias R shape) :: rows) &&
      m.starts == [("generated", 13), ("receiver", 9), ("seed", 4)] && m.bodies.isEmpty
  | _ => false
private def error? (mode : Nat) : Option String :=
  match call mode with | .error e => some e | .ok _ => none
/- Receiver refusal precedes synthesis, capture and the generated statement. -/
#guard error? 1 == some "receiver refused"
/- The generated statement sees the receiver's state and the advanced capture,
and its refusal precedes the final shape declaration. -/
#guard error? 2 == some "generated statement refused"
/- Shape declaration remains a real fallible production step after the callback. -/
#guard error? 3 == some s!"cannot attach metadata to undeclared local {x}"

/- Kernel controls for the joint framework's receiver-building primitives.
These are local obligations, not a discharge of arbitrary recursive hoists. -/
example (n : Nat) (e : RawExpr) : Above n (elabSize C e) := elabSize_above C n e
example (n : Nat) (T : RawTy) : Above n (elabNewTy C T) := elabNewTy_above C n T
example (n : Nat) (e : RawExpr) : Above n (elabOpTarget C e) := elabOpTarget_above C n e
example (n : Nat) (e : RawExpr) : Above n (elabIncTarget C e) := elabIncTarget_above C n e
example (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (hh : ∀ e, Above n (h e)) (args : List RawExpr) (d : Bool) (ts : List (Option PrimTy)) :
    Above n (eagerArgsWith C h args d ts) := eagerArgs_above C n h hh args d ts
example (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr)) (e : RawExpr)
    (hh : Above n (h e)) : Above n ((liftM (Except.ok e : Except String RawExpr) : ElabM RawExpr) >>= h) :=
  above_liftM_bind fun a ha => by cases ha; exact hh

#print axioms hoistWith_storagePush_run
#print axioms hoistWith_storagePush_receiver_error
#print axioms hoistWith_storagePush_generated_error
#print axioms hoistWith_storagePush_floor

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistStoragePush
