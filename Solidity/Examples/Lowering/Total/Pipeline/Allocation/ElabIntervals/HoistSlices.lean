import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistSlices

/-! Executable controls of the selected arms with explicit stand-in callbacks.
These checks exercise allocation and refusals, not the partial whole-run knot
or external EVM behavior. The imported floor exports are kernel proofs. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistSlices
open Semantics
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

private def C : Contract := { vars := [] }
private def view : RawExpr := .call "#sliceDesc" [.name "input", .num 0, .num 1]

-- Every generated block allocates once, including an empty prelude. Declare
-- uint temporaries so the captured-index guard exercises the real checkIn.
private def runBlock (ss : List RawStmt) : ElabM (SProg C) := do
  let _ ← freshCapture "se"
  for s in ss do
    match s with
    | .decl (.named "uint") x _ => declare C x (.val .uint)
    | _ => pure ()
  pure []

private def rc : ElabRec C := { (default : ElabRec C) with
  hoist := fun e => pure ([], match e with
    | .name "complex" => .binop .add (.num 1) (.num 2)
    | _ => e)
  elabStmtsP := runBlock }

private def observe (r : ElabRec C) (E : Ty) (e : RawExpr) : Except String Nat :=
  (run (hoistWith C r e) { funs := [] } ([ ("input", .mem (.array E)) ], 5) {}).map
    fun result => result.1.2.2

private def succeedsAt (x : Except String Nat) (n : Nat) : Bool :=
  match x with | .ok k => k == n | .error _ => false
private def refuses (x : Except String Nat) (s : String) : Bool :=
  match x with | .error e => e == s | .ok _ => false

-- Four own captures and two block callbacks; fixed primitive rows add two.
#guard succeedsAt (observe rc (.prim .uint) (.call "#sliceCopy" [view])) 11
#guard succeedsAt (observe rc (.ref (.fixed (.prim .uint) 2))
  (.call "#sliceCopy" [view])) 13
-- One own capture plus the generated allocation/write block callback.
#guard succeedsAt (observe rc (.prim .uint) (.call "#array" [.num 7, .num 8])) 7
-- View-opening capture and prelude callback precede transformed recursion.
#guard succeedsAt (observe rc (.prim .uint) (.call "#sliceAt" [view, .num 0])) 7
#guard succeedsAt (observe rc (.prim .uint) (.call "#sliceLength" [view])) 7
#guard succeedsAt (observe rc (.prim .uint) (.call "#sliceDecode" [view, .name "uint"])) 7
-- Direct index versus a recursively transformed, captured index.
#guard succeedsAt (observe rc (.prim .uint)
  (.call "#sliceIndex" [.num 0, .num 9, .num 2, .num 9])) 5
#guard succeedsAt (observe rc (.prim .uint)
  (.call "#sliceIndex" [.num 0, .num 9, .name "complex", .num 9])) 7

-- A raw view generates a nonempty prelude, unlike an explicit descriptor.
private def refusePrelude : ElabRec C := { rc with elabStmtsP := fun
  | [] => runBlock []
  | _ => throw "generated prelude" }
#guard refuses (observe refusePrelude (.prim .uint) (.call "#sliceLength"
  [.call "#sliceRaw" [.name "input", .num 0, .num 1]])) "generated prelude"

private def failBlock : ElabRec C := { rc with elabStmtsP := fun _ => throw "callback refusal" }
-- Earlier shape/type refusals are distinct from a reached callback's refusal.
#guard refuses (observe failBlock (.prim .uint) (.call "#sliceAt" [.num 0, .num 0]))
  "internal: a slice descriptor"
#guard refuses (observe failBlock (.prim .uint) (.call "#array" []))
  "an inline array is nonempty"
#guard refuses (observe failBlock (.prim .uint) (.call "#array" [.num 7])) "callback refusal"
#guard refuses (observe failBlock (.prim .uint) (.call "#sliceLength" [view])) "callback refusal"
#guard refuses (observe rc (.ref (.array (.prim .uint))) (.call "#sliceCopy" [view]))
  "sliceReferenceCopyUnsupported: a slice reference element needs a fixed primitive row; other reference shapes are refused"

/-- The selected floor is available at every floor and record, with its actual
folded constructor premise and explicit local callback obligations. -/
example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e v : RawExpr) (he : e.foldConst = .ok (.call "#sliceCopy" [v])) :
    Above n (hoistWith D r e) := hoistWith_sliceCopy_above D n r hr e v he

example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e : RawExpr) (b i : RawExpr) (width : Nat)
    (he : e.foldConst = .ok (.call "#bytesIndex" [b, i, .num width])) :
    Above n (hoistWith D r e) := hoistWith_bytesIndex_above D n r hr e b i width he

example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e : RawExpr) (off len k past : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceIndex" [off, len, k, past])) :
    Above n (hoistWith D r e) := hoistWith_sliceIndex_above D n r hr e off len k past he

example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e : RawExpr) (v k : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceAt" [v, k])) :
    Above n (hoistWith D r e) := hoistWith_sliceAt_above D n r hr e v k he

example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e : RawExpr) (v : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceLength" [v])) :
    Above n (hoistWith D r e) := hoistWith_sliceLength_above D n r hr e v he

example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e : RawExpr) (v : RawExpr) (rest : List RawExpr)
    (he : e.foldConst = .ok (.call "#sliceDecode" (v :: rest))) :
    Above n (hoistWith D r e) := hoistWith_sliceDecode_above D n r hr e v rest he

example [FreshNames] (D : Contract) (n : Nat) (r : ElabRec D) (hr : HoistFloors D n r)
    (e : RawExpr) (args : List RawExpr)
    (he : e.foldConst = .ok (.call "#array" args)) :
    Above n (hoistWith D r e) := hoistWith_array_above D n r hr e args he

/-- A callback that rewinds the counter cannot supply the required floor. -/
example : ¬ Above 5 (do modify fun (Γ, _) => (Γ, 0); (pure () : ElabM Unit)) := by
  intro h
  have bad := h { funs := [] } ([], 5) {} () ([], 0) {} (Nat.le_refl _) rfl
  omega

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistSlices
