import Solidity.Correctness.Elab.CallBodyCut

/-! Cold-memo declared-call controls of the actual knotF callback record.
The checks retain body effects in the final state; they assert no EVM claim. -/
namespace Solidity.Examples.ElabTotal.CallBodyCut
open Solidity Semantics ElabAgree

private def C0 : Contract :=
  {vars := [], funs := [("entered", {params := [], body := [.eval []]})]}

/-- A body-only callback that leaves observable numbering and memo effects. -/
private def bodyHook (s : RawStmt) : ElabM (SProg C0) := do
  if (← read).top then throw "body did not enter"
  if !(← read).funs.isEmpty then throw "callee prefix was not installed"
  match s with
  | .eval [] => pure ()
  | _ => throw "unexpected prepared body"
  modify fun (Γ, n) => (Γ, n + 3)
  modifyThe CallMemo fun m => {m with starts := ("body-entered", 23) :: m.starts}
  pure []

private def full : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .stmt s => bodyHook s
  | .hoist _ => throw "unexpected hoist callback"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected nested call"

private def parent : ElabV2.Call :=
  .callRet "entered" [] none 256 false false false false
private def caller : ElabScope := {funs := C0.funs, top := true}
private def potential (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0
private def below : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  ElabV2.cut (ElabV3.weightedRank C0 potential)
    (ElabV3.weightedRank C0 potential parent caller) full

/-- Retain the successful program as well as both resulting state layers. -/
private def enteredRun (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)) :=
  knotF C0 k parent caller ([], 7) {}

/- A cold memo cannot skip the callback: its unique marker and numbering
increment must survive an actual entered declared call on both sides. -/
#guard match enteredRun full with
  | .ok ((_, ([], 10)), memo) => memo.starts.contains ("body-entered", 23)
  | _ => false

#guard match enteredRun below with
  | .ok ((_, ([], 10)), memo) => memo.starts.contains ("body-entered", 23)
  | _ => false

/-- A consumer can choose a concrete syntax potential and use the theorem
in the cut-to-full orientation required by stability, through recursive runFrom. -/
example
    (hm : ∀ h ty as, ([] = h :: as ∨ (h = .name "entered" ∧ as = [])) →
      Agree caller ((callBodyRec C0 full).fnMemoryDispatch h ty as)
        ((callBodyRec C0 below).fnMemoryDispatch h ty as))
    (hv : ∀ h as, [] = h :: as →
      Agree caller ((callBodyRec C0 full).callValue h as none 256 false)
        ((callBodyRec C0 below).callValue h as none 256 false))
    (hd : ∀ ty, Agree caller ((callBodyRec C0 full).fnDispatch "entered" ty [] none 256 false)
      ((callBodyRec C0 below).fnDispatch "entered" ty [] none 256 false))
    (st : ECtx × Nat) :
    (knotF C0 below parent).runFrom caller st =
      (knotF C0 full parent).runFrom caller st := by
  exact ((knotF_call_cut_agree C0 potential full caller "entered" [] none 256
    false false false false hm hv hd).runFrom st).symm

end Solidity.Examples.ElabTotal.CallBodyCut
