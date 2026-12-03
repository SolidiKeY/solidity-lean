import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace

namespace Solidity.Examples.ElabTotal.HoistArgumentTrace

open Solidity Semantics ElabAgree

private def C : Contract := { vars := [] }
private def sc : ElabScope := { funs := [], top := false }
private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0

private def marker : DecodeKnot C
  | .hoist (.call "traceAccept" []) => do
    modify fun (Γ, n) => (Γ, n + 7)
    modifyThe CallMemo fun memo => { memo with starts := ("arg", 1) :: memo.starts }
    pure ([], .num 5)
  | .hoist (.call "traceRefuse" []) => throw "second argument refused"
  | _ => throw "unexpected recursive entry"

private def accepted : List RawExpr := [.call "traceAccept" [], .num 11]
private def refused : List RawExpr := [.call "traceAccept" [], .call "traceRefuse" []]

/-- The production trace gives cut agreement for these actual argument lists,
including the state and memo threaded through the successful callback. -/
example [FreshNames] (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C (ElabV2.cut rank 1 marker)).hoistArgs args sc st memo =
      (callBodyRec C marker).hoistArgs args sc st memo := by
  obtain ⟨sites, trace⟩ :=
    ElabAgree.HoistArgumentTrace.callBodyHoistArgs_trace C marker args sc st memo
  exact (trace.cut_run rank 1 (fun _ _ => Nat.zero_lt_succ 0)).symm

#guard match (callBodyRec C marker).hoistArgs accepted sc ([], 5) { starts := [("seed", 4)] } with
  | .ok ((([], [.num first, .num last]), ([], counter)), memo) =>
    first == 5 && last == 11 && counter == 12 && memo.starts == [("arg", 1), ("seed", 4)]
  | _ => false

#guard match (callBodyRec C marker).hoistArgs refused sc ([], 5) { starts := [("seed", 4)] } with
  | .error msg => msg == "second argument refused"
  | .ok _ => false

end Solidity.Examples.ElabTotal.HoistArgumentTrace
