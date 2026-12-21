import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Production try/catch controls. These check elaboration, not EVM execution. -/
namespace Solidity.Examples.ElabTotal.StmtTryConditional
open Solidity Semantics ElabAgree

private def C0 : Contract := { vars := [] }
private def hook : DecodeKnot C0 := fun i => match i with
  | .stmt (.eval [.num tag]) => do
    let sc ← read
    unless sc.top == (tag == 1 || tag == 3) do throw "wrong clause reader"
    modify fun (Γ, n) => (("temporary", .val .uint) :: Γ, n + 1)
    modifyThe CallMemo fun m => {m with starts := (toString tag, tag) :: m.starts}
    pure []
  | .stmt _ => throw "unexpected generated statement"
  | .callRet .. => throw "self attempt failed"
  | .hoist _ => throw "unreached hoist"
private def fourClauses : RawStmt := .tryCall (.num 0) "missing" [] []
  [.eval [.num 1]] [.eval [.num 2]] (some "panic") [.eval [.num 3]] [.eval [.num 4]]
private def run (k : DecodeKnot C0) (s : RawStmt) :=
  elabStmt1With C0 (callBodyRec C0 k) s {funs := [], top := true} ([], 5) {}

-- Success, Error, Panic and data clauses preserve reader changes, restore
-- locals, and thread counters and memo across all four production callbacks.
#guard match run hook fourClauses with
  | .ok ((P, (Γ, n)), memo) =>
    P.length == 1 && Γ.isEmpty && n == 9 &&
      memo.starts == [("4", 4), ("3", 3), ("2", 2), ("1", 1)]
  | .error _ => false

private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0

/-- The exported helper compares the complete outputs, not just success flags. -/
example : run hook fourClauses = run (ElabV2.cut rank 1 hook) fourClauses := by
  apply ElabAgree.StmtTryConditional.tryCall_cut_run
  intro site _
  exact Nat.zero_lt_succ 0

private def failFirst : DecodeKnot C0 := fun i => match i with
  | .stmt (.eval [.num 1]) => throw "success prefix failed"
  | i => hook i
private def selective (i : ElabV2.Call) (_ : ElabScope) : Nat := match i with
  | .stmt (.eval [.num 1]) => 0
  | _ => 1

-- All later callbacks are outside this cut. The failing success prefix keeps
-- its exact error and prevents Error/Panic/data callbacks from being reached.
#guard match run failFirst fourClauses, run (ElabV2.cut selective 1 failFirst) fourClauses with
  | .error a, .error b => a == "success prefix failed" && a == b
  | _, _ => false

private def invalidAddress : RawStmt := .tryCall (.bool true) "missing" [] []
  [.eval [.num 1]] [] none [] []
-- A preparation refusal reaches no callback, even when the cut excludes all.
#guard match run hook invalidAddress, run (ElabV2.cut rank 0 hook) invalidAddress with
  | .error a, .error b => !a.isEmpty && a == b
  | _, _ => false

private def rollback : DecodeKnot C0 := fun i => match i with
  | .callRet .. => do
    modify fun (Γ, n) => (("lost", .val .uint) :: Γ, n + 100)
    modifyThe CallMemo fun m => {m with starts := ("lost", 100) :: m.starts}
    throw "self attempt failed"
  | i => hook i
private def emptyFunction : FunDecl := { params := [], body := [] }
private def selfScope : ElabScope := { funs := [("missing", emptyFunction)], top := true }
-- The selected self-call attempt fails after changing both states. Recovery
-- discards those changes and all four subsequent clauses see the original state.
#guard match elabStmt1With C0 (callBodyRec C0 rollback) fourClauses selfScope ([], 5) {} with
  | .ok ((P, (Γ, n)), memo) => P.length == 1 && Γ.isEmpty && n == 9 &&
      memo.starts == [("4", 4), ("3", 3), ("2", 2), ("1", 1)]
  | _ => false

private def dataBinder : List RawStmt :=
  [.declMemory (.named "bytes") "data" (some (.name "catch$data")), .eval [.name "data"]]
private def panicData : RawStmt := .tryCall (.num 0) "missing" [] [] [] []
  (some "panic") dataBinder []
-- The data-binding Panic alternative refuses before invoking its block.
#guard match run (ElabV2.cut rank 0 hook) panicData with
  | .error e => e == "a `Panic` clause that binds the data"
  | _ => false

private def narrowFunction : FunDecl :=
  { params := [], rets := [("r", .prim .uint)], widths := [("r", 8)], body := [] }
private def decodeHook : DecodeKnot C0 := fun i => match i with
  | .callRet .. => do
    let Γ ← nctx
    pure ([.of Γ (.call "f" .nil (.rets (.snoc .nil .uint (Var.ofName "r"))) .nil)], none, [])
  | .stmt (.require (.binop .le (.name "x") (.num 255))) => do
    modifyThe CallMemo fun m => {m with starts := ("decode", 0) :: m.starts}
    pure []
  | i => hook i
private def narrowTry : RawStmt := .tryCall (.env .selfAddress) "f" [] [(.named "uint8", "x")]
  [.eval [.num 1]] [] none [] []
-- A resolved typed self-call generates the exact narrow decode check before
-- the success body. Its return binder is local and is restored afterwards.
#guard match elabStmt1With C0 (callBodyRec C0 decodeHook) narrowTry
    {funs := [("f", narrowFunction)], top := true} ([], 5) {} with
  | .ok ((P, (Γ, n)), memo) => P.length == 1 && Γ.isEmpty && n == 6 &&
      memo.starts == [("1", 1), ("decode", 0)]
  | _ => false

private def binderHook : DecodeKnot C0 := fun i => match i with
  | .stmt (.declMemory T x none) =>
    elabStmt1With C0 default (.declMemory T x none)
  | .stmt (.eval [.name "data"]) => do
    if (← read).top then throw "binder scope was not changed"
    modifyThe CallMemo fun m => {m with starts := ("binder", 0) :: m.starts}
    pure []
  | i => hook i
private def reasonBinder : List RawStmt :=
  [.declMemory (.named "string") "data" (some (.name "catch$reason")), .eval [.name "data"]]
private def binderTry : RawStmt := .tryCall (.num 0) "missing" [] [] [] reasonBinder
  none dataBinder dataBinder
-- Error reason, Panic-without-code, and other data binders use the scoped branch
-- producer and successfully convert the actual declaration into catchData.
#guard match run binderHook binderTry with
  | .ok ((P, (Γ, n)), memo) => P.length == 1 && Γ.isEmpty && n == 5 &&
      memo.starts == [("binder", 0), ("binder", 0), ("binder", 0)]
  | _ => false

-- Consumer proofs assume site equations; runtime guards check selected
-- concrete site observations, adding no kernel assumptions.
private def sites (k : DecodeKnot C0) (s : RawStmt)
    (sc : ElabScope := {funs := [], top := true}) : List DecodeSite := match s with
  | .tryCall e g as rs ok err code pnc other =>
    (ElabAgree.StmtTryConditional.arm_receipt C0 k e g as rs ok err code pnc other sc ([], 5) {}).val
  | _ => []
#guard (sites (fun _ _ _ _ => .error "ignored") invalidAddress).isEmpty
example (k : DecodeKnot C0) (empty : sites k invalidAddress = []) :
    run k invalidAddress = run (ElabV2.cut rank 0 k) invalidAddress := by
  apply ElabAgree.StmtTryConditional.tryCall_cut_run
  intro site hs
  change site ∈ sites k invalidAddress at hs
  rw [empty] at hs
  cases hs
#guard match sites failFirst fourClauses with
  | [s] => (match s.entry with | .stmt (.eval [.num 1]) => true | _ => false) &&
      s.scope.top && s.state.1.isEmpty && s.state.2 == 5 && s.memo.starts.isEmpty
  | _ => false
example (first : sites failFirst fourClauses =
    [⟨.stmt (.eval [.num 1]), {funs := [], top := true}, ([], 5), {}⟩]) :
    run failFirst fourClauses = run (ElabV2.cut selective 1 failFirst) fourClauses := by
  apply ElabAgree.StmtTryConditional.tryCall_cut_run
  intro site hs
  change site ∈ sites failFirst fourClauses at hs
  rw [first] at hs
  obtain rfl := List.mem_singleton.mp hs
  exact Nat.zero_lt_succ 0
#guard match sites rollback fourClauses selfScope with
  | [attempt, a, b, c, d] =>
    (match attempt.entry with | .callRet "missing" [] none 256 true false false true => true | _ => false) &&
    [attempt.state.2, a.state.2, b.state.2, c.state.2, d.state.2] == [5, 5, 6, 7, 8] &&
    [attempt.scope.top, a.scope.top, b.scope.top, c.scope.top, d.scope.top] ==
      [true, true, false, true, false] &&
    a.state.1.isEmpty && a.memo.starts.isEmpty &&
    b.memo.starts == [("1", 1)] && c.memo.starts == [("2", 2), ("1", 1)] &&
    d.memo.starts == [("3", 3), ("2", 2), ("1", 1)]
  | _ => false
private def failDecode : DecodeKnot C0 := fun i => match i with
  | .stmt (.require _) => throw "decode failed"
  | i => decodeHook i
#guard match sites failDecode narrowTry {funs := [("f", narrowFunction)], top := true} with
  | [attempt, check] =>
    (match attempt.entry with | .callRet "f" [] none 256 true false false true => true | _ => false) &&
    (match check.entry with
      | .stmt (.require (.binop .le (.name "x") (.num 255))) => true | _ => false) &&
    check.state.2 == 5 && check.memo.starts.isEmpty
  | _ => false
#guard (sites hook panicData).isEmpty
#guard (sites binderHook binderTry).map (fun s => s.scope.top) ==
  [false, false, false, false, false, false]

#print axioms ElabAgree.StmtTryConditional.arm_receipt
#print axioms ElabAgree.StmtTryConditional.tryCall_cut_run
end Solidity.Examples.ElabTotal.StmtTryConditional
