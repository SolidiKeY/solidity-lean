import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistEncodeCongruence

/-! Production loop controls with observable context, counter, memo and program
outputs. These are elaborator checks, not EVM execution claims. -/
namespace Solidity.Examples.ElabTotal.StmtLoopConditional
open Solidity Semantics ElabAgree

private def C0 : Contract := {vars := []}
private def caller : ElabScope := {funs := [], unchecked := true, top := true}
private def initial : ECtx × Nat := ([("prior", .val .uint)], 7)
private def initialMemo : CallMemo := {starts := [("prior", 4)]}

private def hook (s : RawStmt) : ElabM (SProg C0) := do
  unless (← read).unchecked && (← read).top do throw "lost reader"
  let first := toString (Var.fresh "first" 7)
  let generated := match s with
    | .loop ⟨[], none, none, false, []⟩ (.bool true) [] => true
    | .block [.eval [], .loop ⟨[], none, none, false, []⟩ (.bool true) [.eval []]] => true
    | .block [.decl (.named "bool") x (some (.bool true)),
        .loop ⟨[], none, none, false, []⟩ (.binop .or (.name y) (.bool false))
          [.assign (.name z) (.bool false)]] => x == first && y == first && z == first
    | _ => false
  unless generated do throw "unexpected generated statement or fresh name"
  modify fun (Γ, n) => (("visited", .val .bool) :: Γ, n + 3)
  modifyThe CallMemo fun m => {m with starts := ("visited", 23) :: m.starts}
  pure [SStmt.of [] .revert]

private def full : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .stmt s => hook s
  | _ => throw "unexpected non-statement callback"

private def zero (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0
private def below := ElabV2.cut zero 1 full
private def whileInput : RawStmt := .whileLoop {} (.bool true) []
private def forInput : RawStmt := .forLoop {} [.eval []] (some (.bool true)) [.eval []] []
private def doInput : RawStmt := .doWhile {} [] (.bool false)
private def run (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)) (s : RawStmt) :=
  knotF C0 k (.stmt s) caller initial initialMemo

private def succeeds (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0))
    (s : RawStmt) (counter : Nat) : Bool :=
  match run k s with
  | .ok ((P, (Γ, n)), memo) =>
    P.length == 1 && n == counter &&
      Γ == ("visited", .val .bool) :: initial.1 &&
      memo.starts == [("visited", 23), ("prior", 4)]
  | _ => false

#guard succeeds full whileInput 10 && succeeds below whileInput 10
#guard succeeds full forInput 10 && succeeds below forInput 10
-- The generated do-while first-iteration flag consumes a fresh name before hook.
#guard succeeds full doInput 11 && succeeds below doInput 11

private theorem allBelow (ss : List RawStmt) (st : ECtx × Nat) (m : CallMemo) :
    LoopListBelow C0 zero 1 full caller ss st m := by
  induction ss generalizing st m with
  | nil => trivial
  | cons s ss ih => exact ⟨Nat.zero_lt_succ 0, fun _ st' m' _ => ih st' m'⟩

/-- The selected production consumer discharges all actual-site decreases
without assuming Stable, callback agreement, or result equality. -/
example (s : RawStmt) (receipt : LoopSelection C0 caller initial.1 s) :
    run below s = run full s := by
  exact knotF_selected_loop_cut_run C0 zero 1 full s caller initial initialMemo receipt
    (fun ss st m _ => allBelow ss st m)

private def whileReceipt : LoopSelection C0 caller initial.1 whileInput where
  ordered := whileInput
  functions := whileInput
  selected := whileInput
  source_loop := rfl
  ordered_loop := rfl
  functions_loop := rfl
  selected_loop := rfl
  order_run := by rfl
  functions_run := by
    simp only [whileInput, RawStmt.mapExprsM, RawLoopSpec.mapM,
      List.mapM_nil, Option.mapM, fnPure_other, pure_bind]
    rfl
  bytes_run := by
    simp only [whileInput, bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
      List.mapM_nil, Option.mapM, bytesPure_other, pure_bind]
    rfl

private def forReceipt : LoopSelection C0 caller initial.1 forInput where
  ordered := forInput
  functions := forInput
  selected := forInput
  source_loop := rfl
  ordered_loop := rfl
  functions_loop := rfl
  selected_loop := rfl
  order_run := by rfl
  functions_run := by
    simp only [forInput, RawStmt.mapExprsM, RawLoopSpec.mapM,
      List.mapM_nil, Option.mapM, fnPure_other, pure_bind, map_pure]
    rfl
  bytes_run := by
    simp only [forInput, bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
      List.mapM_nil, Option.mapM, bytesPure_other, pure_bind, map_pure]
    rfl

private def doReceipt : LoopSelection C0 caller initial.1 doInput where
  ordered := doInput
  functions := doInput
  selected := doInput
  source_loop := rfl
  ordered_loop := rfl
  functions_loop := rfl
  selected_loop := rfl
  order_run := by rfl
  functions_run := by
    simp only [doInput, RawStmt.mapExprsM, RawLoopSpec.mapM,
      List.mapM_nil, Option.mapM, fnPure_other, pure_bind]
    rfl
  bytes_run := by
    simp only [doInput, bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
      List.mapM_nil, Option.mapM, bytesPure_other, pure_bind]
    rfl

/-- `while (true) {}` uses the production route with constructed receipts. -/
example : run below whileInput = run full whileInput :=
  knotF_selected_loop_cut_run C0 zero 1 full whileInput caller initial initialMemo
    whileReceipt (fun ss st m _ => allBelow ss st m)

/-- The selected `for` route retains both its initializer and update. -/
example : run below forInput = run full forInput :=
  knotF_selected_loop_cut_run C0 zero 1 full forInput caller initial initialMemo
    forReceipt (fun ss st m _ => allBelow ss st m)

/-- `do {} while (false)` retains lowering's fresh-name allocation. -/
example : run below doInput = run full doInput :=
  knotF_selected_loop_cut_run C0 zero 1 full doInput caller initial initialMemo
    doReceipt (fun ss st m _ => allBelow ss st m)

private def badReturn : RawStmt := .whileLoop {} (.bool true) [.ret none]
-- Even an empty cut cannot replace the earlier lowering refusal.
#guard match run (ElabV2.cut zero 0 full) badReturn, run full badReturn with
  | .error a, .error b => a == "`return` outside a function's body" && a == b
  | _, _ => false

/-- Lowering refusal needs no decreases, at any level and any initial state. -/
example {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (level : α) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (err : String)
    (refused : lowerLoops none [s] sc st memo = .error err) :
    (lowerLoops none [s] >>= (callBodyRec C0 (ElabV2.cut μ level full)).elabStmtsP)
        sc st memo =
      (lowerLoops none [s] >>= (callBodyRec C0 full).elabStmtsP) sc st memo := by
  apply loopContinuation_cut_run
  intro ss st' memo' hr
  rw [refused] at hr
  cases hr

private def refusing : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun _ => throw "generated callback refused"
#guard match run (ElabV2.cut zero 1 refusing) doInput, run refusing doInput with
  | .error a, .error b => a == "generated callback refused" && a == b
  | _, _ => false

private def prefixRank : ElabV2.Call → ElabScope → Nat
  | .stmt (.eval []), _ => 0
  | _, _ => 9

/-- A refused first generated statement leaves a nondecreasing tail unreachable;
requiring every list member to decrease would reject this consumer. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C0 (fun s => ElabV2.cut prefixRank 1 refusing (.stmt s))
        [.eval [], .eval [.num 9]] sc st memo =
      elabStmtsPWith C0 (fun s => refusing (.stmt s))
        [.eval [], .eval [.num 9]] sc st memo := by
  apply loopList_cut_run
  exact ⟨Nat.zero_lt_succ 0, fun _ _ _ hr => by cases hr⟩

end Solidity.Examples.ElabTotal.StmtLoopConditional
