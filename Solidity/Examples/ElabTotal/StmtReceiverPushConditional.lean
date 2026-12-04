import Solidity.Correctness.Elab.KnotStable.StmtReceiverPushConditional

/-! Model controls for receiver-return push; these do not execute external EVM
code or establish the totality of the public partial elaborator. -/
namespace Solidity.Examples.ElabTotal.StmtReceiverPushConditional
open Solidity Semantics ElabAgree

private def C : Contract := { vars := [("items", .ref (.array .uint))] }
private def caller : ECtx := [("caller", .val .bool)]
private def scope (returns : Bool := true) : ElabScope :=
  { funs := [("getter", { params := [], body := [], rets := if returns then [("r", .ref (.array (.ref (.array .uint))))] else [] })] }

/-- Observable callbacks enforce receiver-before-operand order and thread memo
and fresh state. Malformed results exercise the production refusal boundaries. -/
private def marker (mode : String) : DecodeKnot C
  | .callRet _ _ _ _ _ _ _ _ => do
    if mode == "callError" then throw "receiver failed"
    let Γ ← nctx
    modify fun (ec, n) => (ec, n + 3)
    modifyThe CallMemo fun m => { m with starts := ("call", 1) :: m.starts }
    let s : SStmt C :=
      if mode == "noncall" then .of Γ (.assert (.simple (.bool true)))
      else if mode == "scalarReturn" then .of Γ (.call "getter" .nil (.val .uint (.user "r") none) .nil)
      else if mode == "fixedReturn" then .of Γ (.call "getter" .nil (.storage (.fixed .uint 2) (.user "r")) .nil)
      else if (mode == "reference" || mode == "refType") then .of Γ (.call "getter" .nil (.storage (.array (.ref (.array .uint))) (.user "r")) .nil)
      else .of Γ (.call "getter" .nil (.storage (.array .uint) (.user "r")) .nil)
    pure ((if mode == "empty" then [] else if mode == "double" then [s, s] else [s]), none, [])
  | .hoist _ => do
    unless (← get).2 == 8 && (← getThe CallMemo).starts.head?.map Prod.fst == some "call" do
      throw "operand ran out of order"
    if mode == "hoistError" then throw "operand failed"
    let Γ ← nctx
    modify fun (ec, n) => (ec, n + 7)
    modifyThe CallMemo fun m => { m with starts := ("hoist", 2) :: m.starts }
    if mode == "thin" || mode == "weaken" then
      modify fun (ec, n) => (("ghost", .val .uint) :: ec, n)
    if mode == "prefix" then
      modify fun (ec, n) => (("operandTemp", .val .uint) :: ec, n)
    let Q := if mode == "prefix" then
      [SStmt.of Γ (.declLocal .uint (.user "operandTemp") (some (.simple (.lit 7 rfl))))]
      else if mode == "thin" then [SStmt.of Γ (.assert (.simple (.bool true)))]
      else if mode == "chain" then [SStmt.of (ECtx.toNCtx [("missing", .val .bool)]) (.assert (.simple (.bool true)))]
      else []
    pure (Q, if mode == "reference" then .name "items" else if mode == "prefix" then .name "operandTemp"
      else if mode == "badValue" || mode == "refType" then .bool true else .num 7)
  | .stmt _ => throw "unexpected statement callback"

private def rank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with | .callRet .. => 0 | _ => 1

private def run (mode : String) (level : Nat := 2) (sc : ElabScope := scope) :=
  receiverPush C (ElabV2.cut rank level (marker mode)) "getter" []
    (.call "operand" []) sc (caller, 5) { starts := [("seed", 4)] }

private def errorIs (mode expected : String) (level : Nat := 2)
    (sc : ElabScope := scope) : Bool :=
  match run mode level sc with | .error e => e == expected | _ => false

-- The call is reached even when it fails; the operand is not reached.
#guard errorIs "callError" "receiver failed" 1
#guard errorIs "callError" "" 0
-- Singleton and receiver-shape refusals happen before the denied operand cut.
#guard errorIs "empty" "getter: a receiver call must elaborate to one call" 1
#guard errorIs "double" "getter: a receiver call must elaborate to one call" 1
#guard errorIs "noncall" "getter: push/pop needs a dynamic storage-array return" 1
#guard errorIs "scalarReturn" "getter: push/pop needs a dynamic storage-array return" 1
#guard errorIs "fixedReturn" "getter: push/pop needs a dynamic storage-array return" 1
-- Removing the reached hoist decrease changes its failure to cutoff failure.
#guard errorIs "hoistError" "operand failed" 2
#guard errorIs "hoistError" "" 1
-- Reference declaration and single-return checks remain after the hoist.
#guard errorIs "reference" "a deferred receiver's declaration is missing" 2 { funs := [] }
#guard errorIs "reference" "a deferred receiver needs one return" 2 (scope false)
#guard errorIs "thin" "internal: a deferred receiver operand left an unmatched local scope"

private def success (mode : String) (deferred : Bool) : Bool :=
  match run mode with
  | .ok (([⟨_, _, stmt⟩], ([("caller", .val .bool)], 15)), memo) =>
    memo.starts == [("hoist", 2), ("call", 1), ("seed", 4)] &&
      (match stmt with
       | .callReceiver .. => !deferred
       | .callReceiverPush .. => deferred
       | _ => false)
  | _ => false

-- Empty/nonempty prefixes select the two distinct intrinsic constructors.
#guard success "scalar" false
#guard success "prefix" true
#guard success "reference" false
-- Scalar validation and empty-prefix weakening must refuse malformed outputs.
#guard match run "badValue" with | .error _ => true | _ => false
#guard match run "weaken" with | .error _ => true | _ => false
#guard match run "chain" with | .error _ => true | _ => false
#guard match run "refType" with | .error _ => true | _ => false
#guard errorIs "reference" "a storage copy would narrow an integer element" 2
  { funs := [("getter", { params := [], body := [], rets := [("r", .ref (.array (.ref (.array .uint))))], widths := [("r[][]", 8)] })] }

/-- `getter().push(operand())`: the exported helper retains the complete run
under exactly the reached-site premises supplied by its parent. -/
example [FreshNames] (μ : ElabV2.Call → ElabScope → Nat) (level : Nat)
    (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ site, DecodeReached k
      (fun K => receiverPush C K "getter" [] (.call "operand" [])) sc st memo site →
        μ site.entry site.scope < level) :
    elabStmt1With C (callBodyRec C k)
        (.call (.field (.call "getter" []) "push") [.call "operand" []]) sc st memo =
      elabStmt1With C (callBodyRec C (ElabV2.cut μ level k))
        (.call (.field (.call "getter" []) "push") [.call "operand" []]) sc st memo := by
  simpa only [receiverPush_dispatch] using
    receiverPush_cut_run C μ level k "getter" [] (.call "operand" []) sc st memo h

/-- A concrete successful callback implementation consumes the complete-run
helper with a uniformly sufficient cutoff, for arbitrary initial state/memo. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    receiverPush C (marker "prefix") "getter" [] (.call "operand" []) sc st memo =
      receiverPush C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (marker "prefix"))
        "getter" [] (.call "operand" []) sc st memo := by
  apply receiverPush_cut_run
  intro site _
  exact Nat.zero_lt_succ 0

#print axioms receiverPush_cut_run
end Solidity.Examples.ElabTotal.StmtReceiverPushConditional
