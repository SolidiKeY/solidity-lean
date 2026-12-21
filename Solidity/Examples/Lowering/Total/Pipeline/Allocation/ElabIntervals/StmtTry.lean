import Solidity.Correctness.Lowering.Total.Production
import Solidity.Goals.ElabTotal

/-! Execution controls of production try elaboration with explicit callbacks.
These guards are not kernel proofs of recursive floors or runtime EVM claims. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtTry
open Solidity Semantics

private def C0 : Contract := { vars := [] }
local instance : InContract := ⟨C0⟩

private def bump (fail tag : Nat) : ElabM (SProg C0) := do
  if tag == fail then throw s!"clause {tag} refused"
  modify fun (Γ, n) => (("temporary", .val .uint) :: Γ, n + 1)
  modifyThe CallMemo fun m => { m with starts := (toString tag, tag) :: m.starts }
  pure []

private def hook (fail : Nat) (codeExpected : Bool) : RawStmt → ElabM (SProg C0) :=
  fun i => match i with
  | .declMemory T x none => elabStmt1With C0 default (.declMemory T x none)
  | .eval [.name "data", .num tag] => do
    if (← read).top then throw "data handler reader was not scoped"
    unless (← get).1.any (fun row => row.1 == "data") do
      throw "data binder was not declared"
    bump fail tag
  | .eval [.num tag] => do
    if tag == 3 && codeExpected then
      unless (← get).1.any (fun row => row.1 == "panic") do
        throw "panic code binder was not declared"
    bump fail tag
  | _ => throw "unexpected statement"

private def callbacks (fail : Nat) (codeExpected : Bool) : ElabRec C0 :=
  { (default : ElabRec C0) with
    trySelfBody := fun _g {_Γ} _args _ρ => pure none
    elabStmtsP := elabStmtsPWith C0 (hook fail codeExpected)
    elabScope := elabScopeWith C0 (elabBranchWith C0 (hook fail codeExpected)) }

private def dataClause (reason : Bool) (tag : Nat) : List RawStmt :=
  [.declMemory (.named (if reason then "string" else "bytes")) "data"
      (some (.name (if reason then "catch$reason" else "catch$data"))),
   .eval [.name "data", .num tag]]

private def plain : RawStmt := .tryCall (.num 0) "missing" [] []
  [.eval [.num 1]] [.eval [.num 2]] (some "panic") [.eval [.num 3]] [.eval [.num 4]]
private def unbound : RawStmt := .tryCall (.num 0) "missing" [] []
  [.eval [.num 1]] [.eval [.num 2]] none [.eval [.num 3]] [.eval [.num 4]]
private def bound : RawStmt := .tryCall (.num 0) "missing" [] []
  [.eval [.num 1]] (dataClause true 2) none (dataClause false 3) (dataClause false 4)
private def run (fail : Nat) (codeExpected : Bool) (s : RawStmt) :=
  elabStmt1With C0 (callbacks fail codeExpected) s
    { funs := [], top := true } ([], 5) {}
private def succeeded (codeExpected : Bool) (s : RawStmt) : Bool :=
  match run 0 codeExpected s with
  | .ok ((P, (Γ, n)), memo) => P.length == 1 && Γ.isEmpty && n == 9 &&
      memo.starts == [("4", 4), ("3", 3), ("2", 2), ("1", 1)]
  | .error _ => false
private def refused (tag : Nat) (codeExpected : Bool) (s : RawStmt) : Bool :=
  match run tag codeExpected s with
  | .error e => e == s!"clause {tag} refused"
  | _ => false

-- All four callbacks advance counters/memo; caller locals are restored.
#guard succeeded true plain
-- The plain panic construction also works without a code binder.
#guard succeeded false unbound
#guard refused 3 false unbound
-- Actual reason/raw binders: the body references data, so it is not discarded.
#guard succeeded false bound
#guard refused 1 true plain
#guard refused 2 true plain
#guard refused 3 true plain
#guard refused 4 true plain
#guard refused 2 false bound
#guard refused 3 false bound
#guard refused 4 false bound

private def conflictingPanic : RawStmt := .tryCall (.num 0) "missing" [] [] [] []
  (some "panic") (dataClause false 3) []
#guard match run 0 true conflictingPanic with
  | .error e => e == "a `Panic` clause that binds the data"
  | _ => false

private def hasData {Γ Δ : Ctx} (reason : Bool) : Prog C0 Γ Δ → Bool
  | .cons (.catchData _ _ _ _ _ kind x _) .nil =>
    x == Var.ofName "data" && match kind with
      | .reason => reason
      | .raw => !reason
  | _ => false

-- Inspect emitted binders and catchData, not only the number of statements.
#guard match run 0 false bound with
  | .ok (([⟨_, _, .tryCall _ _ _ err cb pnc other _ _ _⟩], _), _) =>
    cb.names.isEmpty && hasData true err && hasData false pnc && hasData false other
  | _ => false
#guard match run 0 true plain with
  | .ok (([⟨_, _, .tryCall _ _ _ _ cb _ _ _ _ _⟩], _), _) =>
    cb.names == [Var.ofName "panic"]
  | _ => false

private def noDeclaration : ElabRec C0 :=
  { callbacks 0 false with elabScope := fun Γ _ => pure ⟨Γ.ctx, .nil⟩ }
private def conversionRefused (slot : Nat) : Bool :=
  let s := RawStmt.tryCall (.num 0) "missing" [] [] []
    (if slot == 2 then dataClause true 2 else []) none
    (if slot == 3 then dataClause false 3 else [])
    (if slot == 4 then dataClause false 4 else [])
  match elabStmt1With C0 noDeclaration s {funs := [], top := true} ([], 5) {} with
  | .error e => e == "internal: a `catch` binder elaborated to no declaration"
  | _ => false
#guard conversionRefused 2
#guard conversionRefused 3
#guard conversionRefused 4

open Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
private def sites (fail : Nat) (s : RawStmt) : List (TrySite C0) := match s with
  | .tryCall e g args rets ok err code pnc other =>
    (tryCall_receipt C0 (callbacks fail true) e g args rets ok err code pnc other
      {funs := [], top := true} ([], 5) {}).val
  | _ => []
private def entryTag : TryEntry C0 → Nat
  | .self .. => 0
  | .stmts _ => 1
  | .scope .. => 2
-- Trace controls pin the actual invocation order and early-error cutoff.
#guard (sites 0 plain).map (fun s => entryTag s.entry) == [0, 1, 2, 1, 2]
#guard (sites 0 plain).map (fun s => s.state.2) == [5, 5, 6, 7, 8]
#guard (sites 1 plain).map (fun s => entryTag s.entry) == [0, 1]
#guard (sites 0 (.tryCall (.bool true) "missing" [] [] [] [] none [] [])).isEmpty

/-! Receiver, return and self-frame decisions before the catches. -/
private def selfFrame (fail : Nat) : ElabRec C0 :=
  { callbacks fail true with
    trySelfBody := fun _g {_Γ} _args ρ => pure (some ⟨[], ρ ++ [], .nil, .nil⟩)
    elabStmtsP := elabStmtsPWith C0 fun
      | s@(.require _) => elabStmt1With C0 default s
      | s => hook fail true s }
private def callee (ret : Ty) (widths : List (String × Nat)) : FunDecl :=
  { params := [], rets := [("x", ret)], body := [], widths }
private def tryWith (rc : ElabRec C0) (funs : List (String × FunDecl)) (s : RawStmt) :=
  elabStmt1With C0 rc s { funs, top := true } ([], 5) {}
private def refusedWith (rc : ElabRec C0) (funs : List (String × FunDecl)) (s : RawStmt)
    (msg : String) : Bool :=
  match tryWith rc funs s with
  | .error e => e == msg
  | _ => false
private def returning (recv : RawExpr) (T : RawTy) : RawStmt :=
  .tryCall recv "g" [] [(T, "r")] [.eval [.num 1]] [] none [] []
private def selfRet (T : String) := returning (.env .selfAddress) (.named T)

-- `I(a)` is `a` when `I` is no function: the receiver normalizes and elaborates.
#guard match tryWith (callbacks 0 true) []
    (.tryCall (.call "I" [.num 0]) "g" [] [] [.eval [.num 1]] [] none [] []) with
  | .ok ((P, (Γ, n)), _) => P.length == 1 && Γ.isEmpty && n == 6
  | .error _ => false
-- With `I` a declared function the call is kept as the receiver and refused.
#guard match tryWith (callbacks 0 true) [("I", { params := [], body := [] })]
    (.tryCall (.call "I" [.num 0]) "g" [] [] [.eval [.num 1]] [] none [] []) with
  | .error _ => true
  | .ok _ => false
-- Return binder checks: a reference return; a narrow return to a non-self receiver.
#guard refusedWith (callbacks 0 true) [] (returning (.num 0) (.array (.named "uint256")))
  "r: an external call returns a value"
#guard refusedWith (callbacks 0 true) [] (returning (.num 0) (.named "uint8"))
  "a narrow return value of an external call needs a resolved self frame"
-- Static self without a selected body skips the declaration checks (uint256
-- succeeds with no callee) and still refuses a narrow return.
#guard match tryWith (callbacks 0 true) [] (selfRet "uint256") with
  | .ok ((P, (Γ, n)), _) => P.length == 1 && Γ.isEmpty && n == 6
  | .error _ => false
#guard refusedWith (callbacks 0 true) [] (selfRet "uint8")
  "a narrow return value of an external call needs a resolved self frame"
-- With a selected body, static self needs a matching declaration.
#guard refusedWith (selfFrame 0) [] (selfRet "uint256")
  "a self-call result needs its callee declaration"
#guard refusedWith (selfFrame 0)
  [("g", { params := [], body := [] })] (selfRet "uint256")
  "a self-call result needs its callee's return arity"
#guard refusedWith (selfFrame 0) [("g", callee (.prim .bool) [])] (selfRet "uint256")
  "a self-call result has incompatible ABI type"
private def progLength {C : Contract} {Γ Δ : Ctx} : Prog C Γ Δ → Nat
  | .nil => 0
  | .cons _ P => progLength P + 1
-- Compatible returns bind `r`; narrow and address returns get one decode
-- `require` (reading the declared `r`) ahead of the non-emitting success body,
-- which still advances the counter; a full-width uint gets none.
private def selfOk (T : String) (ret : Ty) (widths : List (String × Nat))
    (checks : Nat) : Bool :=
  match tryWith (selfFrame 0) [("g", callee ret widths)] (selfRet T) with
  | .ok (([⟨_, _, .tryCall _ bs ok _ _ _ _ _ _ self⟩], (Γ, n)), _) =>
    self && bs.names == [Var.ofName "r"] && Γ.isEmpty && n == 6 && progLength ok == checks
  | _ => false
#guard selfOk "uint8" (.prim .uint) [("x", 8)] 1
#guard selfOk "address" (.prim .uint) [("x#address", 160)] 1
#guard selfOk "uint256" (.prim .uint) [] 0
#guard refusedWith (selfFrame 1) [("g", callee (.prim .uint) [("x", 8)])] (selfRet "uint8")
  "clause 1 refused"
-- A refusal after body selection records only the self site.
#guard match returning (.num 0) (.named "uint8") with
  | .tryCall e g args rets ok err code pnc other =>
    ((tryCall_receipt C0 (callbacks 0 true) e g args rets ok err code pnc other
      {funs := [], top := true} ([], 5) {}).val.map (fun s => entryTag s.entry)) == [0]
  | _ => false

/-- The production restoration operation retains any entry floor. -/
example (n : Nat) (saved : ECtx) :
    Above n (do let (_, k) ← get; set (saved, k) : ElabM PUnit) :=
  try_restore_above n saved

#print axioms try_restore_above
#print axioms elabStmt1With_tryCall_above
end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtTry
