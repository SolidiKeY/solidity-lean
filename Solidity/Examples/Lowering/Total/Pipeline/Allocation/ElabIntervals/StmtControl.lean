import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtControl

/-! # Statement-control arm controls

Runs use the actual total `elabStmt1With` arms with allocating stand-in
callbacks. They test arm sequencing and refusal separation, not the partial
recursive elaborator, whole-run allocation or external EVM semantics.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtControl
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Semantics
variable (C : Contract) [FreshNames]

private def tick : ElabM Unit := do
  let _ ← freshCapture "se"
  pure ()

private def callbacks : ElabRec C :=
  { elabRec C () with
    elabBranch := fun _ => do tick; pure []
    elabStmtsP := fun _ => do tick; pure []
    elabScope := fun Γ _ => do tick; pure ⟨Γ.ctx, .nil⟩
    loopExpr := fun _ p _ _ => do
      tick
      pure (match p with
        | .bool => .simple (.bool true)
        | .uint => .simple (.lit 0 rfl)
        | .int => .simple (.lit 0 rfl))
    loopQ := fun _ _ => do tick; pure (.val (.simple (.bool true))) }

private def counter (s : RawStmt) (sc : ElabScope := { funs := [] }) : Except String Nat :=
  (run (elabStmt1With C (callbacks C) s) sc ([], 7) {}).map fun r => r.1.2.2

private theorem unchecked_nil (rc : ElabRec C) :
    elabStmt1With C rc (.unchecked []) =
      withReader (fun (sc : ElabScope) => { sc with unchecked := true }) (rc.elabBranch []) := by
  change (do
    let ss ← ElabM.lift (uncheckStmts [])
    withReader (fun (sc : ElabScope) => { sc with unchecked := true }) (rc.elabBranch ss)) = _
  rw [show uncheckStmts [] = .ok [] by rw [uncheckStmts]; rfl]
  rfl

/-- A successful block actually executes the allocating callback. -/
example : counter C (.block []) = .ok 8 := rfl

/-- Unchecked preprocessing and reader scoping retain the callback allocation. -/
example : counter C (.unchecked []) = .ok 8 := by
  unfold counter
  rw [unchecked_nil]
  rfl

/-- Outermost checked handling executes the allocating callback. -/
example : counter C (.checked .checking [])
    { funs := [], retainFailureData := true } = .ok 8 := rfl

/-- Same-mode nesting delegates successfully. -/
example : counter C (.checked .checking [])
    { funs := [], overflow := some .checking } = .ok 8 := rfl

/-- Different-mode nesting refuses before the callback. -/
example : counter C (.checked .ignoring [])
    { funs := [], overflow := some .checking } =
    .error "`checked { … }` and `ignoringOverflow { … }` do not nest in each other" := rfl

/-- Auto and unwind alternatives execute condition and body callbacks. -/
example : counter C (.loop {} (.bool true) []) = .ok 9 := rfl
example : counter C (.loop { unwind := some 2 } (.bool true) []) = .ok 9 := rfl

/-- Scalar variants execute condition, invariant, variant and body. -/
example : counter C (.loop { inv := [.bool true], dec := some (.num 1) }
    (.bool true) []) = .ok 11 := rfl

/-- Quantified-only annotations synthesize a plain invariant and run the clause. -/
example : counter C (.loop { qinv := [.expr (.bool true)] }
    (.bool true) []) = .ok 11 := rfl

/-- A three-component lexicographic variant exercises the mapped tail. -/
example : counter C (.loop { inv := [.bool true], dec := some (.tuple [.num 3, .num 2, .num 1]) }
    (.bool true) []) = .ok 13 := rfl

/-- A decrease without an invariant is a distinct annotation refusal. -/
example : counter C (.loop { dec := some (.num 1) } (.bool true) []) =
    .error "a loop's `decreases` clause without an `invariant`" := rfl

/-- A singleton lexicographic tuple refuses rather than selecting scalar mode. -/
example : counter C (.loop { inv := [.bool true], dec := some (.tuple [.num 1]) }
    (.bool true) []) =
    .error "a loop's lexicographic variant needs at least two components" := rfl

/-- Invariant and unwind annotations cannot both be selected. -/
example : counter C (.loop { inv := [.bool true], unwind := some 2 } (.bool true) []) =
    .error "a loop has an `invariant` or an `unwind` clause, not both" := rfl

/-- The out-of-place return arm refuses independently of callbacks. -/
example : counter C (.ret none) = .error "`return` outside a function's body" := rfl

private def overflowCallbacks : ElabRec C :=
  { callbacks C with elabBranch := fun _ => do
      let sc ← read
      unless sc.unchecked || sc.overflow.isSome do throw "missing overflow reader mode"
      tick
      let Γ ← nctx
      pure [.of Γ (.declLocal .uint (Var.ofName "x")
        (some (.binop .add rfl rfl (.simple (.lit 1 rfl)) (.simple (.lit 2 rfl)))))] }

-- Classify the generated first statement, distinguishing failure forms.
private def stmtTag {Γ Γ' : Ctx} : Stmt C Γ Γ' → Nat
  | .assert _ => 1
  | .ite _ _ (.cons .assumeFalse _) => 2
  | .ite _ _ (.cons (.revertData _) _) => 3
  | _ => 4

private def guardTag (p : SProg C) : Nat :=
  match p with
  | [] => 0
  | s :: _ => stmtTag C s.s

private def overflowResult (s : RawStmt) (sc : ElabScope := { funs := [] }) :
    Except String (Nat × Nat × Nat) :=
  (run (elabStmt1With C (overflowCallbacks C) s) sc ([], 7) {}).map
    fun r => (r.1.2.2, r.1.1.length, guardTag C r.1.1)

/-- Checked reader propagation plus insertion of a numeric overflow assertion. -/
example : overflowResult C (.checked .checking []) = .ok (8, 2, 1) := rfl

/-- Ignoring overflow inserts an assume-false branch, not an assertion. -/
example : overflowResult C (.checked .ignoring []) = .ok (8, 2, 2) := rfl

/-- Self frames select the panic-data guard. -/
example : overflowResult C (.checked .checking []) { funs := [], selfFrame := true } =
    .ok (8, 2, 3) := rfl

/-- Failure-data retention independently selects the panic-data guard. -/
example : overflowResult C (.checked .checking []) { funs := [], retainFailureData := true } =
    .ok (8, 2, 3) := rfl

/-- Unchecked propagates its reader flag without inserting an overflow guard. -/
example : overflowResult C (.unchecked []) = .ok (8, 1, 4) := by
  unfold overflowResult
  rw [unchecked_nil]
  rfl

/-- Same-mode nesting leaves guard insertion to the outermost checked block. -/
example : overflowResult C (.checked .checking []) { funs := [], overflow := some .checking } =
    .ok (8, 1, 4) := rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtControl
