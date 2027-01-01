import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementTupleDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleClosed

/-!
The ordinary tuple arms' direct statement requests carry no added push-power
root. The cases below use the tuple component certificate, the ABI emission
shapes, and the successful dispatch capture equations. The transfer keeps the
request and parent readers explicit. Call-tail recursion, structural descent
and slice opening have separate comparisons.
-/

namespace Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases (Component)
open CallArm (seName shape_captures)
open StatementTupleEntry (Targets)
open StatementAbiDecodeTuples (decodeDecls decodeAssigns)
open StatementTupleDispatch (Signature tree)

/-- An extra root supported only on push exponentiation. The charge in
`EntryWritesCharge.powerRoots` uses `[.call "uint" [.binop .pow b r]]`. -/
def powerRoots (charge : RawExpr → RawExpr → List RawExpr) : RawStmt → List RawExpr
  | .pushOpAssign .pow b r => charge b r
  | _ => []

variable {charge : RawExpr → RawExpr → List RawExpr}

private theorem flat {s : RawStmt} (own : powerRoots charge s = [])
    (blocks : s.blocks = []) : s.flatMapDeep (powerRoots charge) = [] := by
  simp only [RawStmt.flatMapDeep_eq, own, blocks, List.flatMap_nil, List.append_nil]

/-- The declarations before the tuple right-hand side is assigned. -/
theorem local_roots {vs : List (Option (RawTy × String))} {s : RawStmt}
    (mem : s ∈ (Targets.decl vs).declarations) : s.flatMapDeep (powerRoots charge) = [] := by
  obtain ⟨v, _, out⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨T, x⟩, _, rfl⟩ := Option.map_eq_some_iff.mp out
  exact flat rfl rfl

/-- The direct writes, captures, staged writes, and omitted impure values of a literal tuple. -/
theorem component_roots {direct ts es s} (component : Component direct ts es s) :
    s.flatMapDeep (powerRoots charge) = [] := by
  cases component <;> exact flat rfl rfl

private theorem emitted_roots {C x d Ts ls s}
    (emitted : RaisedStatementTupleDecode.Emitted C x d Ts ls s) :
    s.flatMapDeep (powerRoots charge) = [] := by
  cases emitted <;> exact flat rfl rfl

/-- The optional data capture and component declarations from ordinary `abi.decode`. -/
theorem decode_decl_roots {C x d Ts s} {vs : List (Option (RawTy × String))}
    (mem : s ∈ decodeDecls C x vs d Ts) : s.flatMapDeep (powerRoots charge) = [] :=
  emitted_roots (RaisedStatementTupleDecode.emitted_decl mem)

/-- The optional data capture and component writes from ordinary `abi.decode`. -/
theorem decode_assign_roots {C x d Ts s} {ls : List (Option RawExpr)}
    (mem : s ∈ decodeAssigns C x ls d Ts) : s.flatMapDeep (powerRoots charge) = [] :=
  emitted_roots (RaisedStatementTupleDecode.emitted_assign mem)

/-- The statement used by `StatementTupleTail.CallComparisons.write` after the result and arity checks. -/
theorem write_roots (target : RawExpr) (result : String) :
    (RawStmt.assign target (.name result)).flatMapDeep (powerRoots charge) = [] :=
  flat rfl rfl

/-- Both branches of the generated conditional are tuple assignments. -/
theorem ternary_roots (ts : List (Option RawExpr)) (c a b : RawExpr) :
    (RawStmt.ite c [.tupleAssign ts a] [.tupleAssign ts b]).flatMapDeep (powerRoots charge) = [] := by
  rw [RawStmt.flatMapDeep_eq]
  have yes : (RawStmt.tupleAssign ts a).flatMapDeep (powerRoots charge) = [] := flat rfl rfl
  have no : (RawStmt.tupleAssign ts b).flatMapDeep (powerRoots charge) = [] := flat rfl rfl
  simp [RawStmt.blocks, powerRoots, yes, no]

/-- The separate callee declaration issued before computed-value dispatch. -/
theorem callee_roots [FreshNames] (ty : String) (n : Nat) (h : RawExpr) :
    (RawStmt.decl (.named ty) (seName n) (some h)).flatMapDeep (powerRoots charge) = [] :=
  flat rfl rfl

/-- A reached dispatch capture is a declaration in either evaluation order. -/
theorem capture_roots [FreshNames] {C : Contract} {sc : ElabScope}
    {h ty : String} {ps : List String} {args actuals : List RawExpr}
    {pre : List RawStmt} {tag : RawExpr} {s : RawStmt}
    (captured : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals))
    (mem : s ∈ pre) : s.flatMapDeep (powerRoots charge) = [] := by
  have shape := dispatchCaptures_shape C sc (.name h) ty ps args (pre, tag, actuals) captured
  obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ :=
    (shape_captures shape (fun _ => True) trivial (fun _ _ => trivial) (fun _ => trivial)).1 s mem <;>
      exact flat rfl rfl

/-- With no candidates the failure itself is requested, in either failure-data mode. -/
theorem failure_roots (sc : ElabScope) : (StatementTupleDispatch.failure sc).flatMapDeep (powerRoots charge) = [] := by
  unfold StatementTupleDispatch.failure
  split <;> exact flat rfl rfl

/-- The dispatch tree consists of tests with tuple writes and the failure leaf. -/
theorem tree_roots (sc : ElabScope) (ts : List (Option RawExpr)) (tag : RawExpr)
    (actuals : List RawExpr) (cands : List (String × Nat)) :
    (tree ts tag actuals cands (StatementTupleDispatch.failure sc)).flatMapDeep (powerRoots charge) = [] := by
  induction cands with
  | nil => exact failure_roots sc
  | cons c cs ih =>
    obtain ⟨g, n⟩ := c
    change (RawStmt.ite (.binop .eqB tag (.num n)) [.tupleAssign ts (.call g actuals)]
      [tree ts tag actuals cs (StatementTupleDispatch.failure sc)]).flatMapDeep (powerRoots charge) = []
    rw [RawStmt.flatMapDeep_eq]
    have yes : (RawStmt.tupleAssign ts (.call g actuals)).flatMapDeep
        (powerRoots charge) = [] := flat rfl rfl
    simp [RawStmt.blocks, powerRoots, yes, ih]

/-- The payment with calls free, before the extra push-power root. -/
abbrev payment : Call → ElabScope → Nat :=
  DispatchReserve.value (EntryStatementWrites.headed (fun _ _ _ => 0) .payment)

/-- The interface of `EntryWritesCharge.loops_transfer` at the chosen added root. -/
abbrev LoopsTransfer (charge : RawExpr → RawExpr → List RawExpr)
    (repaired : Call → ElabScope → Nat) : Prop :=
  ∀ i sc, payment i sc ≤ repaired i sc ∧
    ((∀ s, i = .stmt s → s.flatMapDeep (powerRoots charge) = []) → repaired i sc = payment i sc)

/-- Apply the payment repair at a direct statement request and its parent reader. -/
theorem transfer {repaired : Call → ElabScope → Nat} (loops_transfer : LoopsTransfer charge repaired)
    {s parent : RawStmt} {sc parentSc : ElabScope} (roots : s.flatMapDeep (powerRoots charge) = [])
    (low : payment (.stmt s) sc ≤ payment (.stmt parent) parentSc) :
    repaired (.stmt s) sc ≤ repaired (.stmt parent) parentSc := by
  rw [(loops_transfer (.stmt s) sc).2 (fun t eq => Call.stmt.inj eq ▸ roots)]
  exact Nat.le_trans low (loops_transfer (.stmt parent) parentSc).1

/-- Transfer the capture and tree comparisons under the reached dispatch guards
of `StatementTupleDispatch.DispatchBounds`. -/
theorem dispatch_transfer [FreshNames] {repaired : Call → ElabScope → Nat}
    (loops_transfer : LoopsTransfer charge repaired)
    {C : Contract} {sc parentSc : ElabScope} {parent : RawStmt}
    {ts : List (Option RawExpr)} {h ty : String} {args actuals : List RawExpr}
    {ps rs : List String} {pre : List RawStmt} {tag : RawExpr} {cands : List (String × Nat)}
    (signature : Signature C ty ts args ps rs)
    (scanned : ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands)
    (captured : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals))
    (low : Signature C ty ts args ps rs →
      ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
      ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) →
      ∀ s ∈ pre ++ [tree ts tag actuals cands (StatementTupleDispatch.failure sc)],
        payment (.stmt s) sc ≤ payment (.stmt parent) parentSc)
    {s} (mem : s ∈ pre ++ [tree ts tag actuals cands (StatementTupleDispatch.failure sc)]) :
    repaired (.stmt s) sc ≤ repaired (.stmt parent) parentSc := by
  apply transfer loops_transfer _ (low signature scanned captured s mem)
  rcases List.mem_append.mp mem with cap | fold
  · exact capture_roots captured cap
  · cases List.mem_singleton.mp fold
    exact tree_roots sc ts tag actuals cands

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.local_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms local_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.component_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms component_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.decode_decl_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decode_decl_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.decode_assign_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decode_assign_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.write_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms write_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.ternary_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ternary_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.callee_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms callee_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.capture_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capture_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.failure_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms failure_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.tree_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tree_roots

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple.dispatch_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch_transfer

end Solidity.ElabKnotLaws.RankClosed.EntryPowerTuple
