import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist

/-! Kernel-checked preparation controls; no claim about execution of generated EVM code. -/
namespace Solidity.Examples.ElabTotal.StmtTraceExistence.Hoist
open Semantics ElabAgree ElabAgree.StmtTraceExistence

private def C : Contract := { vars := [] }
private def scope : ElabScope := { funs := [], top := true, unchecked := true }
private def initialMemo : CallMemo := { starts := [("seed", 4)] }
private def middleMemo : CallMemo := { starts := [("rhs", 1), ("seed", 4)] }
private def finalMemo : CallMemo := { starts := [("target", 2), ("rhs", 1), ("seed", 4)] }
private def kept : ECtx := [("kept", .val .uint)]

private def marker : DecodeKnot C
  | .hoist (.call "rhs" []) => do
    unless (← read).top && (← read).unchecked do throw "wrong RHS scope"
    modify fun (Γ, n) => (("kept", .val .uint) :: Γ, n + 7)
    modifyThe CallMemo fun m => { m with starts := ("rhs", 1) :: m.starts }
    pure ([], .num 5)
  | .hoist (.call "target" []) => do
    unless (← read).top && (← read).unchecked do throw "wrong target scope"
    unless (← get).2 == 10 do throw "target ran before RHS"
    unless (← getThe CallMemo).starts == middleMemo.starts do throw "lost RHS memo"
    modify fun (Γ, n) => (Γ, n + 2)
    modifyThe CallMemo fun m => { m with starts := ("target", 2) :: m.starts }
    pure ([], .name "dst")
  | .hoist (.call "refuse" []) => throw "RHS refused"
  | _ => throw "unexpected recursive entry"

private def accepted : RawStmt := .assignPush (.call "target" []) (.call "rhs" [])
private def refused : RawStmt := .assignPush (.call "target" []) (.call "refuse" [])

/-- `target() = rhs().push()` prepares the receiver before the destination, preserving every observed field. -/
example : (callBodyRec C marker).hoistStmt accepted scope ([], 3) initialMemo =
    .ok ((([], .assignPush (.name "dst") (.num 5)), (kept, 12)), finalMemo) := by
  rfl

/-- The concrete witness records both calls with their exact entry scope, state and memo. -/
example : DecodeTrace C marker (fun K => (callBodyRec C K).hoistStmt accepted)
    scope ([], 3) initialMemo
    [⟨.hoist (.call "rhs" []), scope, ([], 3), initialMemo⟩,
     ⟨.hoist (.call "target" []), scope, (kept, 10), middleMemo⟩] := by
  change DecodeTrace C marker
    (fun K => do
      let (P, b) ← K (.hoist (.call "rhs" []))
      let (Q, l) ← K (.hoist (.call "target" []))
      pure (P ++ Q, RawStmt.assignPush l b)) scope ([], 3) initialMemo _
  refine .bindOk (.call _ _ _ _) rfl ?_
  refine .bindOk (.call _ _ _ _) rfl ?_
  exact .constant _ _ _ _

/-- A failing receiver gives a singleton trace, with no destination suffix. -/
example : DecodeTrace C marker (fun K => (callBodyRec C K).hoistStmt refused)
    scope ([], 3) initialMemo
    [⟨.hoist (.call "refuse" []), scope, ([], 3), initialMemo⟩] := by
  change DecodeTrace C marker
    (fun K => do
      let (P, b) ← K (.hoist (.call "refuse" []))
      let (Q, l) ← K (.hoist (.call "target" []))
      pure (P ++ Q, RawStmt.assignPush l b)) scope ([], 3) initialMemo _
  exact .bindError (.call _ _ _ _) rfl

/-- A refused RHS stops before the target, even when the target callback is cut away. -/
example : (callBodyRec C (ElabV2.cut
    (fun entry _ => match entry with | .hoist (.call "refuse" []) => 0 | _ => 1)
    1 marker)).hoistStmt refused scope ([], 3) initialMemo = .error "RHS refused" := by
  rfl

/-- Inert syntax has an empty production trace at arbitrary scope, state and memo. -/
example [FreshNames] (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTrace C k (fun K => (callBodyRec C K).hoistStmt .hole) sc st memo [] := by
  exact .constant (pure ([], RawStmt.hole)) sc st memo

/-- The witness supplies exactly the hoist premise of the landed intermediate interface. -/
example [FreshNames] (k : DecodeKnot C) :
    ∀ t scope state store, ∃ sites,
      DecodeTrace C k (fun K => (callBodyRec C K).hoistStmt t) scope state store sites :=
  hoistStmt_trace C k

/-- Full preparation agrees with the cut when its actual recorded sites decrease. -/
example [FreshNames] (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C marker).hoistStmt s sc st memo =
      (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 marker)).hoistStmt s sc st memo := by
  obtain ⟨sites, traced⟩ := hoistStmt_trace C marker s sc st memo
  exact traced.cut_run (fun _ _ => (0 : Nat)) 1 (fun _ _ => Nat.zero_lt_succ 0)

#print axioms hoistStmt_trace
end Solidity.Examples.ElabTotal.StmtTraceExistence.Hoist
