import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-!
# Floors for statement control arms

These are local induction obligations for the original elaboration lane.
Each arm assumes floors only for its actual recursive callbacks. The imported
`Above` framework is the immutable joint-integration input; this module does
not assemble a complete statement or whole-run theorem.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtControl

open Semantics
variable {C : Contract} [FreshNames]

/-- The out-of-place `ret` arm refuses, for every record and floor. -/
theorem ret_above (n : Nat) (rc : ElabRec C) (e : Option RawExpr) :
    Above n (elabStmt1With C rc (.ret e)) := by
  exact above_throw _ _

/-- The out-of-place `brk` arm refuses, for every record and floor. -/
theorem brk_above (n : Nat) (rc : ElabRec C)  :
    Above n (elabStmt1With C rc (.brk)) := by
  exact above_throw _ _

/-- The out-of-place `cont` arm refuses, for every record and floor. -/
theorem cont_above (n : Nat) (rc : ElabRec C)  :
    Above n (elabStmt1With C rc (.cont)) := by
  exact above_throw _ _

/-- The out-of-place `hole` arm refuses, for every record and floor. -/
theorem hole_above (n : Nat) (rc : ElabRec C)  :
    Above n (elabStmt1With C rc (.hole)) := by
  exact above_throw _ _

/-- Surface loop delegation uses only the statement-list callback floor. -/
theorem whileLoop_above (n : Nat) (rc : ElabRec C)
    (h : ∀ ss, Above n (rc.elabStmtsP ss)) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) :
    Above n (elabStmt1With C rc (.whileLoop a c ss)) := by
  exact above_bind (above_of_keeps (lowerLoops_keeps none _) n) h

/-- Surface loop delegation uses only the statement-list callback floor. -/
theorem forLoop_above (n : Nat) (rc : ElabRec C)
    (h : ∀ ss, Above n (rc.elabStmtsP ss)) (a : RawLoopSpec) (init : List RawStmt) (c : Option RawExpr) (upd ss : List RawStmt) :
    Above n (elabStmt1With C rc (.forLoop a init c upd ss)) := by
  exact above_bind (above_of_keeps (lowerLoops_keeps none _) n) h

/-- Surface loop delegation uses only the statement-list callback floor. -/
theorem doWhile_above (n : Nat) (rc : ElabRec C)
    (h : ∀ ss, Above n (rc.elabStmtsP ss)) (a : RawLoopSpec) (ss : List RawStmt) (c : RawExpr) :
    Above n (elabStmt1With C rc (.doWhile a ss c)) := by
  exact above_bind (above_of_keeps (lowerLoops_keeps none _) n) h

/-- A block delegates to the branch callback. -/
theorem block_above (n : Nat) (rc : ElabRec C)
    (h : ∀ ss, Above n (rc.elabBranch ss)) (ss : List RawStmt) :
    Above n (elabStmt1With C rc (.block ss)) := h ss

/-- A bare revert allocates nothing. -/
theorem revert_above (n : Nat) (rc : ElabRec C) :
    Above n (elabStmt1With C rc .revert) := by
  exact above_bind (nctx_above n) fun _ => above_pure _ _

/-- `assumeFalse` allocates nothing. -/
theorem assumeFalse_above (n : Nat) (rc : ElabRec C) :
    Above n (elabStmt1With C rc .assumeFalse) := by
  exact above_bind (nctx_above n) fun _ => above_pure _ _

/-- The already-hoisted eval arm returns an empty program. -/
theorem eval_above (n : Nat) (rc : ElabRec C) (e : List RawExpr) :
    Above n (elabStmt1With C rc (.eval e)) := above_pure _ _

/-- Require uses the existing noncallback expression checker floor. -/
theorem require_above (n : Nat) (rc : ElabRec C) (e : RawExpr) :
    Above n (elabStmt1With C rc (.require e)) := by
  exact above_bind (nctx_above n) fun Γ =>
    above_bind (checkIn_above C n Γ .bool e) fun _ => above_pure _ _

/-- Both branches of a conditional have the universal scope obligation. -/
theorem ite_above (n : Nat) (rc : ElabRec C)
    (h : ∀ Γ ss, Above n (rc.elabScope Γ ss))
    (e : RawExpr) (thn els : List RawStmt) :
    Above n (elabStmt1With C rc (.ite e thn els)) := by
  exact above_bind (nctx_above n) fun Γ =>
    above_bind (checkIn_above C n Γ .bool e) fun _ =>
    above_bind (h Γ thn) fun _ => above_bind (h Γ els) fun _ => above_pure _ _

/-- Unchecked preprocessing is a pure exception lift, not a callback. -/
theorem unchecked_above (n : Nat) (rc : ElabRec C)
    (h : ∀ ss, Above n (rc.elabBranch ss)) (ss : List RawStmt) :
    Above n (elabStmt1With C rc (.unchecked ss)) := by
  exact above_bind (above_of_keeps (keeps_lift _) n) fun ss' =>
    above_withReader _ (h ss')

omit [FreshNames] in
private theorem listMap_above {α β : Type} (n : Nat) (f : α → ElabM β)
    (h : ∀ a, Above n (f a)) (xs : List α) : Above n (xs.mapM f) := by
  induction xs with
  | nil => exact above_pure _ _
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact above_bind (h a) fun _ => above_bind ih fun _ => above_pure _ _

omit [FreshNames] in
private theorem optionMap_above {α β : Type} (n : Nat) (f : α → ElabM β)
    (h : ∀ a, Above n (f a)) (x : Option α) : Above n (x.mapM f) := by
  cases x with
  | none => exact above_pure _ _
  | some a => exact above_bind (h a) fun _ => above_pure _ _

-- Local proof steps use the public framework; no alternate callback record.
set_option hygiene false in
local macro "control_step" listFloor:ident optionFloor:ident : tactic => `(tactic| first
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact nctx_above _
  | with_reducible apply checkIn_above
  | with_reducible apply hExpr
  | with_reducible apply hQ
  | with_reducible apply hScope
  | with_reducible apply hBranch
  | with_reducible apply $listFloor
  | with_reducible apply $optionFloor
  | with_reducible apply above_withReader
  | with_reducible refine above_read fun sc => ?_
  | with_reducible apply above_bind
  | (with_reducible intro _; try dsimp only)
  | split
  | dsimp only)
local macro "control_auto" listFloor:ident optionFloor:ident : tactic =>
  `(tactic| repeat (any_goals (control_step $listFloor $optionFloor)))

/-- Assertion covers both ordinary and retained failure-data frames. -/
theorem assert_above (n : Nat) (rc : ElabRec C) (e : RawExpr) :
    Above n (elabStmt1With C rc (.assert e)) := by
  unfold elabStmt1With
  control_auto listMap_above optionMap_above

/-- Checked blocks include same-mode nesting and different-mode refusal. -/
theorem checked_above (n : Nat) (rc : ElabRec C)
    (hBranch : ∀ ss, Above n (rc.elabBranch ss)) (o : OFMode) (ss : List RawStmt) :
    Above n (elabStmt1With C rc (.checked o ss)) := by
  unfold elabStmt1With
  control_auto listMap_above optionMap_above

/-- Every internal-loop alternative, including malformed annotations, preserves
its floor when the three callbacks preserve it universally. No successful-run
premise is imposed on the complete statement. -/
theorem loop_above (n : Nat) (rc : ElabRec C)
    (hExpr : ∀ Γ p e w, Above n (rc.loopExpr Γ p e w))
    (hQ : ∀ Γ q, Above n (rc.loopQ Γ q))
    (hScope : ∀ Γ ss, Above n (rc.elabScope Γ ss))
    (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) :
    Above n (elabStmt1With C rc (.loop a c ss)) := by
  unfold elabStmt1With
  control_auto listMap_above optionMap_above

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtControl
