import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-!
Branch-local counter floors for the declaration/write arms of `elabStmt1With`.
The parent must discharge the explicitly supplied recursive callback floors.
These facts do not assert preprocessing correctness or whole-run allocation
correctness, and do not close `Solidity.Goals.lowerLoopsCorrect`.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics

section StmtDeclarations
private theorem optionMapM_above {α β : Type} (n : Nat) (f : α → ElabM β)
    (o : Option α) (h : ∀ a, Above n (f a)) : Above n (o.mapM f) := by
  cases o with
  | none => exact above_pure n none
  | some a => exact above_bind (h a) fun b => above_pure n (some b)

variable (C : Contract) [FreshNames]

-- Compose the real monadic program; leave all errors and state layers intact.
set_option hygiene false in
local macro "stmt_floor_step" : tactic => `(tactic| first
  | contradiction
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact above_liftM _ _
  | with_reducible exact ctx_above _
  | with_reducible exact nctx_above _
  | with_reducible exact checkIn_above _ _ _ _ _
  | with_reducible exact synthM_above _ _ _
  | with_reducible exact declare_above _ _ _ _
  | with_reducible exact declareShape_above _ _ _
  | with_reducible exact afterCapture_above _ _ _ _
  | with_reducible exact elabSize_above _ _ _
  | with_reducible exact elabNewTy_above _ _ _
  | with_reducible exact narrowCheck_above _ _ _ _ _
  | with_reducible exact elabOpTarget_above _ _ _
  | with_reducible exact elabIncTarget_above _ _ _
  | with_reducible apply stmtP_floor
  | with_reducible apply stmt1_floor
  | with_reducible apply receiver_floor
  | with_reducible apply receiver_push_floor
  | with_reducible apply post_floor
  | with_reducible apply call_floor
  | with_reducible apply mem_floor
  | with_reducible apply storage_floor
  | with_reducible apply tuple_floor
  | with_reducible apply stmts_floor
  | with_reducible apply above_read
  | with_reducible apply optionMapM_above
  | with_reducible apply above_bind
  | with_reducible apply above_forIn
  | (with_reducible intro _; try dsimp only)
  | split)
local macro "stmt_floor" : tactic => `(tactic| repeat (any_goals stmt_floor_step))

-- Eliminate outer match equations before inspecting the selected statement arm.
set_option hygiene false in
local macro "select_stmt_arm" : tactic => `(tactic| (
  unfold elabStmt1With
  dsimp only
  split <;> rename_i selected_eq
  all_goals first | cases selected_eq | (solve | simp_all)
  all_goals try (solve | simp_all)))

/-- Narrowing checks after a write preserve every input floor. -/
theorem narrowPost_above (n : Nat) (l r : RawExpr) : Above n (narrowPost C l r) := by
  unfold narrowPost
  stmt_floor

/-- Storage push declarations retain type checking and the alias binding. -/
theorem stmt_declStoragePush_above (n : Nat) (rc : ElabRec C) (T x b) :
    Above n (elabStmt1With C rc (.declStoragePush T x b)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Primitive push declarations retain the post-declaration context conversion. -/
theorem stmt_declPush_above (n : Nat) (rc : ElabRec C) (T x b) :
    Above n (elabStmt1With C rc (.declPush T x b)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Push assignment includes storage-pointer rebinding and primitive writes. -/
theorem stmt_assignPush_above (n : Nat) (rc : ElabRec C) (l b) :
    Above n (elabStmt1With C rc (.assignPush l b)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Scalar call results retain declarations and shape recording. -/
theorem stmt_decl_call_above (n : Nat) (rc : ElabRec C) (T x f args)
    (call_floor : ∀ p w, Above n (rc.elabCall f args (some (Var.ofName x, p)) w true)) :
    Above n (elabStmt1With C rc (.decl T x (some (.call f args)))) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Storage call results use the generated alias continuation. -/
theorem stmt_declStorage_call_above (n : Nat) (rc : ElabRec C) (T x f args)
    (storage_floor : ∀ R, Above n (rc.elabStorageCall f args R fun Γ r =>
      pure (.of ((r, .alias R) :: Γ)
        (.declStorage R (Var.ofName x) (some (.path (.alias .here))))))) :
    Above n (elabStmt1With C rc (.declStorage T x (some (.call f args)))) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Memory call results use the generated memory continuation. -/
theorem stmt_declMemory_call_above (n : Nat) (rc : ElabRec C) (T x f args)
    (mem_floor : ∀ R, Above n (rc.elabMemCall f args R fun Γ r hm =>
      pure (.of ((r, .mem R) :: Γ)
        (.declMem R (Var.ofName x) (some (.alias (.var .here hm))) rfl hm)))) :
    Above n (elabStmt1With C rc (.declMemory T x (some (.call f args)))) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Uninitialized decl has no recursive callback obligation. -/
theorem stmt_decl_none_above (n : Nat) (rc : ElabRec C) (T x) :
    Above n (elabStmt1With C rc (.decl T x none)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Ordinary decl initialization retains the actual conversion checks. -/
theorem stmt_decl_init_above (n : Nat) (rc : ElabRec C) (T x e)
    (hc : ∀ f args, e ≠ .call f args) :
    Above n (elabStmt1With C rc (.decl T x (some e))) := by
  have post_floor := narrowPost_above C n
  select_stmt_arm
  all_goals first
    | exact (hc _ _ rfl).elim
    | stmt_floor

/-- Uninitialized declStorage has no recursive callback obligation. -/
theorem stmt_declStorage_none_above (n : Nat) (rc : ElabRec C) (T x) :
    Above n (elabStmt1With C rc (.declStorage T x none)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Ordinary declStorage initialization retains the actual conversion checks. -/
theorem stmt_declStorage_init_above (n : Nat) (rc : ElabRec C) (T x e)
    (hc : ∀ f args, e ≠ .call f args) :
    Above n (elabStmt1With C rc (.declStorage T x (some e))) := by
  have post_floor := narrowPost_above C n
  select_stmt_arm
  all_goals first
    | exact (hc _ _ rfl).elim
    | stmt_floor

/-- Uninitialized declMemory has no recursive callback obligation. -/
theorem stmt_declMemory_none_above (n : Nat) (rc : ElabRec C) (T x) :
    Above n (elabStmt1With C rc (.declMemory T x none)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Ordinary declMemory initialization retains the actual conversion checks. -/
theorem stmt_declMemory_init_above (n : Nat) (rc : ElabRec C) (T x e)
    (hc : ∀ f args, e ≠ .call f args)
    (hn : ∀ T n, e ≠ .newArr T n) :
    Above n (elabStmt1With C rc (.declMemory T x (some e))) := by
  have post_floor := narrowPost_above C n
  select_stmt_arm
  all_goals first
    | exact (hc _ _ rfl).elim
    | exact (hn _ _ rfl).elim
    | stmt_floor

/-- A new memory array retains size evaluation before the declaration. -/
theorem stmt_declMemory_new_above (n : Nat) (rc : ElabRec C) (T x U size) :
    Above n (elabStmt1With C rc (.declMemory T x (some (.newArr U size)))) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Allocation assignment retains both location writes and memory rebinding. -/
theorem stmt_assign_new_above (n : Nat) (rc : ElabRec C) (l T size) :
    Above n (elabStmt1With C rc (.assign l (.newArr T size))) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Call assignment selects the callback for the actual synthesized target. -/
theorem stmt_assign_call_above (n : Nat) (rc : ElabRec C) (l f args)
    (call_floor : ∀ x p w, Above n (rc.elabCall f args (some (x, p)) w false))
    (mem_floor : ∀ R xn, Above n (rc.elabMemCall f args R fun Γ' r hm => do
      let Γr : NCtx := (r, .mem R) :: Γ'
      pure (.of Γr (.rebindMem (← Γr.idx xn (.mem R)) (.alias (.var .here hm))))))
    (storage_floor : ∀ R xn, Above n (rc.elabStorageCall f args R fun Γ' r => do
      let Γr : NCtx := (r, .alias R) :: Γ'
      pure (.of Γr (.rebind (← Γr.idx xn (.alias R)) (.path (.alias .here)))))) :
    Above n (elabStmt1With C rc (.assign l (.call f args))) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Ordinary assignment includes local/storage/memory writes and rebinding. -/
theorem stmt_assign_plain_above (n : Nat) (rc : ElabRec C) (l r)
    (hc : ∀ f args, r ≠ .call f args) (hn : ∀ T size, r ≠ .newArr T size) :
    Above n (elabStmt1With C rc (.assign l r)) := by
  have post_floor := narrowPost_above C n
  select_stmt_arm
  all_goals first
    | exact (hc _ _ rfl).elim
    | exact (hn _ _ rfl).elim
    | stmt_floor

/-- Compound push preserves narrowing checks after the generated write. -/
theorem stmt_pushOpAssign_above (n : Nat) (rc : ElabRec C) (op b r) :
    Above n (elabStmt1With C rc (.pushOpAssign op b r)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Push increment/decrement preserves the appended-slot narrowing check. -/
theorem stmt_pushIncDec_above (n : Nat) (rc : ElabRec C) (op b) :
    Above n (elabStmt1With C rc (.pushIncDec op b)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Plain receiver push retains default/shape/fit checks and argument arity. -/
theorem stmt_push_above (n : Nat) (rc : ElabRec C) (e args)
    (hc : ∀ f xs, e ≠ .call f xs) :
    Above n (elabStmt1With C rc (.call (.field e "push") args)) := by
  select_stmt_arm
  all_goals first | exact (hc _ _ rfl).elim | stmt_floor

/-- Empty push on a call result uses only the default-element receiver callback. -/
theorem stmt_callReceiver_push_empty_above (n : Nat) (rc : ElabRec C) (f args)
    (h : Above n (rc.elabCallReceiver f args fun _ E => do
      match hd : E.defaultOkS with
      | true => pure (.push none (by simp only [Option.isSome_none, hd, Bool.or_true]))
      | false => throw "push() of an element whose default is not well-formed")) :
    Above n (elabStmt1With C rc (.call (.field (.call f args) "push") [])) := h

/-- A one-argument push uses only the value-receiver callback. -/
theorem stmt_callReceiver_push_one_above (n : Nat) (rc : ElabRec C) (f args a)
    (h : Above n (rc.elabCallReceiverPush f args a)) :
    Above n (elabStmt1With C rc (.call (.field (.call f args) "push") [a])) := h

/-- Malformed push arity is refused before either receiver callback. -/
theorem stmt_callReceiver_push_many_above (n : Nat) (rc : ElabRec C) (f args a b rest) :
    Above n (elabStmt1With C rc (.call (.field (.call f args) "push") (a :: b :: rest))) :=
  above_throw n "push takes at most one argument"

/-- Compound assignment's rewrite callbacks receive only generated assignments. -/
theorem stmt_opAssign_above (n : Nat) (rc : ElabRec C) (op l r)
    (stmtP_floor : ∀ e, Above n (rc.elabStmtP (.assign l e)))
    (stmt1_floor : ∀ e, Above n (rc.elabStmt1 (.assign l e))) :
    Above n (elabStmt1With C rc (.opAssign op l r)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Increment/decrement preserves the real target preparation and narrow check. -/
theorem stmt_incDec_above (n : Nat) (rc : ElabRec C) (op l) :
    Above n (elabStmt1With C rc (.incDec op l)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Assignment of an increment result retains target and conversion checks. -/
theorem stmt_assignIncDec_above (n : Nat) (rc : ElabRec C) (x op l) :
    Above n (elabStmt1With C rc (.assignIncDec x op l)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

/-- Plain receiver pop has no recursive callback. -/
theorem stmt_pop_above (n : Nat) (rc : ElabRec C) (e)
    (hc : ∀ f xs, e ≠ .call f xs) :
    Above n (elabStmt1With C rc (.call (.field e "pop") [])) := by
  select_stmt_arm
  all_goals first | exact (hc _ _ rfl).elim | stmt_floor

/-- Pop on a call result retains the generated receiver operation. -/
theorem stmt_callReceiver_pop_above (n : Nat) (rc : ElabRec C) (f args)
    (h : Above n (rc.elabCallReceiver f args fun _ _ => pure .pop)) :
    Above n (elabStmt1With C rc (.call (.field (.call f args) "pop") [])) := h

/-- Transfer's recipient and value checks retain their original order. -/
theorem stmt_transfer_above (n : Nat) (rc : ElabRec C) (e a) :
    Above n (elabStmt1With C rc (.call (.field e "transfer") [a])) := by
  select_stmt_arm
  all_goals stmt_floor

/-- A constructor statement delegates to precisely its constructor callback. -/
theorem stmt_constructor_above (n : Nat) (rc : ElabRec C) (args)
    (h : Above n (rc.elabCtor args)) :
    Above n (elabStmt1With C rc (.call (.name "constructor") args)) := h

/-- An ordinary named call uses the no-result callback, at its default width. -/
theorem stmt_namedCall_above (n : Nat) (rc : ElabRec C) (f args)
    (hf : f ≠ "constructor") (h : Above n (rc.elabCall f args none 256 false)) :
    Above n (elabStmt1With C rc (.call (.name f) args)) := by
  select_stmt_arm
  all_goals first | exact h | stmt_floor

/-- Tuple assignment delegates to the nondirect tuple callback. -/
theorem stmt_tupleAssign_above (n : Nat) (rc : ElabRec C) (ts rhs)
    (h : Above n (rc.elabTuple ts rhs false)) :
    Above n (elabStmt1With C rc (.tupleAssign ts rhs)) := h

/-- Tuple declarations first reject reads of declared names, then elaborate the
exact declaration list and finally the direct tuple assignment. -/
theorem stmt_tupleDecl_above (n : Nat) (rc : ElabRec C) (vs : List (Option (RawTy × String))) (rhs : RawExpr)
    (stmts_floor : Above n (rc.elabStmtsP
      (vs.filterMap fun v => v.map fun (T, x) => .decl T x none)))
    (tuple_floor : Above n (rc.elabTuple
      (vs.map fun v => v.map fun (_, x) => .name x) rhs true)) :
    Above n (elabStmt1With C rc (.tupleDecl vs rhs)) := by
  unfold elabStmt1With
  dsimp only
  stmt_floor

end StmtDeclarations
end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
