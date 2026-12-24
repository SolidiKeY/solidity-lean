import Solidity.Correctness.Elab.KnotStable.TryDecreases

/-! `TryBounds` is satisfiable: with only `try` statements weighing anything, by
their size, every inequality holds together, even when `R` relates every output,
so the decreases then hold at every `try` entry with no hypothesis left. All other
entries weigh nothing, which makes `operand`, `attempt` and `check` easy: this
shows consistency, not a rank that serves any other arm, and it is not `rankV3`. -/
namespace Solidity.Examples.ElabTotal.TryDecreases
open Semantics ElabV2 ElabAgree.StmtArmConditional ElabAgree.TryDecreases
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock)

/-- The size of a `try` statement; every other entry weighs nothing. -/
noncomputable def weight : Call → ElabScope → Nat
  | .stmt (.tryCall e g args rets ok err code pnc other), _ =>
    sizeOf (RawStmt.tryCall e g args rets ok err code pnc other)
  | _, _ => 0

/-- No statement weighs more than its size. -/
theorem weight_le (t : RawStmt) (sc : ElabScope) : weight (.stmt t) sc ≤ sizeOf t := by
  unfold weight; split <;> simp_all

/-- Hoisting an operand requests no `try` statement. -/
theorem request_weight {C R e i} (h : Requests C R e i) (sc : ElabScope) : weight i sc = 0 := by
  induction h with
  | call | named => rfl
  | operand _ _ ih => exact ih
  | generated h =>
    cases h with
    | power _ _ _ _ _ h | shortCircuit _ _ _ h | ternary _ _ _ h =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h <;> (try rcases h with rfl | h) <;> (try subst h) <;> rfl
    | assign | opAssign => rfl

variable (C : Contract) [FreshNames] (e : RawExpr) (g : String) (args : List RawExpr)
  (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
  (pnc other : List RawStmt) (sc : ElabScope)

/-- **Every inequality of `TryBounds` holds together**, at every entry and for any `R`. -/
theorem weight_bounds (R : RawExpr → RawExpr → Prop) :
    TryBounds C R weight e g args rets ok err code pnc other sc
      (weight (.stmt (.tryCall e g args rets ok err code pnc other)) sc) where
  operand _ _ _ _ _ i h := by rw [request_weight h sc]; simp [weight]; omega
  attempt _ _ _ _ _ _ := by simp [weight]; omega
  check _ h := by cases h <;> simp [weight] <;> omega
  own t h := by
    refine Nat.lt_of_le_of_lt (weight_le t sc) ?_
    rcases h with h | ⟨_, h⟩ <;> have := List.sizeOf_lt_of_mem h <;> simp [weight] <;> omega
  clause t h := by
    refine Nat.lt_of_le_of_lt (weight_le t _) ?_
    rcases h with h | h | h <;> have := List.sizeOf_lt_of_mem h <;> simp [weight] <;> omega
  binder _ _ _ _ := by simp [weight]; omega

/-- At this weight the decreases hold at every `try` entry, reader, state and memo. -/
theorem weight_try (st memo) :
    StmtSelectedDecreasesAt C weight (.tryCall e g args rets ok err code pnc other) sc st memo :=
  tryCall (weight_bounds C e g args rets ok err code pnc other sc fun _ _ => True)
    (fun _ _ _ _ => trivial) st memo

/-- info: 'Solidity.Examples.ElabTotal.TryDecreases.weight_try' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_try

end Solidity.Examples.ElabTotal.TryDecreases
