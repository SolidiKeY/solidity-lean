import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight

/-! The concrete potential `potential` and its output relation `Within`, with the
facts about statement costs that need no bound: a nested statement costs less, and
the scope matters only through its declared names.

The cost of a statement is a height, not a sum: a dispatch chain has one nested
test per function, each with an external call beside it, and `unit` pays for a test only.
The bounds are in the sibling modules; nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

/-- The potential of hoisting an expression: its `weight`, except at a literal
of bytes and at `address(…)`, which a dispatch itself writes. Production answers both before its
call tail (`address` where no function has that name), so they reserve no dispatch. -/
def hoistCost (C : Contract) : RawExpr → Nat
  | .call f args =>
      if f = "address" ∨ (RawExpr.call f args).bytesLit?.isSome then 8 + weights C args
      else weight C (.call f args)
  | e => weight C e

/-- What a statement owes one of its own expressions: `hoistCost`, or, for the two
statements a dispatch writes around a candidate call (`direct`), `root`, which
charges a call of a declared function for its arguments only. -/
def charge (C : Contract) (sc : ElabScope) : Bool → RawExpr → Nat
  | true, .call f args =>
      if f = "address" ∨ f = bytesLitName then 8 + weights C args else root C sc true (.call f args)
  | _, e => hoistCost C e

/-- The maximum charge of a list. -/
def charges (C : Contract) (sc : ElabScope) (direct : Bool) : List RawExpr → Nat
  | [] => 0
  | e :: es => max (charge C sc direct e) (charges C sc direct es)

/-- The statements a dispatch writes around a candidate call. -/
def direct : RawStmt → Bool
  | .assign .. | .call .. => true
  | _ => false

/-- The charge of a statement's own expressions. -/
def own (C : Contract) (sc : ElabScope) (s : RawStmt) : Nat :=
  charges C sc (direct s) (ElabV3.statementCallExprs s)

mutual
/-- The maximum cost of the statements nested in one. -/
def nested (C : Contract) (sc : ElabScope) : RawStmt → Nat
  | .block b | .unchecked b | .checked _ b | .whileLoop _ _ b | .doWhile _ b _ | .loop _ _ b =>
      nestedList C sc b
  | .ite _ t e => max (nestedList C sc t) (nestedList C sc e)
  | .tryCall _ _ _ _ ok err _ pnc other =>
      max (max (nestedList C sc ok) (nestedList C sc err))
        (max (nestedList C sc pnc) (nestedList C sc other))
  | .forLoop _ i _ u b => max (nestedList C sc i) (max (nestedList C sc u) (nestedList C sc b))
  | _ => 0
/-- The maximum cost of a list of statements. -/
def nestedList (C : Contract) (sc : ElabScope) : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (1 + max (own C sc s) (nested C sc s)) (nestedList C sc ss)
end

/-- The potential of a statement: more than its own expressions and nested statements. -/
def stmtCost (C : Contract) (sc : ElabScope) (s : RawStmt) : Nat :=
  1 + max (own C sc s) (nested C sc s)

/-- The potential of a call that has its result captured. A call of a declared function enters
its body, which lowers the scope component of the rank, so it owes its arguments only;
any other call may dispatch and keeps all but one of its weight. -/
def callCost (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr) : Nat :=
  if f ≠ callValueName ∧ sc.funs.any (·.1 == f) = true then 1 + weights C args
  else weight C (.call f args) - 1

/-- **The potential**, for the second component of `ElabV3.weightedRank`. -/
def potential (C : Contract) : ElabV2.Call → ElabScope → Nat
  | .hoist e, _ => hoistCost C e
  | .stmt s, sc => stmtCost C sc s
  | .callRet f args .., sc => callCost C sc f args

/-- **The output relation**: an output weighs no more than its input. That the
production knot's outputs are `Within` is not proved here. -/
def Within (C : Contract) (e e' : RawExpr) : Prop := weight C e' ≤ weight C e

variable {C : Contract} {sc : ElabScope} {d : Bool}

theorem call_weight (f : String) (args : List RawExpr) :
    weight C (.call f args) = callReserve C f args.length + weights C args := by rw [weight]

theorem hoistCost_le (e : RawExpr) : hoistCost C e ≤ weight C e := by
  unfold hoistCost
  split
  · rename_i f args
    have := unit_le_reserve (C := C) f args.length
    split
    · rw [call_weight]; unfold unit at this; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem weights_lt_hoistCost (f : String) (args : List RawExpr) :
    8 + weights C args ≤ hoistCost C (.call f args) := by
  have := unit_le_reserve (C := C) f args.length
  rw [hoistCost]
  split
  · exact Nat.le_refl _
  · rw [call_weight]; unfold unit at this; omega

theorem hoistCost_pos (e : RawExpr) : 0 < hoistCost C e := by
  cases e with
  | call f args => have := weights_lt_hoistCost (C := C) f args; omega
  | _ => exact weight_pos _

theorem charge_le (e : RawExpr) : charge C sc d e ≤ weight C e := by
  unfold charge
  split
  · rename_i f args
    have := unit_le_reserve (C := C) f args.length
    split
    · rw [call_weight]; unfold unit at this; omega
    · exact root_le _
  · exact hoistCost_le _

theorem charges_le {es : List RawExpr} {n : Nat} :
    charges C sc d es ≤ n ↔ ∀ e ∈ es, charge C sc d e ≤ n := by
  induction es with
  | nil => simp [charges]
  | cons a args ih => simp only [charges, Nat.max_le, ih, List.forall_mem_cons]

theorem charge_le_charges {e : RawExpr} {es : List RawExpr} (h : e ∈ es) :
    charge C sc d e ≤ charges C sc d es := charges_le.mp (Nat.le_refl _) e h

theorem charges_append (as bs : List RawExpr) :
    charges C sc d (as ++ bs) = max (charges C sc d as) (charges C sc d bs) := by
  induction as with
  | nil => simp [charges]
  | cons a as ih => simp only [List.cons_append, charges, ih, Nat.max_assoc]

theorem nestedList_le {ss : List RawStmt} {n : Nat} :
    nestedList C sc ss ≤ n ↔ ∀ s ∈ ss, stmtCost C sc s ≤ n := by
  induction ss with
  | nil => simp [nestedList]
  | cons s ss ih => simp only [nestedList, Nat.max_le, ih, List.forall_mem_cons, stmtCost]

/-- A nested statement costs less. -/
theorem stmtCost_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    stmtCost C sc t < stmtCost C sc s := by
  have low := nestedList_le.mp (Nat.le_refl (nestedList C sc b)) t ht
  have : nestedList C sc b ≤ nested C sc s := by
    cases s <;> simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    all_goals first
      | (subst hb; simp only [nested]; exact Nat.le_refl _)
      | (rcases hb with rfl | rfl <;> simp only [nested] <;> omega)
      | (rcases hb with rfl | rfl | rfl <;> simp only [nested] <;> omega)
      | (rcases hb with rfl | rfl | rfl | rfl <;> simp only [nested] <;> omega)
  show _ < 1 + max _ _
  omega

/-- A statement costs more than each of its own expressions is charged. -/
theorem charge_lt_stmtCost {s : RawStmt} {e : RawExpr} (h : e ∈ ElabV3.statementCallExprs s) :
    charge C sc (direct s) e < stmtCost C sc s := by
  have := charge_le_charges (C := C) (sc := sc) (d := direct s) h
  unfold stmtCost own
  omega

/-- A statement costs less than `n` once its own expressions and nested statements leave room for one. -/
theorem stmtCost_lt {s : RawStmt} {n : Nat} (pos : 1 < n)
    (h : ∀ e ∈ ElabV3.statementCallExprs s, weight C e < n - 1)
    (inner : ∀ b ∈ s.blocks, ∀ t ∈ b, stmtCost C sc t < n - 1) : stmtCost C sc s < n := by
  have low : own C sc s ≤ n - 2 := charges_le.mpr fun e he => by
    have := h e he; have := charge_le (C := C) (sc := sc) (d := direct s) e; omega
  have deep (b) (hb : b ∈ s.blocks) : nestedList C sc b ≤ n - 2 := nestedList_le.mpr fun t ht => by
    have := inner b hb t ht; omega
  have : nested C sc s ≤ n - 2 := by
    cases s <;> simp only [RawStmt.blocks, List.forall_mem_cons] at deep <;> simp only [nested] <;> omega
  unfold stmtCost
  omega

mutual
/-- Only the declared names of a scope matter. -/
theorem nested_scope (sc sc' : ElabScope) (h : sc'.funs = sc.funs) :
    ∀ s, nested C sc' s = nested C sc s
  | .block b | .unchecked b | .checked _ b | .whileLoop _ _ b | .doWhile _ b _ | .loop _ _ b => by
      simp only [nested, nestedList_scope sc sc' h b]
  | .ite _ t e => by simp only [nested, nestedList_scope sc sc' h t, nestedList_scope sc sc' h e]
  | .tryCall _ _ _ _ ok err _ pnc other => by
      simp only [nested, nestedList_scope sc sc' h ok, nestedList_scope sc sc' h err,
        nestedList_scope sc sc' h pnc, nestedList_scope sc sc' h other]
  | .forLoop _ i _ u b => by
      simp only [nested, nestedList_scope sc sc' h i, nestedList_scope sc sc' h u,
        nestedList_scope sc sc' h b]
  | .assign .. | .assignPush .. | .opAssign .. | .pushOpAssign .. | .assignIncDec .. | .decl ..
  | .declStorage .. | .declMemory .. | .declStoragePush .. | .declPush .. | .delete .. | .incDec ..
  | .pushIncDec .. | .require .. | .assert .. | .requireMsg .. | .revertErr .. | .requireErr ..
  | .revertReason .. | .revertRaw .. | .requireReason .. | .call .. | .eval .. | .send ..
  | .tupleDecl .. | .tupleAssign .. | .revert | .revertMsg .. | .assumeFalse | .brk | .cont
  | .hole | .ret .. => rfl
theorem nestedList_scope (sc sc' : ElabScope) (h : sc'.funs = sc.funs) :
    ∀ ss, nestedList C sc' ss = nestedList C sc ss
  | [] => rfl
  | s :: ss => by
      have (es : List RawExpr) : charges C sc' (direct s) es = charges C sc (direct s) es := by
        induction es with
        | nil => rfl
        | cons e es ih => simp only [charges, charge, root, ih, h]
      simp only [nestedList, own, this, nested_scope sc sc' h s, nestedList_scope sc sc' h ss]
end

theorem stmtCost_scope (sc sc' : ElabScope) (h : sc'.funs = sc.funs) (s : RawStmt) :
    stmtCost C sc' s = stmtCost C sc s := by
  have := nestedList_scope (C := C) sc sc' h [s]
  simpa only [nestedList, Nat.max_zero] using this

end Solidity.ElabKnotLaws.RankPotential
