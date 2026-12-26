import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Statement

/-! `potential` at lowered loops, at the revert of `require(c, "m");`, and at a statement that calls
a declared function. The fields `body` and `message` of `StmtBounds` hold here, and
`clause` where the preprocessing raises no request above the loop's own expressions (`ClauseBounds`). -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases

variable {C : Contract} {sc : ElabScope} {p : Call → ElabScope → Nat}

/-- The field `body` of `StmtBounds`, in full. -/
theorem potential_loopBody (C : Contract) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (sc : ElabScope) : ∀ t ∈ ss, potential C (.stmt t) {sc with top := false} <
      potential C (.stmt (.loop a c ss)) sc := fun t ht =>
  Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCost_scope sc {sc with top := false} rfl t))
    (stmtCost_child (s := .loop a c ss) List.mem_cons_self ht)

/-- The field `message` of `StmtBounds`, in full. -/
theorem potential_message (C : Contract) (c : RawExpr) (m : String) (sc : ElabScope) :
    potential C (.stmt (.revertMsg m)) {sc with top := false} <
      potential C (.stmt (.requireMsg c m)) sc :=
  Nat.lt_of_le_of_lt (hoistCost_pos (C := C) c)
    (charge_lt_stmtCost (s := .requireMsg c m) List.mem_cons_self)

/-- The field `clause` of `StmtBounds`, asked only of a request that costs no more than an
expression the loop was written with. The preprocessing can raise a request above all of them, as
at an index into a `bytesN`; production makes that request too, and this leaves it out. -/
def ClauseBounds [FreshNames] (C : Contract) (p : Call → ElabScope → Nat) : Prop :=
  ∀ a a' c c' ss Γ sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      (∃ e₀ ∈ (RawStmt.loop a c ss).exprs, p (.hoist r) sc ≤ p (.hoist e₀) sc) →
      p (.hoist r) sc < p (.stmt (.loop a c ss)) sc

/-- `ClauseBounds` asks no more than `StmtBounds`. -/
theorem clauseBounds_of [FreshNames] (b : StmtBounds C p) : ClauseBounds C p :=
  fun a a' c c' ss Γ sc prep e he quiet r hr _ => b.clause a a' c c' ss Γ sc prep e he quiet r hr

/-- **A lowered loop's condition and clauses**, where the preprocessing raises no request. -/
theorem potential_clauseBounds [FreshNames] (C : Contract) : ClauseBounds C (potential C) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, h₀, low⟩ => Nat.lt_of_le_of_lt low (hoist_descent h₀ nofun)

/-- **A call statement costs more than the call it runs**, for a declared callee other than
`#callValue`; `v = f(as…);` as well. This is the decrease that no potential with the reserve of
a declared parent has (`Examples/ElabTotal/CallDecreases.lean`, `bounds_conflict`). -/
theorem potential_callStatement (C : Contract) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c resNew sf : Bool) (other : f ≠ callValueName)
    (known : sc.funs.any (·.1 == f) = true) {s : RawStmt} (direct : direct s = true)
    (own : .call f args ∈ ElabV3.statementCallExprs s) :
    potential C (.callRet f args res w t c resNew sf) sc < potential C (.stmt s) sc := by
  have := charge_lt_stmtCost (C := C) (sc := sc) own
  show callCost C sc f args < stmtCost C sc s
  rw [callCost, if_pos ⟨other, known⟩]
  rw [direct] at this
  simp only [charge, root, known, or_true, if_true] at this
  split at this <;> omega

end Solidity.ElabKnotLaws.RankPotential
