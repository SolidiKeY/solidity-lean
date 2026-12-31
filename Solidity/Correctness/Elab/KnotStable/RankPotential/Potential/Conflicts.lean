import Solidity.Correctness.Elab.KnotStable.CallDecreases.Bounds
import Solidity.Correctness.Elab.KnotStable.RankPotential.Conflicts

/-! Two unrestricted clauses that no potential in `Nat` meets beside the others: `named` of
`CallBounds` at a parent other than `#callValue` (`undeclared_conflict`), and `callRet` of
`CallTailBounds` at `address(a)` (`receiver_conflict`). The other restrictions of
`TailBounds`, on `callRet` at byte literals and on `dispatchTree` at `address`, have no conflict
theorem: they leave out what production does not request. Each theorem is about every potential
and concerns no run of production. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree CallArm

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

/-- **`CallBounds.named` at a parent other than `#callValue`** excludes `MemberBounds` with the step from
hoisting a call to running it. The clause drops one argument at a time, so the potential grows
with the argument count, while a named construction bounds calls with any number of repeated
arguments. Production drops the first argument in its `#callValue` branch only. -/
theorem undeclared_conflict [FreshNames] {f : String} (other : f ≠ callValueName) {sc : ElabScope}
    (m : MemberBounds C R p)
    (step : ∀ args, p (.callRet f args none 256 false false false false) sc <
      p (.hoist (.call f args)) sc) :
    ¬ ∀ args, CallBounds C p sc f args none 256 false
      (p (.callRet f args none 256 false false false false) sc) := by
  intro reserve
  let args (n : Nat) : List RawExpr := List.replicate n (.name f)
  let e : RawExpr := .named f [] [.name f]
  have growth (n : Nat) : n ≤ p (.callRet f (args n) none 256 false false false false) sc := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih ((reserve _).named f (args n) rfl)
  have low := m.request sc e _ (.named f [] _ (args (p (.hoist e) sc))
    fun a h => .inl (by simp [List.eq_of_mem_replicate h])) fun _ _ _ h => absurd (RawExpr.named.inj h).1 other
  exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_of_le_of_lt (growth _) (step _)) low)

/-- **`CallTailBounds.callRet` at `address(a)`** excludes the reserve of that parent with the
descent from a declaration to its initial value: the receiver of an external dispatch is
declared as `address(a)`. Production converts to `address` before its call tail. -/
theorem receiver_conflict [FreshNames] {a : String} {sc : ElabScope} {T : RawTy} {y : String}
    (t : HoistCallTailDecreases.CallTailBounds C R p)
    (reserve : CallBounds C p sc "address" [.name a] none 256 false
      (p (.callRet "address" [.name a] none 256 false false false false) sc)) :
    ¬ p (.hoist (.call "address" [.name a])) sc <
      p (.stmt (.decl T y (some (.call "address" [.name a])))) sc := by
  have := reserve.receiver T y a
  have := t.callRet sc "address" [.name a] [.name a] none 256 false fun _ h => .inl h
  omega

end Solidity.ElabKnotLaws.RankPotential
