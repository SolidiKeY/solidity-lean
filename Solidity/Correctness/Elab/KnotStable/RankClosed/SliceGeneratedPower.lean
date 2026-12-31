import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedSlices

/-!
# Push power at slice-generated statements

The held index and both element-copy bodies contain no push power assignment,
including inside the copy loops. `payment_le` carries a supplied payment
comparison at the original call and reader through a transfer of the form
`EntryWritesCharge.loops_transfer`. The concrete payment comparison belongs
to the final slice bounds.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceGeneratedPower

open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases
open RaisedSlices (Unopened)

/-- Whether a statement is a push power assignment. -/
def isPowerPush : RawStmt → Bool
  | .pushOpAssign .pow _ _ => true
  | _ => false

/-- A root function supported only on push power assignments. -/
def PowerOnly (roots : RawStmt → List RawExpr) : Prop :=
  ∀ s, isPowerPush s = false → roots s = []

variable {R : RawExpr → RawExpr → Prop} {e : RawExpr} {s : RawStmt}
  {roots : RawStmt → List RawExpr}

/-- The held declaration and the word and row copy bodies have no push power
roots, even in their nested statements. -/
theorem power_roots (support : PowerOnly roots) (edge : Unopened R e s) :
    s.flatMapDeep roots = [] := by
  have decl (T : RawTy) (x : String) (init : Option RawExpr) :
      roots (.decl T x init) = [] := support _ rfl
  cases edge with
  | held _ _ _ _ _ =>
    simp only [RawStmt.flatMapDeep_eq, RawStmt.blocks, decl, List.flatMap_nil, List.nil_append]
  | copy _ _ _ _ _ hc mem =>
    have memory (T : RawTy) (x : String) (init : Option RawExpr) :
        roots (.declMemory T x init) = [] := support _ rfl
    have assign (l r : RawExpr) : roots (.assign l r) = [] := support _ rfl
    have loop (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt) :
        roots (.whileLoop spec c body) = [] := support _ rfl
    revert s
    cases hc <;>
      simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        RawStmt.flatMapDeep_eq, RawStmt.blocks, decl, memory, assign, loop, List.cons_append,
        List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, eq_self, and_true]

/-- At either original slice parent and the same reader, the added charge
preserves the underlying payment comparison for a held declaration or copy body. -/
theorem payment_le {payment charged : Call → ElabScope → Nat} (support : PowerOnly roots)
    (loops_transfer : ∀ i sc, payment i sc ≤ charged i sc ∧
      ((∀ t, i = .stmt t → t.flatMapDeep roots = []) → charged i sc = payment i sc))
    (sc : ElabScope) (edge : Unopened R e s)
    (low : payment (.stmt s) sc ≤ payment (.hoist e) sc) :
    charged (.stmt s) sc ≤ charged (.hoist e) sc := by
  have empty : ∀ t, Call.stmt s = .stmt t → t.flatMapDeep roots = [] := by
    intro t eq
    cases eq
    exact power_roots support edge
  rw [(loops_transfer (.stmt s) sc).2 empty]
  exact Nat.le_trans low (loops_transfer (.hoist e) sc).1

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedPower.power_roots' depends on
    axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedPower.payment_le' depends on
    axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_le

end Solidity.ElabKnotLaws.RankClosed.SliceGeneratedPower
