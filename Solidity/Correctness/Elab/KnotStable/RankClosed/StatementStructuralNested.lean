import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralCharges

/-!
# Structural statement descent at a scoped nested rank

`block`, `branch`, `body`, `checked` and `unchecked` give the corresponding fields at
`pair (pair leading payment) q`. The leading comparison comes from `StatementCodings.Reads`.
On a leading tie, `TieBounds.transfer` transports the base payment comparison to the
reserved payment at the two scopes. On a double tie, `TieBounds.trailing` supplies the
strict drop of the Nat-valued potential `q`. The unchecked field uses the successful
rewrite with `StatementCodings.Conditions` and `StatementStructuralCharges.UncheckedStays`.
The body field compares statements in the loop's structural body.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested
open Semantics ElabV2
open StatementCodings (Reads Conditions)
open StatementLexLift (pair Falls Stays rel_iff stays_nat_iff)
open StatementStructuralCharges (UncheckedStays)
open SlicePayment (paymentAt)

variable {u : String → Nat} {leading payment q : Call → ElabScope → Nat}
  {G : ElabScope → RawExpr → Nat}

/-- The obligations on a structural edge where the leading count ties. -/
structure TieBounds (u : String → Nat) (leading payment q : Call → ElabScope → Nat)
    (child parent : RawStmt) (childScope parentScope : ElabScope) : Prop where
  /-- Transport base non-rise to the reserved payment at the actual reader scopes. -/
  transfer : leading (.stmt child) childScope = leading (.stmt parent) parentScope →
    paymentAt u (.stmt child) childScope ≤ paymentAt u (.stmt parent) parentScope →
    payment (.stmt child) childScope ≤ payment (.stmt parent) parentScope
  /-- The trailing potential must drop when both earlier components tie. -/
  trailing : leading (.stmt child) childScope = leading (.stmt parent) parentScope →
    payment (.stmt child) childScope = payment (.stmt parent) parentScope →
    q (.stmt child) childScope < q (.stmt parent) parentScope

private theorem falls {child parent : RawStmt} {childScope parentScope : ElabScope}
    (tie : TieBounds u leading payment q child parent childScope parentScope)
    (first : Stays leading (.stmt child) childScope (leading (.stmt parent) parentScope))
    (base : Stays (paymentAt u) (.stmt child) childScope (paymentAt u (.stmt parent) parentScope)) :
    Falls (pair leading payment) q (.stmt child) childScope
      (pair leading payment (.stmt parent) parentScope) (q (.stmt parent) parentScope) := by
  rcases first with first | same
  · exact .first (rel_iff.mpr (.first first))
  · rcases Nat.le_iff_lt_or_eq.mp (tie.transfer same (stays_nat_iff.mp base)) with paid | samePaid
    · exact .first (rel_iff.mpr (.inr ⟨same, paid⟩))
    · exact .inr ⟨Prod.ext same samePaid, tie.trailing same samePaid⟩

/-- Descend from a block to any of its statements. -/
theorem block (reads : Reads leading G) (ss : List RawStmt) (sc : ElabScope)
    (ties : ∀ t ∈ ss, TieBounds u leading payment q t (.block ss) {sc with top := false} sc) :
    ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading payment) q (.stmt t) {sc with top := false})
      (pair (pair leading payment) q (.stmt (.block ss)) sc) :=
  StatementLexLift.Stmt.block ss sc fun t ht =>
    falls (ties t ht) (StatementCodings.block reads ss sc t ht)
      (LoopPaymentCharges.block_stays ss sc t ht)

/-- Descend to a statement in either branch. -/
theorem branch (reads : Reads leading G) (c : RawExpr) (ys ns : List RawStmt) (sc : ElabScope)
    (ties : ∀ t, t ∈ ys ∨ t ∈ ns →
      TieBounds u leading payment q t (.ite c ys ns) {sc with top := false} sc) :
    ∀ t, t ∈ ys ∨ t ∈ ns → WellFoundedRelation.rel
      (pair (pair leading payment) q (.stmt t) {sc with top := false})
      (pair (pair leading payment) q (.stmt (.ite c ys ns)) sc) :=
  StatementLexLift.Stmt.branch c ys ns sc fun t ht =>
    falls (ties t ht) (StatementCodings.branch reads c ys ns sc t ht)
      (LoopPaymentCharges.branch_stays c ys ns sc t ht)

/-- Descend to a structural child in the loop body. -/
theorem body (reads : Reads leading G) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (sc : ElabScope)
    (ties : ∀ t ∈ ss, TieBounds u leading payment q t (.loop a c ss) {sc with top := false} sc) :
    ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading payment) q (.stmt t) {sc with top := false})
      (pair (pair leading payment) q (.stmt (.loop a c ss)) sc) :=
  StatementLexLift.Stmt.body a c ss sc fun t ht =>
    falls (ties t ht) (StatementCodings.body reads a c ss sc t ht)
      (LoopPaymentCharges.body_stays a c ss sc t ht)

/-- Descend into a checked block under the overflow guard. -/
theorem checked (reads : Reads leading G) (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (ties : sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
      TieBounds u leading payment q t (.checked o ss) {sc with overflow := some o, top := false} sc) :
    sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading payment) q (.stmt t) {sc with overflow := some o, top := false})
      (pair (pair leading payment) q (.stmt (.checked o ss)) sc) :=
  StatementLexLift.Stmt.checked o ss sc fun mode t ht =>
    falls (ties mode t ht) (StatementCodings.checked reads o ss sc mode t ht)
      (LoopPaymentCharges.checked_stays o ss sc t ht)

/-- Descend into the statements produced by a successful unchecked rewrite. -/
theorem unchecked (reads : Reads leading G) (stays : UncheckedStays u) (ss body : List RawStmt)
    (sc : ElabScope) (conditions : Conditions (G sc))
    (ties : uncheckStmts ss = .ok body → ∀ t ∈ body,
      TieBounds u leading payment q t (.unchecked ss)
        {sc with unchecked := true, top := false} sc) :
    uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (pair (pair leading payment) q (.stmt t) {sc with unchecked := true, top := false})
      (pair (pair leading payment) q (.stmt (.unchecked ss)) sc) :=
  StatementLexLift.Stmt.unchecked ss body sc fun run t ht =>
    falls (ties run t ht) (StatementCodings.unchecked reads ss body sc conditions run t ht)
      (stays ss body sc run t ht)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested.block' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms block

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested.branch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branch

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested.body' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested.checked' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checked

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested.unchecked' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked

end Solidity.ElabKnotLaws.RankClosed.StatementStructuralNested
