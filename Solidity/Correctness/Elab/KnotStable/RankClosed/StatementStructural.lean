import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCodings

/-!
# Structural statement decreases at the three-component rank

The `block`, `branch`, `body`, `checked`, and `unchecked` fields of `StmtBoundsV2`
at `pair (pair leading payment) (potential C)` follow from non-rise of the first
two components and the existing strict potential decreases. The leading component
uses `StatementCodings.Reads`, with `StatementCodings.Conditions` for the
successful unchecked rewrite. The theorem `codings` gives all five fields at
the peak of the encoder and decoder charges.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementStructural
open Semantics ElabV2 RankPotential
open StatementLexLift (pair)
open LoopPayment (payment middle_stays)
open StatementCodings (Reads Conditions)
open TryPushCodings (asked)

variable {leading : Call → ElabScope → Nat} {G : ElabScope → RawExpr → Nat}
  (reads : Reads leading G)
include reads

/-- The block field at the nested rank. -/
theorem block (C : Contract) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading payment) (potential C) (.stmt t) {sc with top := false})
      (pair (pair leading payment) (potential C) (.stmt (.block ss)) sc) :=
  StatementLexLift.Potential.block C ss sc fun t ht =>
    middle_stays (StatementCodings.block reads ss sc t ht) (LoopPayment.block_stays ss sc t ht)

/-- The branch field at the nested rank. -/
theorem branch (C : Contract) (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) :
    ∀ s, s ∈ t ∨ s ∈ e → WellFoundedRelation.rel
      (pair (pair leading payment) (potential C) (.stmt s) {sc with top := false})
      (pair (pair leading payment) (potential C) (.stmt (.ite c t e)) sc) :=
  StatementLexLift.Potential.branch C c t e sc fun s hs =>
    middle_stays (StatementCodings.branch reads c t e sc s hs)
      (LoopPayment.branch_stays c t e sc s hs)

/-- The loop body field at the nested rank. -/
theorem body (C : Contract) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading payment) (potential C) (.stmt t) {sc with top := false})
      (pair (pair leading payment) (potential C) (.stmt (.loop a c ss)) sc) :=
  StatementLexLift.Potential.body C a c ss sc fun t ht =>
    middle_stays (StatementCodings.body reads a c ss sc t ht) (LoopPayment.body_stays a c ss sc t ht)

/-- The checked field at the nested rank, with the original overflow guard. -/
theorem checked (C : Contract) (o : OFMode) (ss : List RawStmt) (sc : ElabScope) :
    sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading payment) (potential C) (.stmt t) {sc with overflow := some o, top := false})
      (pair (pair leading payment) (potential C) (.stmt (.checked o ss)) sc) :=
  StatementLexLift.Potential.checked C o ss sc fun mode t ht =>
    middle_stays (StatementCodings.checked reads o ss sc mode t ht)
      (LoopPayment.checked_stays o ss sc t ht)

/-- The unchecked field at the nested rank, for a successful wrapping rewrite. -/
theorem unchecked (C : Contract) (ss body : List RawStmt) (sc : ElabScope)
    (conditions : Conditions (G sc)) :
    uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (pair (pair leading payment) (potential C) (.stmt t) {sc with unchecked := true, top := false})
      (pair (pair leading payment) (potential C) (.stmt (.unchecked ss)) sc) :=
  StatementLexLift.Potential.unchecked C ss body sc fun run t ht =>
    middle_stays (StatementCodings.unchecked reads ss body sc conditions run t ht)
      (LoopPayment.unchecked_stays ss body sc run t ht)

omit reads in
/-- The five structural fields with the peak of the landed coding charges first. -/
theorem codings (C : Contract) :
    let p := pair (pair (fun i sc => asked (OutputCodings.codings sc) i) payment) (potential C)
    (∀ ss sc, ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) {sc with top := false})
      (p (.stmt (.block ss)) sc)) ∧
    (∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e → WellFoundedRelation.rel
      (p (.stmt s) {sc with top := false}) (p (.stmt (.ite c t e)) sc)) ∧
    (∀ a c ss sc, ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) {sc with top := false})
      (p (.stmt (.loop a c ss)) sc)) ∧
    (∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (p (.stmt t) {sc with overflow := some o, top := false}) (p (.stmt (.checked o ss)) sc)) ∧
    ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (p (.stmt t) {sc with unchecked := true, top := false}) (p (.stmt (.unchecked ss)) sc) :=
  ⟨block StatementCodings.reads_codings C,
    branch StatementCodings.reads_codings C,
    StatementStructural.body StatementCodings.reads_codings C,
    checked StatementCodings.reads_codings C,
    fun ss body sc => unchecked StatementCodings.reads_codings C ss body sc
      (StatementCodings.codings_conditions sc)⟩

end Solidity.ElabKnotLaws.RankClosed.StatementStructural
