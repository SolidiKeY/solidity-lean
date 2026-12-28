import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructural

/-!
# Structural statement decreases at any charge of calls

The five decreases of `StatementStructural` with `SlicePayment.paymentAt u` in place of
`LoopPayment.payment`, for charges `u : String → Nat` of calls.

* `block`, `branch`, `body`, `checked` hold for every `u`, with no condition on it.
* `unchecked` holds for every `u` with `UncheckedStays u`, a hypothesis: the wrapping rewrite does
  not raise `paymentAt u`. At the landed charges it is `LoopPayment.unchecked_stays`
  (`landed_stays`); at other charges, `sliced` included, it is not proved here.
* `Decreases` collects the five. `decreases` states them at `u`, `sliced_decreases` and
  `sliced_codings` at `sliced hoistWeights.call`, for any leading charge and for the landed coding
  measure; both keep the hypothesis. `landed_decreases` has none on `u`.

`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementStructuralCharges
open Semantics ElabV2 RankPotential
open StatementLexLift (pair Stays rel_iff stays_nat_iff)
open LoopPayment (hoistWeights)
open SlicePayment (paymentAt paymentAt_landed sliced)
open StatementCodings (Reads Conditions)
open TryPushCodings (asked peak_child)

variable {u : String → Nat}

/-! ## The middle component -/

/-- Two components that do not rise make a pair that does not. -/
private theorem pair_stays {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}
    {p : Call → ElabScope → Nat} {i : Call} {sc : ElabScope} {m : α} {n : Nat}
    (first : Stays c i sc m) (second : Stays p i sc n) :
    Stays (pair c p) i sc (m, n) := by
  rcases second with second | second
  · exact .inl (rel_iff.mpr (.of_stays first second))
  · exact first.imp (fun first => rel_iff.mpr (.first first))
      fun first => by simp only [pair, first, second]

/-- **From a statement to one in its blocks** `paymentAt u` does not rise, for every `u`. -/
private theorem nested_stays {s t : RawStmt} {b : List RawStmt} {sc sc' : ElabScope}
    (hb : b ∈ s.blocks) (ht : t ∈ b) :
    Stays (paymentAt u) (.stmt t) sc' (paymentAt u (.stmt s) sc) :=
  stays_nat_iff.mpr <|
    Nat.add_le_add (peak_child hb ht) (Nat.le_trans (mem_le ht).1 (block_le hb).1)

/-- **The bound that `unchecked` needs of `u`**: a successful wrapping rewrite does not raise
`paymentAt u`. It is `LoopPayment.unchecked_stays` with `paymentAt u` for `payment`. -/
def UncheckedStays (u : String → Nat) : Prop :=
  ∀ (ss body : List RawStmt) (sc : ElabScope), uncheckStmts ss = .ok body → ∀ t ∈ body,
    Stays (paymentAt u) (.stmt t) {sc with unchecked := true, top := false}
      (paymentAt u (.stmt (.unchecked ss)) sc)

/-- The bound at the landed charges. -/
theorem landed_stays : UncheckedStays hoistWeights.call := by
  unfold UncheckedStays; rw [paymentAt_landed]; exact LoopPayment.unchecked_stays

/-! ## The five fields -/

section Fields
variable {leading : Call → ElabScope → Nat} {G : ElabScope → RawExpr → Nat}
  (reads : Reads leading G)
include reads

/-- The block field, for every `u`. -/
theorem block (C : Contract) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading (paymentAt u)) (potential C) (.stmt t) {sc with top := false})
      (pair (pair leading (paymentAt u)) (potential C) (.stmt (.block ss)) sc) :=
  StatementLexLift.Potential.block C ss sc fun t ht =>
    pair_stays (StatementCodings.block reads ss sc t ht)
      (nested_stays (s := .block ss) (.head _) ht)

/-- The branch field, for every `u`. -/
theorem branch (C : Contract) (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) :
    ∀ s, s ∈ t ∨ s ∈ e → WellFoundedRelation.rel
      (pair (pair leading (paymentAt u)) (potential C) (.stmt s) {sc with top := false})
      (pair (pair leading (paymentAt u)) (potential C) (.stmt (.ite c t e)) sc) :=
  StatementLexLift.Potential.branch C c t e sc fun s hs =>
    pair_stays (StatementCodings.branch reads c t e sc s hs)
      (hs.elim (nested_stays (s := .ite c t e) (.head _))
        (nested_stays (s := .ite c t e) (.tail _ (.head _))))

/-- The loop body field, for every `u`. -/
theorem body (C : Contract) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading (paymentAt u)) (potential C) (.stmt t) {sc with top := false})
      (pair (pair leading (paymentAt u)) (potential C) (.stmt (.loop a c ss)) sc) :=
  StatementLexLift.Potential.body C a c ss sc fun t ht =>
    pair_stays (StatementCodings.body reads a c ss sc t ht)
      (nested_stays (s := .loop a c ss) (.head _) ht)

/-- The checked field, for every `u`, with the original overflow guard. -/
theorem checked (C : Contract) (o : OFMode) (ss : List RawStmt) (sc : ElabScope) :
    sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (pair (pair leading (paymentAt u)) (potential C) (.stmt t)
        {sc with overflow := some o, top := false})
      (pair (pair leading (paymentAt u)) (potential C) (.stmt (.checked o ss)) sc) :=
  StatementLexLift.Potential.checked C o ss sc fun mode t ht =>
    pair_stays (StatementCodings.checked reads o ss sc mode t ht)
      (nested_stays (s := .checked o ss) (.head _) ht)

/-- The unchecked field, for a successful wrapping rewrite, at `u` with `UncheckedStays u`. -/
theorem unchecked (stays : UncheckedStays u) (C : Contract) (ss body : List RawStmt)
    (sc : ElabScope) (conditions : Conditions (G sc)) :
    uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (pair (pair leading (paymentAt u)) (potential C) (.stmt t)
        {sc with unchecked := true, top := false})
      (pair (pair leading (paymentAt u)) (potential C) (.stmt (.unchecked ss)) sc) :=
  StatementLexLift.Potential.unchecked C ss body sc fun run t ht =>
    pair_stays (StatementCodings.unchecked reads ss body sc conditions run t ht)
      (stays ss body sc run t ht)

end Fields

/-! ## The five together -/

/-- The five structural fields at `pair (pair leading middle) (potential C)`, in the form of
`StatementStructural.codings`. -/
def Decreases (leading middle : Call → ElabScope → Nat) (C : Contract) : Prop :=
  let p := pair (pair leading middle) (potential C)
  let below (child parent : RawStmt) (childScope parentScope : ElabScope) :=
    WellFoundedRelation.rel (p (.stmt child) childScope) (p (.stmt parent) parentScope)
  (∀ ss sc, ∀ t ∈ ss, below t (.block ss) {sc with top := false} sc) ∧
  (∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e → below s (.ite c t e) {sc with top := false} sc) ∧
  (∀ a c ss sc, ∀ t ∈ ss, below t (.loop a c ss) {sc with top := false} sc) ∧
  (∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    below t (.checked o ss) {sc with overflow := some o, top := false} sc) ∧
  ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    below t (.unchecked ss) {sc with unchecked := true, top := false} sc

variable {leading : Call → ElabScope → Nat} {G : ElabScope → RawExpr → Nat}

/-- **The five fields at the charges `u`**; only `unchecked` uses the last two hypotheses. -/
theorem decreases (reads : Reads leading G) (conditions : ∀ sc, Conditions (G sc))
    (stays : UncheckedStays u) (C : Contract) : Decreases leading (paymentAt u) C :=
  ⟨block reads C, branch reads C, body reads C, checked reads C,
    fun ss body sc => unchecked reads stays C ss body sc (conditions sc)⟩

/-- **The five fields where a slice costs what its copy does**, for any leading charge. -/
theorem sliced_decreases (reads : Reads leading G) (conditions : ∀ sc, Conditions (G sc))
    (stays : UncheckedStays (sliced hoistWeights.call)) (C : Contract) :
    Decreases leading (paymentAt (sliced hoistWeights.call)) C := decreases reads conditions stays C

/-- **The same with the peak of the landed coding charges first.** -/
theorem sliced_codings (stays : UncheckedStays (sliced hoistWeights.call)) (C : Contract) :
    Decreases (fun i sc => asked (OutputCodings.codings sc) i)
      (paymentAt (sliced hoistWeights.call)) C :=
  sliced_decreases StatementCodings.reads_codings StatementCodings.codings_conditions stays C

/-- The five fields at the landed component, the instance at its own charges. -/
theorem landed_decreases (reads : Reads leading G) (conditions : ∀ sc, Conditions (G sc))
    (C : Contract) : Decreases leading LoopPayment.payment C :=
  paymentAt_landed ▸ decreases reads conditions landed_stays C

/-- `Decreases` at the landed coding measure is the statement of `StatementStructural.codings`. -/
example (C : Contract) :
    Decreases (fun i sc => asked (OutputCodings.codings sc) i) LoopPayment.payment C :=
  StatementStructural.codings C

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralCharges.decreases' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decreases
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralCharges.sliced_decreases' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_decreases
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralCharges.sliced_codings' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_codings
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralCharges.landed_decreases' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_decreases

end Solidity.ElabKnotLaws.RankClosed.StatementStructuralCharges
