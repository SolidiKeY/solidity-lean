import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralReserve

/-!
# Blocks and source loops at the rank where a head costs what its call costs

The comparisons of the fields `block`, `unchecked`, `checked` and `loop` of
`StatementCasesV2.StatementFamilies`, with the guards of the fields of these names in `StmtBoundsV2`,
at `rank a b q`: the leading count at the charges `a`, then the payment at `b`, both by
`DispatchReserve.value`, then `q`.

**The charges.** `Charges` has a charge of calls and one of heads, which may read the scope. The
statements in a block use only that both read no more of it than its functions (`Reads`). The loops use
only that the calls that the passes write (`TryPushCodings.Written`) are free in the scope at hand; for
the payment, `PassPaymentCharges.FreeWrites`, which leaves out `bytesLitName`. No comparison here uses
that a head costs what the call costs, or that the reserve bounds a charge. `charged K r u` charges both
alike: at least `r` at the names `K sc`, and `u sc` elsewhere. If `K` reads only the functions and has no
name in `Written`, it meets both conditions at reserve 1 over `DecodeDeclaredSlice.leadV2` (`leading_reads`,
`leading_free`) and at reserve 3 over `sliced hoistWeights.call` (`payment_reads`, `payment_free`).

**Children** (`block`, `body`, `checked`, `unchecked`). Neither component rises, by
`StatementStructuralReserve.structural`, which holds at any charges that the readers keep and bounds
the expressions, the calls of nested call statements and the loop units of a rewritten statement. Where
both tie, `RefinedPotential.refined_scopeBounds` gives the strict drop of `refined C`. `body` is about
the body of a lowered loop, not its condition or clauses.

**Source loops** (`loop`). The passes raise neither component, by
`StatementLoopPrepareReserve.value_prepared`. From the prepared loop to a lowered statement the leading
count does not rise and the payment drops, by `StatementLoopLowerReserve.lowers_leading` and
`lowers_payment`. So the drop comes before any last component.

`entry_core` has the four at these reserves, for any such `K`, as `StatementClosed.Nested`; an example has
the names of `RaisedEntry.Raised`, over `leadV2` where `RaisedEntry.leading` has `LeadingCount.lead`.
Conditions, clauses and other requests of a statement are not treated, and
**`Solidity.Goals.elabKernelTotal` is not proved here**.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementCore
open Semantics ElabV2 ElabAgree StmtDecreases
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (rel_iff)
open TryPushCodings (Written count_conditions)
open PassPaymentCharges (FreeWrites)
open DecodeDeclaredSlice (leadV2)
open FreshCallValue (refined)
open StatementLoopLowerReserve (lowers_leading lowers_payment prepared_loop)
open StatementLoopPrepareReserve (value_prepared)
open StatementStructuralReserve (Kept structural)
open DispatchReserve

/-! ## The charges -/

/-- What a scope charges a call and a head. -/
structure Charges where
  call : ElabScope → String → Nat
  head : ElabScope → String → Nat

/-- The component at these charges. -/
abbrev Charges.value (a : Charges) (p : Part) : Call → ElabScope → Nat :=
  DispatchReserve.value fun sc => scheme (a.call sc) (a.head sc) p

/-- The charges read only the functions of the scope. -/
def Charges.Reads (a : Charges) : Prop := ∀ sc sc' : ElabScope, sc'.funs = sc.funs →
  a.call sc' = a.call sc ∧ a.head sc' = a.head sc

/-- **A head costs what the call costs**: at least `r` at the names `K sc`, and `u sc` elsewhere. -/
noncomputable def charged (K : ElabScope → String → Prop) (r : Nat) (u : ElabScope → String → Nat) :
    Charges := ⟨fun sc => charge (K sc) r (u sc), fun sc => charge (K sc) r (u sc)⟩

/-- **The rank**: the leading count at `a`, the payment at `b`, then `q`. -/
abbrev rank (a b : Charges) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (a.value .leading) (b.value .payment)) q

variable {a b : Charges} {p : Part} {K : ElabScope → String → Prop}

theorem Charges.Reads.kept (h : a.Reads) : Kept fun sc => scheme (a.call sc) (a.head sc) p :=
  .of_funs fun sc sc' same => by simp only [h sc sc' same]

theorem reads_charged {r : Nat} {u : ElabScope → String → Nat}
    (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc)
    (reads : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → u sc' = u sc) : (charged K r u).Reads :=
  fun sc sc' h => by simp only [charged, names sc sc' h, reads sc sc' h, and_self]

theorem leading_reads (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc) :
    (charged K 1 leadV2).Reads := reads_charged names fun sc sc' h => by
  have : CallCodings.coding sc' = CallCodings.coding sc := by funext f; simp only [CallCodings.coding, h]
  funext f; simp only [leadV2, SliceCodings.settled, PassCodings.codingIn, this]

theorem payment_reads (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc) :
    (charged K 3 fun _ => sliced hoistWeights.call).Reads := reads_charged names fun _ _ _ => rfl

/-- In the leading count the calls that the passes write are free. -/
theorem leading_free {sc : ElabScope} (out : ∀ f, Written f → ¬ K sc f) (f : String)
    (h : Written f) : (charged K 1 leadV2).call sc f = 0 :=
  have uncoded := PassCodings.coding_unwritten h
  (if_neg (out f h)).trans <| (DecodeDeclaredSlice.leadV2_other fun hf => uncoded <|
    (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f hf).trans
    (LeadingCount.lead_other uncoded)

/-- They are free in the payment. -/
theorem payment_free {sc : ElabScope} (out : ∀ f, Written f → ¬ K sc f) :
    FreeWrites ((charged K 3 fun _ => sliced hoistWeights.call).call sc) :=
  ⟨fun f h other => (if_neg (out f h)).trans (PassPaymentCharges.sliced_free.free f h other)⟩

/-! ## The statements in a block -/

section Children
variable (ha : a.Reads) (hb : b.Reads) (C : Contract)

/-- Neither component rises and the last one drops. -/
private theorem falls {q : Call → ElabScope → Nat} {i j : Call} {sc sc' : ElabScope}
    (first : a.value .leading i sc' ≤ a.value .leading j sc)
    (second : b.value .payment i sc' ≤ b.value .payment j sc) (last : q i sc' < q j sc) :
    WellFoundedRelation.rel (rank a b q i sc') (rank a b q j sc) :=
  rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨first, second⟩)) last)

include ha hb

/-- **The comparison of the field `block`.** -/
theorem block (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss, WellFoundedRelation.rel
    (rank a b (refined C) (.stmt t) {sc with top := false})
    (rank a b (refined C) (.stmt (.block ss)) sc) := fun t ht =>
  falls ((structural ha.kept).block ss sc t ht) ((structural hb.kept).block ss sc t ht)
    ((RefinedPotential.refined_scopeBounds C).1.block ss sc t ht)

/-- The statements in the body of a lowered loop. -/
theorem body (x : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, WellFoundedRelation.rel (rank a b (refined C) (.stmt t) {sc with top := false})
      (rank a b (refined C) (.stmt (.loop x c ss)) sc) := fun t ht =>
  falls ((structural ha.kept).body x c ss sc t ht) ((structural hb.kept).body x c ss sc t ht)
    ((RefinedPotential.refined_scopeBounds C).2.1 x c ss sc t ht)

/-- **The comparison of the field `checked`**, with its overflow guard. -/
theorem checked (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (mode : sc.overflow = none ∨ sc.overflow = some o) : ∀ t ∈ ss, WellFoundedRelation.rel
      (rank a b (refined C) (.stmt t) {sc with overflow := some o, top := false})
      (rank a b (refined C) (.stmt (.checked o ss)) sc) := fun t ht =>
  falls ((structural ha.kept).checked o ss sc mode t ht) ((structural hb.kept).checked o ss sc mode t ht)
    ((RefinedPotential.refined_scopeBounds C).1.checked o ss sc mode t ht)

/-- **The comparison of the field `unchecked`**, at every statement of a successful rewrite. -/
theorem unchecked (ss out : List RawStmt) (sc : ElabScope) (run : uncheckStmts ss = .ok out) :
    ∀ t ∈ out, WellFoundedRelation.rel
      (rank a b (refined C) (.stmt t) {sc with unchecked := true, top := false})
      (rank a b (refined C) (.stmt (.unchecked ss)) sc) := fun t ht =>
  falls ((structural ha.kept).unchecked ss out sc run t ht)
    ((structural hb.kept).unchecked ss out sc run t ht)
    ((RefinedPotential.refined_scopeBounds C).1.unchecked ss out sc run t ht)
end Children

/-! ## Source loops -/

section Loops
variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt} {ss : List RawStmt}

/-- **The comparison of the field `loop`**: every statement that the prepared loop is lowered to is
below the source loop, whatever the last component `q` is. -/
theorem loop (ha : ∀ f, Written f → a.call sc f = 0) (hb : FreeWrites (b.call sc))
    (q : Call → ElabScope → Nat) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss,
      WellFoundedRelation.rel (rank a b q (.stmt t) sc) (rank a b q (.stmt s) sc) := fun t ht =>
  rel_iff.mpr (.first (rel_iff.mpr (.of_le
    (Nat.le_trans (lowers_leading a.call a.head low t ht)
      (value_prepared source (PassCodings.passesKeep (count_conditions ha) sc s) prep))
    (Nat.lt_of_lt_of_le (lowers_payment b.call b.head (prepared_loop source prep) low t ht)
      (value_prepared source (PassPaymentCharges.passes_keep hb sc s) prep)))))
end Loops

/-! ## At the entry reserves -/

/-- **The rank at the entry reserves**: `leadV2` with a reserve of one at the names `K sc`, then
`sliced hoistWeights.call` with a reserve of three there, for calls and heads alike, then `q`. -/
noncomputable abbrev entryRank (K : ElabScope → String → Prop) (q : Call → ElabScope → Nat) :=
  rank (charged K 1 leadV2) (charged K 3 fun _ => sliced hoistWeights.call) q

/-- **The four comparisons at the entry reserves**, the input `StatementClosed.Nested`, with `refined C`
last: for every `K` that reads only the functions of the scope and has no name that the passes write. -/
theorem entry_core [FreshNames] (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc)
    (out : ∀ sc f, Written f → ¬ K sc f) (C : Contract) :
    StatementClosed.Nested C (entryRank K (refined C)) where
  block := block (leading_reads names) (payment_reads names) C
  unchecked := unchecked (leading_reads names) (payment_reads names) C
  checked := checked (leading_reads names) (payment_reads names) C
  loop _ _ _ sc _ := loop (leading_free (out sc)) (payment_free (out sc)) (refined C)

/-- `entry_core` applies to the names of `RaisedEntry.Raised`, which depend on the scope. -/
example [FreshNames] (C : Contract) : StatementClosed.Nested C (entryRank RaisedEntry.Raised (refined C)) :=
  entry_core (fun _ _ same => by funext f; simp only [RaisedEntry.Raised, RaisedEntry.Undeclared, same])
    (fun _ _ => RaisedEntry.raised_written) C

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCore.body' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCore.loop' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCore.entry_core' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_core

end Solidity.ElabKnotLaws.RankClosed.EntryStatementCore
