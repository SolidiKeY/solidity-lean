import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValuePaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueRemainingPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallLift

/-!
# The declared call-value route at the nested rank

`callValueBounds` assembles all seven `CallValueClauses`. Five sites transfer the
landed raw payment bounds to reserved payment. The other two take reserved bounds
directly: raw payment can rise at `captured` and `memoryChain` (see
`DeclaredCallValueRemainingPaymentCharges.Landed.raised`).

`declaredCallValue` gives the guarded cut agreement for every `FreshNames`,
conditional on the comparisons in `ParentBounds` for each declared parent.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueAssembly
open Semantics ElabV2 CallArm
open StatementLexLift NestedCallLift
open LoopPayment (payment)
open RankPotential (potential)
open DeclaredCallValuePaymentCharges (Sites payment_le)
open DeclaredCallValueRemainingPaymentCharges
  (parent CapturedStays MemoryChainStays captured_field memoryChain_field)

variable [FreshNames] {C : Contract} {leading reserved trailing : Call → ElabScope → Nat}
  {sc : ElabScope} {h : RawExpr} {rest : List RawExpr} {res : Option (Var × PrimTy)}
  {w : Nat} {rn sf : Bool}

/-- The comparisons for each of the seven sites of one declared parent. The
trailing comparison can reuse the landed strict drop when trailing is instantiated
with `potential C`. -/
structure ParentBounds (C : Contract) (leading reserved trailing : Call → ElabScope → Nat)
    (sc : ElabScope) (h : RawExpr) (rest : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (rn sf : Bool) : Prop where
  leading_le : CallValueClauses C sc h rest res w rn fun i =>
    leading i sc ≤ leading (parent h rest res w rn sf) sc
  transfer : Sites h rest res w rn fun i =>
    payment i sc ≤ payment (parent h rest res w rn sf) sc →
      reserved i sc ≤ reserved (parent h rest res w rn sf) sc
  captured : CapturedStays reserved sc h rest res w rn sf
  memoryChain : res = none → MemoryChainStays C reserved sc h rest w rn sf
  trailing_lt : CallValueClauses C sc h rest res w rn fun i =>
    leading i sc = leading (parent h rest res w rn sf) sc →
    reserved i sc = reserved (parent h rest res w rn sf) sc →
    potential C i sc < potential C (parent h rest res w rn sf) sc →
      trailing i sc < trailing (parent h rest res w rn sf) sc

/-- All seven inequalities at the nested rank. The landed bounds supply the raw
payment comparisons and the potential drops, including `DeclaredCallValue.named_lt`
and `DeclaredCallValue.captured_lt` under the declared-name guard. -/
theorem callValueBounds (declared : sc.funs.all (·.1 != callValueName) = false)
    (bounds : ParentBounds C leading reserved trailing sc h rest res w rn sf) :
    CallValueBounds C (pair (pair leading reserved) trailing) sc h rest res w rn
      (pair (pair leading reserved) trailing (parent h rest res w rn sf) sc) := by
  let p := parent h rest res w rn sf
  have raw := payment_le sc h rest res w rn sf
  have middle : CallValueClauses C sc h rest res w rn (fun i => reserved i sc ≤ reserved p sc) := {
    named := fun g e => bounds.transfer.named g e (raw.named g e)
    callee := fun ty y => bounds.transfer.callee ty y (raw.callee ty y)
    captured := fun k => Nat.le_of_lt_succ (captured_field.mp bounds.captured k)
    member := fun r r' g s e hr hs =>
      bounds.transfer.member r r' g s e hr hs (raw.member r r' g s e hr hs)
    capture := fun e s hs => bounds.transfer.capture e s hs (raw.capture e s hs)
    destination := fun e T y => bounds.transfer.destination e T y (raw.destination e T y)
    memoryChain := by
      intro e tag dst as cands fail ht names len short scope hf
      subst res
      exact Nat.le_of_lt_succ
        (memoryChain_field.mp (bounds.memoryChain rfl) tag dst as cands fail ht names len short scope hf) }
  have landed := callValueBounds_iff_clauses.mp
    (DeclaredCallValue.callValueBounds C h rest res w rn sf sc declared)
  have last : CallValueClauses C sc h rest res w rn fun i =>
      leading i sc = leading p sc → reserved i sc = reserved p sc → trailing i sc < trailing p sc :=
    bounds.trailing_lt.map₂ (fun _ low drop hc hr => low hc hr drop) landed
  apply callValueBounds_iff.mpr
  exact (bounds.leading_le.map₂ (fun _ => And.intro) middle).map₂ (fun _ ⟨hc, hr⟩ low => by
    rcases Nat.le_iff_lt_or_eq.mp hc with hc | hc
    · exact .first (rel_iff.mpr (.first hc))
    rcases Nat.le_iff_lt_or_eq.mp hr with hr | hr
    · exact .first (rel_iff.mpr (.inr ⟨hc, hr⟩))
    exact .inr ⟨Prod.ext hc hr, low hc hr⟩) last

/-- The guarded declared-name route at the nested lexicographic rank. -/
theorem declaredCallValue
    (bounds : ∀ h rest res w rn sf sc, sc.funs.all (·.1 != callValueName) = false →
      ParentBounds C leading reserved trailing sc h rest res w rn sf) :
    RankCompose.DeclaredCallValue C (pair (pair leading reserved) trailing) :=
  declaredCallValue_of_bounds C fun h rest res w rn sf sc declared =>
    callValueBounds declared (bounds h rest res w rn sf sc declared)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueAssembly.declaredCallValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredCallValue

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueAssembly
