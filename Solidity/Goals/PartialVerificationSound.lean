import Solidity.Tools.Goal
import Solidity.Frontend.SolcJson.Havoc

/-! Partial verification (agent usability 5/6), its semantics only: a body with
an inline `assembly` block or an external call to an undeclared contract read
as a havoc of everything the construct may write (`Solidity.Frontend.Havoc`;
no import mode prints such a body yet). The abstraction over-approximates: every run of
the contract, whatever the abstracted construct really does within its
footprint, is a run of the abstracted program, so a row proved on the
abstraction holds of the contract. Proved against the typed run
(`Prog.runR`, `TRun.seq`/`ite`/`block`); `Semantics/Run.lean` is unchanged. -/

namespace Solidity.Goals

open Solidity Solidity.Frontend.Havoc

/-- The abstraction over-approximates the contract, is exact without holes,
contains the callback option's resumptions, and the Lean policy refuses a
body whose holes use a denied kind (the CLI's `--deny havoc=…` is not built). -/
@[goal Solidity.Frontend.Havoc.partialVerificationSound_proof "ag5-partial-verification"]
def partialVerificationSound : Prop :=
  -- Every run of the contract, each hole read by whatever the construct really
  -- does within its footprint, is a run of the abstraction …
  (∀ (C : Contract) (I : Interp C), I.Conforms →
    ∀ (Γ Γ' : Ctx) (p : HProg C Γ Γ') (σ : State C Γ) (r : TRes (Out C σ.H Γ')),
      p.Runs I σ r → p.Runs havoc σ r) ∧
  -- … so a row proved on the abstraction (a property of each of its outcomes)
  -- holds of the contract's typed run, the holes filled by any conforming steps.
  (∀ (C : Contract) (f : Filler C), f.Conforms →
    ∀ (Γ Γ' : Ctx) (p : HProg C Γ Γ') (σ : State C Γ) (Q : TRes (Out C σ.H Γ') → Prop),
      (∀ r, p.Runs havoc σ r → Q r) → Q (p.fill f σ)) ∧
  -- Without holes, the abstraction is the typed run, exactly.
  (∀ (C : Contract) (Γ Γ' : Ctx) (P : Prog C Γ Γ') (σ : State C Γ) (r : TRes (Out C σ.H Γ')),
    (HProg.prog P).Runs havoc σ r ↔ r = P.runR σ) ∧
  -- An external call's havoc holds every resumption of the callback option.
  (∀ (C : Contract) (Γ : Ctx) (memory : Bool) (xs : List ((t : LTy) × Idx Γ t))
    (σ : State C Γ) (st : Storage C) (nt : Ledger) (sb : PrimTy.uint.Denote),
    (Footprint.call memory xs).Leaves σ ⟨σ.havoc st nt sb, List.prefix_refl _⟩) ∧
  -- Denying a kind a row's abstraction used refuses the row.
  (∀ (C : Contract) (Γ Γ' : Ctx) (p : HProg C Γ Γ') (k : HavocKind),
    k ∈ p.kinds → HavocKind.allows [k] p.kinds = false)

end Solidity.Goals
