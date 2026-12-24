import Solidity.Site.Playground.GoalProof.Transport.Formula
import Solidity.Site.Playground.RetryAgree

/-! # Obligations of contracts that differ in their functions

Toward `RetryAgreeProof.ObligationsAgree`, the open premise of
`Goals.playground` (plan step `pg2-contract-transport`); neither is proved here.

`RetryAgreeProof` compares a formula over a contract with one over the same
contract whose one function has its loops unrolled. `Transport/Map.lean` carries
programs and formulas from `C` to `withFuns C fs`, dropping loop annotations;
`Transport/Program.lean` proves the runs commute (`prog_run`, `stmt_run`),
`Transport/Callback.lean` the runs with callbacks (`prog_exec`), and
`Transport/Formula.lean` that `Holds` agrees (`holds_fml`).

Here: `holds_of_transported`, what that gives for the two formulas of
`ObligationsAgree` when both carry over to one formula (a premise: the
elaborator is not analysed), and `obligationsAgree_of_cases`: the open premise
follows from its plain and its specified case. -/

namespace Solidity.Site.Playground.GoalProof

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared
open Solidity.Site.Playground.RetryAgreeProof

/-- The two formulas agree if both carry over to one formula of a third contract
that differs in its functions: what annotations either has does not matter. -/
theorem holds_of_transported {base : Contract} {fs fs' : List (Name × FunDecl)}
    {φ : Fml (withFuns base fs) []} {φ' : Fml (withFuns base fs') []}
    (h : Transport.fml (C := withFuns base fs') [] φ' =
      Transport.fml (C := withFuns base fs) [] φ) : Holds φ' ↔ Holds φ :=
  (Transport.holds_fml [] φ').symm.trans
    ((iff_of_eq (congrArg Holds h)).trans (Transport.holds_fml [] φ))

/-- `ObligationsAgree` for the plain obligation: no specification asked for and
no contract invariant (`Shared.assertionObligation`). -/
def PlainAgree : Prop :=
  ∀ (source member : Json) (base : Contract) (x name : String) (d : FunDecl) (box : Bool)
    (φ : Fml (withFuns base [(name, d)]) [])
    (φ' : Fml (withFuns base [(name, { d with body := unrollLoops d.body })]) []),
    base.inv.isEmpty = true →
    contract executableReader source = .ok base →
    function executableReader member source.compress = .ok (x, d) →
    build (withFuns base [(name, d)]) name false box = .ok φ →
    build (withFuns base [(name, { d with body := unrollLoops d.body })]) name false box
      = .ok φ' →
    (Holds φ' ↔ Holds φ)

/-- `ObligationsAgree` for the specified obligation (`specObligation`). -/
def SpecifiedAgree : Prop :=
  ∀ (source member : Json) (base : Contract) (x name : String) (d : FunDecl) (box : Bool)
    (φ : Fml (withFuns base [(name, d)]) [])
    (φ' : Fml (withFuns base [(name, { d with body := unrollLoops d.body })]) []),
    contract executableReader source = .ok base →
    function executableReader member source.compress = .ok (x, d) →
    build (withFuns base [(name, d)]) name true box = .ok φ →
    build (withFuns base [(name, { d with body := unrollLoops d.body })]) name true box
      = .ok φ' →
    (Holds φ' ↔ Holds φ)

/-- Under a contract invariant every obligation is the specified one. -/
theorem build_of_inv {base : Contract} (h : base.inv.isEmpty = false) (fs : List (Name × FunDecl))
    (name : String) (box : Bool) :
    build (withFuns base fs) name false box = build (withFuns base fs) name true box := by
  show (if false = true then _ else if base.inv.isEmpty = true then _ else _) = _
  rw [h]
  rfl

/-- **`ObligationsAgree` is its plain case and its specified case.** -/
theorem obligationsAgree_iff : ObligationsAgree ↔ PlainAgree ∧ SpecifiedAgree := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hP, hS⟩ => ?_⟩
  · exact fun s m base x n d box φ φ' _ hb hf hφ hφ' => h s m base x n d false box φ φ' hb hf hφ hφ'
  · exact fun s m base x n d box φ φ' hb hf hφ hφ' => h s m base x n d true box φ φ' hb hf hφ hφ'
  · intro s m base x n d specified box φ φ' hb hf hφ hφ'
    cases specified with
    | true => exact hS s m base x n d box φ φ' hb hf hφ hφ'
    | false =>
      cases hi : base.inv.isEmpty with
      | true => exact hP s m base x n d box φ φ' hi hb hf hφ hφ'
      | false =>
        exact hS s m base x n d box φ φ' hb hf ((build_of_inv hi _ n box).symm.trans hφ)
          ((build_of_inv hi _ n box).symm.trans hφ')

theorem obligationsAgree_of_cases (hP : PlainAgree) (hS : SpecifiedAgree) : ObligationsAgree :=
  obligationsAgree_iff.2 ⟨hP, hS⟩

end Solidity.Site.Playground.GoalProof
