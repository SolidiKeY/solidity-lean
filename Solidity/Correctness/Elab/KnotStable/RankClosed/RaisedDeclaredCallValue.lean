import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# The declared call-value route at the raised rank

`declaredCallValue` proves `RankCompose.DeclaredCallValue` at
`pair (pair (value A) (value B)) (refined C)` for all leading and payment schemes `A` and `B` that
meet `DispatchReserve.Pays` at `#callValue` in every scope that declares this name. `raised` is the
instance at the raised leading count and payment, for every set `K` of names and every
`FreshNames`.

The two schemes do not rise at any of the seven sites of `CallArm.CallValueBounds`
(`DispatchReserve.callValue_stays`, used by `pair_callValue`). `refined C` drops at each of them
(`refined_bounds`): `DeclaredCallValue.callValueBounds` gives the drop of `potential C` under the
declared-name guard, and `RefinedPotential.transfer` carries it over, as a `.callRet` is not
`Exceptional`.

This is one hypothesis on the way to `Solidity.Goals.elabKernelTotal`, which is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedDeclaredCallValue
open Semantics ElabV2 ElabV3 CallArm
open StatementLexLift (pair)
open NestedCallLift (callValueBounds_iff_clauses)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open FreshCallValue (refined)
open DispatchReserve (Scheme Pays value)

variable [FreshNames] {C : Contract} {A B : ElabScope → Scheme} {sc : ElabScope}

/-- **The seven trailing comparisons**: `refined C` drops at every site of a declared
`#callValue(h, rest…)`. -/
theorem refined_bounds (declared : sc.funs.all (·.1 != callValueName) = false) (h : RawExpr)
    (rest : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) :
    CallValueBounds C (refined C) sc h rest res w rn
      (refined C (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  callValueBounds_iff_clauses.mpr <| .mono
    (fun _ => RefinedPotential.transfer fun ⟨_, _, e⟩ => by simp at e)
    (callValueBounds_iff_clauses.mp
      (DeclaredCallValue.callValueBounds C h rest res w rn sf sc declared))

/-- **The declared route at any two schemes that pay at `#callValue`**, asked only in the scopes that
declare the name. -/
theorem declaredCallValue
    (leading : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (A sc) sc callValueName)
    (payment : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (B sc) sc callValueName) :
    RankCompose.DeclaredCallValue C (pair (pair (value A) (value B)) (refined C)) :=
  declaredCallValue_of_bounds C fun h rest res w rn sf sc declared =>
    DispatchReserve.pair_callValue (leading sc declared) (payment sc declared)
      (refined_bounds declared h rest res w rn sf)

/-- **The declared route at the raised rank**, for every contract and every set `K` of names. -/
theorem raised (C : Contract) (K : String → Prop) :
    RankCompose.DeclaredCallValue C
      (pair (pair (value (DispatchReserve.raised K 1 LeadingCount.lead .leading))
        (value (DispatchReserve.raised K 3 (fun _ => sliced hoistWeights.call) .payment)))
        (refined C)) :=
  declaredCallValue (fun sc _ => (DispatchReserve.final_pays sc _).2.1)
    fun sc _ => (DispatchReserve.final_pays sc _).2.2

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedDeclaredCallValue.raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised

end Solidity.ElabKnotLaws.RankClosed.RaisedDeclaredCallValue
