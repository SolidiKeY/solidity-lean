import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowPass
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.BytesCall
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract}

/-- The four passes of an expression, the conversion of the prepared value among them. -/
theorem prepared_pass [FreshNames] {funs : List (Name × FunDecl)} {Γ Γ' Γ'' : ECtx} {unc : Bool} {n : Option Nat}
    {e e1 e2 e3 e4 e5 : RawExpr} (order : e.orderNamed funs = .ok e1) (fn : fnPure C Γ e1 = .ok e2)
    (bytes : bytesPure C Γ' e2 = .ok e3) (conv : toBytesAt? C Γ' n e2 e3 = .ok e4)
    (narrow : narrowPure C unc Γ'' e4 = .ok e5) : Pass C 35 e e5 := by
  have a := (orderNamed_pass C funs e e1 order).trans (fnPure_pass C Γ e1 e2 fn)
  have b := toBytesAt_near (bytesPure_pass C Γ' e2 e3 bytes) conv
  have c := narrowPure_pass C unc Γ'' e4 e5 narrow
  have d : Pass C 5 e2 e4 := by
    refine .of (Nat.le_trans b.1 (Nat.le_refl _)) fun N low => ?_
    have := b.2 N low
    have := (b.at low).1
    have := layer_facts C N e4
    have pos : nest e2 = N → 0 < layer C N e2 := layer_pos
    by_cases h : nest e2 = N
    · have := pos h; omega
    · omega
  exact ((a.trans d).trans c).mono (by decide)
#print axioms prepared_pass
#print axioms bytesPure_pass
end Solidity.ElabKnotLaws.RankPotential
