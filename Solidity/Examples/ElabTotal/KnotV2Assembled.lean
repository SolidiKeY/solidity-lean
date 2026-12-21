import Solidity.Correctness.Lowering.Sim.Match.CompositionV2
import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.StmtCongruence

/-! Controls for the measured assembled induction, at the landed candidate
measure `ElabV2.rank C` (`rankV3` is not yet a definition on master). -/

namespace Solidity.Examples.ElabTotal.KnotV2Assembled

open Solidity.Goals (ElabSat)
open Solidity.Correctness.Lowering.Sim.CompositionV2
open Solidity.Correctness.Elab.KnotV2Assembled

variable [FreshNames] (C : Contract)

/-- The bridge holds definitionally at `rank C`. -/
example : elabRecV2 (ElabV2.rank C) C () =
    assembled C (hoistV2 (ElabV2.rank C) C) (elabStmtPV2 (ElabV2.rank C) C)
      (@elabCallRetV2 _ _ _ _ (ElabV2.rank C) C) := elabRecV2_eq_assembled _ C

/-- The block field of the measured record is the measured block, at `rank C`. -/
example : (elabRecV2 (ElabV2.rank C) C ()).elabStmtsP = elabStmtsPV2 (ElabV2.rank C) C :=
  (elabRecV2_fields _ C).2.2.2.2.2.2.2.1

/-- **Non-trivial predicates**: the simulation predicates of `CompositionV2`
(`captureQ`, `stmtQ`, `callQ`, any interpretation `I`). The knot's step
`KnotStep` and the closed arm at `#sliceDecode` tuples give the measured
generators at `rank C`, with no stability premise. -/
theorem genSeg_rank (I : Interp) (step : KnotStep C I)
    (slices : ∀ h p c, ElabSat (captureQ C I) h → ElabSat (stmtQ C I) p →
      CallSat C (callQ C I) c → ∀ s, ElabAgree.slicedDecode? s ≠ none → ∀ sc st b st',
        Goals.ElabRan (elabStmtPClosedWith C (assembled C h p c) s) sc st b st' →
          stmtQ C I s sc st b st') :
    GenSeg C I (hoistV2 (ElabV2.rank C) C) (elabStmtPV2 (ElabV2.rank C) C)
      (@elabCallRetV2 _ _ _ _ (ElabV2.rank C) C) :=
  measured_of_assembled (ElabV2.rank C)
    (fun h p c sh sp sc => step h p c ⟨sh, sp, sc⟩) slices

/-- The closed-arm induction needs no slice hypothesis: a step over the knot's
own arms gives the measured generators at `rank C`. -/
example (I : Interp)
    (step : ∀ h p c, GenSeg C I h p c →
      ElabSat (captureQ C I) (hoistWith C (assembled C h p c)) ∧
      ElabSat (stmtQ C I) (elabStmtPClosedWith C (assembled C h p c)) ∧
      CallSat C (callQ C I) (callRetArm C (assembled C h p c))) :
    GenSeg C I (hoistV2 (ElabV2.rank C) C) (elabStmtPV2 (ElabV2.rank C) C)
      (@elabCallRetV2 _ _ _ _ (ElabV2.rank C) C) :=
  measured_of_closed (ElabV2.rank C)
    (fun h p c sh sp sc => (step h p c ⟨sh, sp, sc⟩).1)
    (fun h p c sh sp sc => (step h p c ⟨sh, sp, sc⟩).2.1)
    (fun h p c sh sp sc => (step h p c ⟨sh, sp, sc⟩).2.2)

/-- Away from `#sliceDecode`, the closed statement arm inherits `stmtQ` from
the step of `AssembledInduction` (here a plain `if`). -/
example (I : Interp) (step : KnotStep C I) (h p c) (g : GenSeg C I h p c)
    (cond : RawExpr) (t e : List RawStmt) (sc st b st')
    (ran : Goals.ElabRan (elabStmtPClosedWith C (assembled C h p c) (.ite cond t e)) sc st b st') :
    stmtQ C I (.ite cond t e) sc st b st' :=
  closed_of_assembled (fun h p c sh sp sc => (step h p c ⟨sh, sp, sc⟩).2.1)
    h p c g.1 g.2.1 g.2.2 _ rfl sc st b st' ran

/-- info: 'Solidity.Correctness.Elab.KnotV2Assembled.measured_of_assembled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measured_of_assembled

/-- info: 'Solidity.Examples.ElabTotal.KnotV2Assembled.genSeg_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms genSeg_rank

end Solidity.Examples.ElabTotal.KnotV2Assembled
