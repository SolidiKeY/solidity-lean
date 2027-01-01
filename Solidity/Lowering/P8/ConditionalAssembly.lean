import Solidity.Lowering.P8.CheckedFrontendAdmission
import Solidity.Lowering.P8.ProducerAssembly

/-! H12 conditional producer assembly: the missing semantic facts are explicit
arguments. No SourceSpec, resource implementation or actual-source adequacy is
supplied, so this does not inhabit the frozen producer over Nat. -/
namespace Solidity.Lowering.P8.ConditionalAssembly
open Solidity.Roadmap P8a

/-- Semantic facts still owed by the approved Source model. None is inferred
from finite controls, metadata closure or uniqueness of admitted resolutions. -/
structure ModelFacts (S : Spec) where
  unambiguous : S.Unambiguous
  approved : S.Approved
  allPipelines : S.AllPipelines
  nonVacuous : S.NonVacuous

variable {S : Spec} {reference : OperationalReference}
  {origins : SourceOrigins S} {roots : RootModel S}

/-- Derive the existing admission half from its real missing facts. Admission
and agreement are implemented, not added as separate pending hypotheses. -/
def admissionHalf (checked : CheckedFrontend S) (extraction : Extractor roots)
    (facts : ModelFacts S) : ProducerAssembly.AdmissionHalf S roots where
  extraction := extraction
  checkedFrontend := checked
  admission := CheckedFrontendAdmission.admission checked
  frontend_agrees := CheckedFrontendAdmission.frontend_agrees checked
  unambiguous := facts.unambiguous
  approved := facts.approved
  allPipelines := facts.allPipelines
  nonVacuous := facts.nonVacuous

def producer (checked : CheckedFrontend S) (extraction : Extractor roots)
    (facts : ModelFacts S) (failures : FailureProjection S)
    (realization : SourceRealization reference origins failures) :
    P8a.Producer S reference origins roots :=
  ProducerAssembly.assemble S reference origins roots failures realization
    (admissionHalf checked extraction facts)

theorem accepted_iff (checked : CheckedFrontend S) (extraction : Extractor roots)
    (facts : ModelFacts S) (failures : FailureProjection S)
    (realization : SourceRealization reference origins failures) (i : S.Input) (r : S.Resolved) :
    (producer checked extraction facts failures realization).admission.frontend i = some r ↔
      S.Admitted i r := CheckedFrontendAdmission.frontend_iff checked i r

theorem accepts_checked (checked : CheckedFrontend S) (extraction : Extractor roots)
    (facts : ModelFacts S) (failures : FailureProjection S)
    (realization : SourceRealization reference origins failures) (i : S.Input)
    (r : S.Resolved) (cert : checked.Cert) (produced : checked.produce i = some (r,cert)) :
    (producer checked extraction facts failures realization).admission.frontend i = some r := by
  change (checked.produce i).map Prod.fst = some r
  rw [produced]
  rfl

/-- info: 'Solidity.Lowering.P8.ConditionalAssembly.admissionHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms admissionHalf
/-- info: 'Solidity.Lowering.P8.ConditionalAssembly.producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms producer
/-- info: 'Solidity.Lowering.P8.ConditionalAssembly.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms accepted_iff
/-- info: 'Solidity.Lowering.P8.ConditionalAssembly.accepts_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms accepts_checked
end Solidity.Lowering.P8.ConditionalAssembly
