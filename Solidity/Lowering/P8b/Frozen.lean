import Solidity.Roadmap.Contracts

/-! Frozen P8b consumer interface: types and undischarged record obligations
only. A SourceSpec argument is not evidence that P8a has been delivered. -/
namespace Solidity.Lowering.P8b.Frozen
open Roadmap

/-- EXPLICIT P8a PREMISE. The concrete independent Source specification and
its admitted-profile interpretation must come from the P8a producer. -/
structure SourceInput where
  source : SourceSpec

/-- Exactly Source admission; no residual fragment/domain restriction is added. -/
abbrev Admission (A : SourceInput) (i : A.source.Input) (r : A.source.Resolved) : Prop :=
  A.source.Admitted i r

/-- REQUIRED PRODUCER OUTPUT, not an implemented or assumed instance.
The inherited obligations are exactly:
* lower: resolved + wellformed + in-profile + artifact -> intrinsic World;
* pass: actual Pass over the two existing languages;
* dom: EVERY supplied wellformed in-profile meaning belongs to pass.Dom;
* agrees: pass.run equals ofWorld of that lower result;
* cert: the full Cert, including environment soundness/surjectivity,
  need/need_ok and back, with original observations/admissibility/Forward/Guard.
-/
structure Producer (A : SourceInput) (I : IntrinsicSpec) extends Lowering A.source I

end Solidity.Lowering.P8b.Frozen
