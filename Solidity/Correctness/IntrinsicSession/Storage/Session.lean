import Solidity.Correctness.IntrinsicSession.Laws.Structure
import Solidity.Correctness.IntrinsicSession.Laws.Boundary
import Solidity.Correctness.IntrinsicSession.Laws.Frames

/-! Reuse every unchanged session law for storage accounting. -/
namespace Solidity.Semantics.IntrinsicSession

/-- The existing session laws, assembled without strengthening their premises. -/
theorem storage_session_laws (F : Solidity.Roadmap.Fixed) :
    Solidity.Goals.IntrinsicSession.Laws F (spec F) (view F) where
  fixed := Laws.fixed F
  precompiles := Laws.precompiles F
  this := Laws.this F
  directed := Laws.directed F
  worlds_consistent := Laws.worlds_consistent F
  hashed_consistent := Laws.hashed_consistent F
  slotHashed_sub := Laws.slotHashed_sub F
  final_last := Laws.final_last F
  answered := Laws.answered F
  typed_resume := Laws.typed_resume F
  initial_code := Laws.initial_code F
  worlds_code := Laws.worlds_code F
  listed_resumes := Laws.listed_resumes F
  stored_hashed := Laws.stored_hashed F
  starts := Laws.starts F
  boundary_observed := Laws.boundary_observed F
  boundary_code := Laws.boundary_code F
  listed_boundary := Laws.listed_boundary F
  idle := Laws.idle F
  dropped := Laws.dropped F
  credited := Laws.credited F
  transacts := Laws.transacts F
  resumes := Laws.resumes F
  deploys := Laws.deploys F

end Solidity.Semantics.IntrinsicSession
