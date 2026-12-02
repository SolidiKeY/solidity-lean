import Solidity.Correctness.IntrinsicSession.Storage.Session

/-! The concrete intrinsic session semantics satisfies the registered goal. -/
namespace Solidity.Semantics.IntrinsicSession

/-- The existing session specification and view satisfy the session laws. -/
theorem session_semantics_correct : Solidity.Goals.intrinsicSessionSemantics := by
  intro F
  exact ⟨spec F, view F, storage_session_laws F⟩

end Solidity.Semantics.IntrinsicSession
