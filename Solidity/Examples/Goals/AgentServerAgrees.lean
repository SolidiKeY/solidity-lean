import Solidity.Goals.AgentServerAgrees

/-! Check for the plan goal `agentServerAgrees`. -/

namespace Solidity.Goals.AgentServer

theorem transcript_agrees : Solidity.Goals.agentServerAgrees := by
  unfold Solidity.Goals.agentServerAgrees; decide

-- The check rejects a disagreeing status, a row missing or ambiguous on both sides, a
-- transcript without a cached answer, one without a re-check, and an empty one.
#guard !(agrees [⟨1, "main", "f()", "proved", "pending", true⟩, ⟨1, "main", "g()", "proved", "proved", false⟩])
#guard !(agrees [⟨1, "main", "f()", "missing", "missing", true⟩, ⟨1, "main", "g()", "proved", "proved", false⟩])
#guard !(agrees [⟨1, "main", "f()", "ambiguous", "ambiguous", true⟩, ⟨1, "main", "g()", "proved", "proved", false⟩])
#guard !(agrees [⟨1, "main", "f()", "proved", "proved", false⟩])
#guard !(agrees [⟨1, "main", "f()", "proved", "proved", true⟩])
#guard !(agrees [])
#guard agrees [⟨1, "main", "f()", "proved", "proved", true⟩, ⟨2, "main", "f()", "refuted", "refuted", false⟩]

end Solidity.Goals.AgentServer

namespace Solidity.Goals

/--
info: proved Solidity.Goals.agentServerAgrees ← Solidity.Goals.AgentServer.transcript_agrees plan ag6-agent-server
-/
#guard_msgs in
#roadmap_goal agentServerAgrees

end Solidity.Goals
