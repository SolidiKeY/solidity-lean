import Solidity.Goals.AgentServerAgrees

/-! Non-vacuity of the goal `agentServerAgrees`.

The committed transcript is non-empty, it has accepted and refused requests, and
changing one server answer in it makes `agrees` false.

A request is one `verify` call, or one candidate of a `batch` call. It is accepted
when the server answers `"proved"` for each of its functions and refused otherwise:
the refusals here are two `"refuted"` answers and one `"pending"` answer. A
transcript has no row for a protocol error, since the recorder stops at one, so
nothing here is about those. -/

namespace Solidity.Examples.NonVacuity.AgentServer

open Solidity.Goals.AgentServer

/-- The rows of the request `(call, candidate)`. -/
def requestRows (rows : List Row) (request : Nat × String) : List Row :=
  rows.filter fun r => r.call == request.1 && r.candidate == request.2

/-- The requests of a transcript, each once. -/
def requests (rows : List Row) : List (Nat × String) :=
  (rows.map fun r => (r.call, r.candidate)).eraseDups

/-- The server answers `"proved"` for every function of the request. -/
def accepted (rows : List Row) (request : Nat × String) : Bool :=
  (requestRows rows request).all (·.server == "proved")

theorem transcript_nonempty : transcript ≠ [] := by decide

theorem accepted_requests :
    (requests transcript).filter (accepted transcript) =
      [(1, "main"), (2, "main"), (4, "main"), (5, "inv3"), (5, "inc-frame"), (8, "main"),
        (9, "main")] := by
  decide +kernel

theorem refused_requests :
    (requests transcript).filter (!accepted transcript ·) =
      [(3, "main"), (5, "inv2"), (5, "pick-b")] := by
  decide +kernel

/-- The rows that make those three requests refused. -/
theorem refused_rows :
    transcript.filter (·.server != "proved") =
      [⟨3, "main", "set(uint)", "refuted", "refuted", false⟩,
        ⟨5, "inv2", "countUp()", "pending", "pending", false⟩,
        ⟨5, "pick-b", "pick(uint,uint)", "refuted", "refuted", false⟩] := by
  decide +kernel

/-- `rows` with the server's answer in row `i` replaced by `answer`. -/
def changeAnswer (rows : List Row) (i : Nat) (answer : String) : List Row :=
  rows.modify i fun r => { r with server := answer }

/-- Any answer other than the one-shot status, in any row, makes `agrees` false. -/
theorem agrees_changeAnswer {rows : List Row} {i : Nat} {answer : String} (h : i < rows.length)
    (changed : answer ≠ rows[i].oneShot) : agrees (changeAnswer rows i answer) = false := by
  have mem : { rows[i] with server := answer } ∈ changeAnswer rows i answer :=
    List.mem_iff_getElem.2 ⟨i, by simpa [changeAnswer] using h, by simp [changeAnswer]⟩
  cases ok : agrees (changeAnswer rows i answer) with
  | false => rfl
  | true =>
    simp only [agrees, Bool.and_eq_true, List.all_eq_true] at ok
    exact absurd (by simpa using (ok.1.1.2 _ mem).1.1) changed

/-- The committed transcript with the refuted `set(uint)` of call 3 answered `"proved"`. -/
def falseAccept : List Row := changeAnswer transcript 11 "proved"

/-- `falseAccept` differs from the transcript in the server's answer of that row only. -/
theorem falseAccept_eq :
    falseAccept = transcript.take 11 ++
      ⟨3, "main", "set(uint)", "proved", "refuted", false⟩ :: transcript.drop 12 ∧
    transcript[11]? = some ⟨3, "main", "set(uint)", "refuted", "refuted", false⟩ := by
  decide +kernel

theorem falseAccept_disagrees : agrees falseAccept = false :=
  agrees_changeAnswer (by decide) (by decide)

/-- The goal's check accepts the transcript and rejects its one-answer change. -/
theorem agentServerAgrees_nonvacuous :
    transcript ≠ [] ∧
    (∃ request ∈ requests transcript, accepted transcript request = true) ∧
    (∃ request ∈ requests transcript, accepted transcript request = false) ∧
    agrees transcript = true ∧ agrees falseAccept = false :=
  ⟨transcript_nonempty, ⟨(1, "main"), by decide +kernel⟩, ⟨(3, "main"), by decide +kernel⟩,
    by decide +kernel, falseAccept_disagrees⟩

/-- info: 'Solidity.Examples.NonVacuity.AgentServer.accepted_requests' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_requests

/-- info: 'Solidity.Examples.NonVacuity.AgentServer.refused_requests' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms refused_requests

/-- info: 'Solidity.Examples.NonVacuity.AgentServer.refused_rows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms refused_rows

/-- info: 'Solidity.Examples.NonVacuity.AgentServer.falseAccept_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms falseAccept_eq

/-- info: 'Solidity.Examples.NonVacuity.AgentServer.agrees_changeAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agrees_changeAnswer

/-- info: 'Solidity.Examples.NonVacuity.AgentServer.agentServerAgrees_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agentServerAgrees_nonvacuous

end Solidity.Examples.NonVacuity.AgentServer
