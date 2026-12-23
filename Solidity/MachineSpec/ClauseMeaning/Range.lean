import Solidity.MachineSpec.ClauseMeaning

/-!
# A list of states that says less than its members

`sat_isIn` asks that the clause compiles. The premise is needed: a state past
the `uint` range has no numeral, so a list naming it is no formula, though the
world is in another state of the list. No Solidity enum is that long.
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

private def Huge : Contract where
  vars := [("state", .prim .uint)]
  enums := [("E", List.replicate (2 ^ 256) "A" ++ ["B"])]
  widths := [("state#enum", 8)]

private def huge : Machine where
  var := "state"
  enum := "E"
  external := []
  initial := ["A", "B"]

private theorem huge_states : huge.states Huge = List.replicate (2 ^ 256) "A" ++ ["B"] := rfl

private theorem mem_huge {S : Name} : S ∈ huge.states Huge ↔ S ∈ ["A", "B"] := by
  rw [huge_states]
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h => h.imp_left (·.2), fun h => h.imp_left fun h => ⟨by omega, h⟩⟩

private theorem huge_accepted : huge.Accepted Huge where
  enumVar := ⟨rfl, rfl, rfl, List.not_mem_nil⟩
  known := fun p hp => mem_huge.2 (by
    simp only [Machine.mentions, huge, List.map_cons, List.map_nil, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [List.mem_cons, true_or, or_true])
  callable := fun _ h => (nomatch h)
  reached := fun _ hS => .inl (mem_huge.1 hS)
  declared := fun _ h => (nomatch h)
  visible := fun _ h => (nomatch h)
  free := ⟨rfl, by decide⟩

private theorem number_A : huge.number Huge "A" = 0 := by
  rw [Machine.number, huge_states, show 2 ^ 256 = (2 ^ 256 - 1) + 1 by omega,
    List.replicate_succ, List.cons_append, List.findIdx_cons]
  rfl

private theorem number_B : huge.number Huge "B" = 2 ^ 256 := by
  rw [Machine.number, huge_states, List.findIdx_append, List.findIdx_eq_length_of_false,
    List.length_replicate]
  · simp
  · intro x hx
    rw [(List.mem_replicate.1 hx).2]
    rfl

/-- **Without the premise `sat_isIn` is false**: an accepted machine, a list of
its states and a world in one of them, where the list does not hold. -/
theorem sat_isIn_needs_compiles : ∃ (C : Contract) (m : Machine) (s : World C) (Ss : List Name),
    m.Accepted C ∧ (∀ S ∈ Ss, S ∈ m.states C) ∧ (∃ S ∈ Ss, m.At s S) ∧
      ¬ Sat s (m.isIn m.here Ss) := by
  refine ⟨Huge, huge, World.ofState (State.init Huge), ["A", "B"], huge_accepted,
    fun S h => mem_huge.2 h, ⟨"A", .head _, ?_⟩, ?_⟩
  · refine (Machine.at_ofState huge_accepted).2 ⟨mem_huge.2 (.head _), rfl, ?_⟩
    rw [number_A]
    rfl
  · rintro ⟨ψ, hc, _⟩
    have := (Machine.isIn_compiles_iff huge_accepted fun S h => mem_huge.2 h).1 ⟨ψ, hc⟩ "B"
      (.tail _ (.head _))
    rw [number_B] at this
    omega

/-- info: 'Solidity.MachineSpec.sat_isIn_needs_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sat_isIn_needs_compiles

end Solidity.MachineSpec
