import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History

/-! Typed invocation entry and the corresponding explicit frame exit. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ Δ : Source.RCtx}

/-- Install the reached call's typed locals and save the actual caller frame.
The new invocation starts with its own empty capture context. -/
def StateCore.enterInvocation (s : StateCore E Γ) (values : SLocals E.layout Δ) :
    StateCore E Δ :=
  { s with
    active := ⟨s.nextInvocation, values, .empty⟩
    suspended := ⟨Γ, s.active⟩ :: s.suspended
    nextInvocation := s.nextInvocation + 1 }

/-- Restore the actual saved caller at an explicit exit. Selection of this
exit and heap, journal, and resource cleanup belong to the call rule. -/
def StateCore.leaveInvocation (s : StateCore E Γ) : Option (Σ outer, StateCore E outer) :=
  match s.suspended with
  | [] => none
  | ⟨outer, frame⟩ :: rest => some ⟨outer, { s with active := frame, suspended := rest }⟩

def StateCore.invocationIds (s : StateCore E Γ) : List Nat :=
  s.active.invocation :: s.suspended.map (fun entry => entry.2.invocation)

/-- From the active invocation toward the oldest suspended caller, identifiers
strictly decrease and all are below the next available identifier. -/
def StateCore.invocationsWellFormed (s : StateCore E Γ) : Prop :=
  s.invocationIds.Pairwise (fun child parent => parent < child) ∧
    ∀ id ∈ s.invocationIds, id < s.nextInvocation

theorem StateCore.invocationsWellFormed_ofSource (locals : Source.Locals E.layout Γ)
    (source : Source.St E) :
    (StateCore.ofSource locals source).invocationsWellFormed := by
  simp [StateCore.invocationsWellFormed, StateCore.invocationIds, StateCore.ofSource,
    LocalFrame.ofLocals]

theorem StateCore.enterInvocation_wellFormed (s : StateCore E Γ) (values : SLocals E.layout Δ)
    (h : s.invocationsWellFormed) : (s.enterInvocation values).invocationsWellFormed := by
  change (s.nextInvocation :: s.invocationIds).Pairwise (fun child parent => parent < child) ∧
    ∀ id ∈ s.nextInvocation :: s.invocationIds, id < s.nextInvocation + 1
  refine ⟨List.pairwise_cons.mpr ⟨h.2, h.1⟩, ?_⟩
  intro id member
  rcases List.mem_cons.mp member with rfl | old
  · exact Nat.lt_succ_self _
  · exact Nat.lt_trans (h.2 id old) (Nat.lt_succ_self _)

theorem StateCore.enterInvocation_fresh (s : StateCore E Γ) (values : SLocals E.layout Δ)
    (h : s.invocationsWellFormed) (id : Nat) (old : id ∈ s.invocationIds) :
    (s.enterInvocation values).active.invocation ≠ id :=
  Nat.ne_of_gt (h.2 id old)

theorem StateCore.leaveInvocation_top (s : StateCore E Γ) (frame : LocalFrame E Δ)
    (rest : List (Σ outer, LocalFrame E outer)) (top : s.suspended = ⟨Δ, frame⟩ :: rest) :
    s.leaveInvocation = some ⟨Δ, { s with active := frame, suspended := rest }⟩ := by
  simp only [StateCore.leaveInvocation, top]

theorem StateCore.leaveInvocation_wellFormed (s : StateCore E Γ)
    (h : s.invocationsWellFormed) {restored : Σ outer, StateCore E outer}
    (found : s.leaveInvocation = some restored) : restored.2.invocationsWellFormed := by
  cases shape : s.suspended with
  | nil =>
    rw [StateCore.leaveInvocation, shape] at found
    cases found
  | cons entry rest =>
    rcases entry with ⟨outer, frame⟩
    rw [StateCore.leaveInvocation_top s frame rest shape] at found
    obtain rfl := Option.some.inj found
    have ids : s.invocationIds =
        s.active.invocation :: frame.invocation :: rest.map (fun entry => entry.2.invocation) := by
      simp only [StateCore.invocationIds, shape, List.map_cons]
    have ordered := h.1
    rw [ids] at ordered
    refine ⟨(List.pairwise_cons.mp ordered).2, ?_⟩
    intro id member
    apply h.2 id
    rw [ids]
    exact List.mem_cons_of_mem _ member

def StageState.enterInvocation (s : StageState E Γ) (values : SLocals E.layout Δ) :
    StageState E Δ :=
  ⟨s.core.enterInvocation values, s.length, s.history⟩

def StageState.leaveInvocation (s : StageState E Γ) : Option (Σ outer, StageState E outer) :=
  s.core.leaveInvocation.map fun ⟨outer, core⟩ => ⟨outer, ⟨core, s.length, s.history⟩⟩

/-- Returning from an entered frame reinstalls the exact caller and keeps the
identifier allocation. Later reached effects are covered by the top-frame law. -/
theorem StageState.leaveInvocation_enter (s : StageState E Γ)
    (values : SLocals E.layout Δ) :
    (s.enterInvocation values).leaveInvocation =
      some ⟨Γ, ⟨{ s.core with nextInvocation := s.core.nextInvocation + 1 }, s.length, s.history⟩⟩ :=
  rfl

theorem StageState.leaveInvocation_top (s : StageState E Γ) (frame : LocalFrame E Δ)
    (rest : List (Σ outer, LocalFrame E outer))
    (top : s.core.suspended = ⟨Δ, frame⟩ :: rest) :
    s.leaveInvocation =
      some ⟨Δ, ⟨{ s.core with active := frame, suspended := rest }, s.length, s.history⟩⟩ := by
  simp only [StageState.leaveInvocation, StateCore.leaveInvocation_top s.core frame rest top,
    Option.map_some]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
