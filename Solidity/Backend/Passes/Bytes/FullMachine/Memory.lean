import Solidity.Backend.Passes.Bytes.FullMachine.Control
import Solidity.Backend.Environment.LoadV2

/-!
# Exact memory-changing component composition

Lift the existing LoadV2 environment/memory/hash evaluator into the additive
state. Memory is changed by that evaluator, never constrained to remain equal.
Storage and frame are untouched by this component only. This is instruction-list
composition, not yet a fetched full-machine trace or a terminal/fault policy.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

def State.withData (s : State) (bytes : Nat) (data : NumericSlice) : State :=
  { s with pc := s.pc + bytes, data := data }

def liftData (bytes : Nat) (f : NumericSlice → Option NumericSlice) (s : State) :
    Option State := (f s.data).map (s.withData bytes)

theorem liftData_some_iff (bytes : Nat) (f : NumericSlice → Option NumericSlice)
    (s : State) (t : NumericSlice) :
    liftData bytes f s = some (s.withData bytes t) ↔ f s.data = some t := by
  constructor
  · intro h
    have projected := congrArg (Option.map State.data) h
    simpa only [liftData, State.withData, Option.map_map, Function.comp_def,
      Option.map_id_apply', Option.map_some] using projected
  · intro h
    simp only [liftData, h, Option.map_some]

theorem liftData_none_iff (bytes : Nat) (f : NumericSlice → Option NumericSlice)
    (s : State) : liftData bytes f s = none ↔ f s.data = none :=
  Option.map_eq_none_iff

/-- Full data changes compose while instruction byte lengths add. -/
theorem liftData_bind (a b : Nat) (f g : NumericSlice → Option NumericSlice)
    (s : State) :
    liftData (a + b) (fun t => (f t).bind g) s =
      (liftData a f s).bind (liftData b g) := by
  cases first : f s.data with
  | none => simp only [liftData, first, Option.bind_none, Option.map_none]
  | some t =>
      simp only [liftData, first, Option.bind_some, Option.map_some, State.withData]
      cases g t <;> simp only [Option.map_none, Option.map_some, State.withData, Nat.add_assoc]

def memoryStep (i : Instr) (s : State) : Option State :=
  liftData i.size (transport (Environment.LoadV2.step s.frame i)) s

def memoryRun (p : Program) (s : State) : Option State :=
  liftData (size p) (transport (Environment.LoadV2.run s.frame p)) s

/-- Both directions retain the reached byte memory and exact full-state update. -/
theorem memoryStep_iff (i : Instr) (s : State) (t : NumericSlice) :
    memoryStep i s = some (s.withData i.size t) ↔
      Environment.LoadV2.step s.frame i s.data.toEnvironment = some t.toEnvironment := by
  rw [memoryStep, liftData_some_iff, transport_some_iff]

theorem memoryRun_iff (p : Program) (s : State) (t : NumericSlice) :
    memoryRun p s = some (s.withData (size p) t) ↔
      Environment.LoadV2.run s.frame p s.data.toEnvironment = some t.toEnvironment := by
  rw [memoryRun, liftData_some_iff, transport_some_iff]

theorem memoryRun_none_iff (p : Program) (s : State) :
    memoryRun p s = none ↔
      Environment.LoadV2.run s.frame p s.data.toEnvironment = none := by
  rw [memoryRun, liftData_none_iff, transport_none_iff]

/-- Sequential memory/hash/environment execution reuses the original run law. -/
theorem memoryRun_append (a b : Program) (s : State) :
    memoryRun (a ++ b) s = (memoryRun a s).bind (memoryRun b) := by
  have sizes : size (a ++ b) = size a + size b := by
    simp only [size, List.map_append, List.sum_append_nat]
  unfold memoryRun
  rw [sizes]
  have runs : Environment.LoadV2.run s.frame (a ++ b) =
      fun t => (Environment.LoadV2.run s.frame a t).bind
        (Environment.LoadV2.run s.frame b) := by
    funext t
    exact Environment.LoadV2.run_append s.frame a b t
  rw [runs]
  have transports : transport (fun t => (Environment.LoadV2.run s.frame a t).bind
      (Environment.LoadV2.run s.frame b)) =
      fun t => (transport (Environment.LoadV2.run s.frame a) t).bind
        (transport (Environment.LoadV2.run s.frame b)) := by
    funext t
    exact transport_bind _ _ t
  rw [transports, liftData_bind]
  cases first : transport (Environment.LoadV2.run s.frame a) s.data with
  | none => simp only [liftData, first, Option.map_none, Option.bind_none]
  | some t =>
      simp only [liftData, first, Option.map_some, Option.bind_some, State.withData]

theorem memoryRun_singleton (i : Instr) (s : State) :
    memoryRun [i] s = memoryStep i s := by
  have run : Environment.LoadV2.run s.frame [i] = Environment.LoadV2.step s.frame i := by
    funext t
    simp only [Environment.LoadV2.run]
    cases Environment.LoadV2.step s.frame i t <;> rfl
  unfold memoryRun memoryStep
  rw [run]
  rfl

theorem memoryRun_cons (i : Instr) (p : Program) (s : State) :
    memoryRun (i :: p) s = (memoryStep i s).bind (memoryRun p) := by
  change memoryRun ([i] ++ p) s = _
  rw [memoryRun_append, memoryRun_singleton]

#print axioms liftData_some_iff
#print axioms liftData_none_iff
#print axioms liftData_bind
#print axioms memoryStep_iff
#print axioms memoryRun_iff
#print axioms memoryRun_none_iff
#print axioms memoryRun_append
#print axioms memoryRun_cons

end Solidity.Backend.Passes.Bytes.FullMachine.V2
