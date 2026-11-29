import Solidity.Backend.Passes.Bytes.FullMachine.Storage
import Solidity.Backend.LabelExec.Step

/-!
# Full-state coordinates and exact control-component lifting

Additive v2 state coordinates for the approved full-machine direction. Only
this control/scalar component preserves memory, storage and environment. This
is not the full dispatching interpreter, a transaction completion rule, or a
frozen agreement interface. In particular its `none` retains v1's meaning.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

structure State where
  pc : Nat
  data : NumericSlice
  storage : WordStore
  frame : Environment.Frame

def State.control (s : State) : LabelExec.State := ⟨s.pc, s.data.stack⟩

def State.withControl (s : State) (t : LabelExec.State) : State :=
  { s with pc := t.pc, data := { s.data with stack := t.stack } }

theorem State.control_withControl (s : State) (t : LabelExec.State) :
    (s.withControl t).control = t := by cases t; rfl

theorem State.withControl_control (s : State) : s.withControl s.control = s := rfl

theorem State.withControl_withControl (s : State) (t u : LabelExec.State) :
    (s.withControl t).withControl u = s.withControl u := rfl

/-- Change only the coordinates owned by the existing v1 component. -/
def liftControl (f : LabelExec.State → Option LabelExec.State) (s : State) :
    Option State := (f s.control).map s.withControl

theorem liftControl_some_iff (f : LabelExec.State → Option LabelExec.State)
    (s : State) (t : LabelExec.State) :
    liftControl f s = some (s.withControl t) ↔ f s.control = some t := by
  constructor
  · intro h
    have projected := congrArg (Option.map State.control) h
    simpa only [liftControl, Option.map_map, Function.comp_def,
      State.control_withControl, Option.map_id_apply', Option.map_some] using projected
  · intro h
    simp only [liftControl, h, Option.map_some]

theorem liftControl_none_iff (f : LabelExec.State → Option LabelExec.State)
    (s : State) : liftControl f s = none ↔ f s.control = none :=
  Option.map_eq_none_iff

/-- Composition reuses both existing computations; no opcode cases are copied. -/
theorem liftControl_bind (f g : LabelExec.State → Option LabelExec.State) (s : State) :
    liftControl (fun t => (f t).bind g) s =
      (liftControl f s).bind (liftControl g) := by
  cases first : f s.control with
  | none => simp only [liftControl, first, Option.bind_none, Option.map_none]
  | some t =>
      simp only [liftControl, first, Option.bind_some, Option.map_some,
        State.control_withControl]
      cases g t <;> rfl

/-- Exact v1 instruction counts, not gas, termination or a global v2 run. -/
def controlAdvance : Nat → List UInt8 → State → Option State
  | 0, _, s => some s
  | n + 1, code, s =>
      (liftControl (LabelExec.step code) s).bind (controlAdvance n code)

theorem controlAdvance_lift (n : Nat) (code : List UInt8) (s : State) :
    controlAdvance n code s = liftControl (LabelExec.advance n code) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [controlAdvance, LabelExec.advance, liftControl_bind]
      cases liftControl (LabelExec.step code) s with
      | none => rfl
      | some t => exact ih t

theorem controlAdvance_iff (n : Nat) (code : List UInt8) (s : State)
    (t : LabelExec.State) :
    controlAdvance n code s = some (s.withControl t) ↔
      LabelExec.advance n code s.control = some t := by
  rw [controlAdvance_lift]
  exact liftControl_some_iff _ _ _

#print axioms liftControl_some_iff
#print axioms liftControl_none_iff
#print axioms liftControl_bind
#print axioms controlAdvance_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
