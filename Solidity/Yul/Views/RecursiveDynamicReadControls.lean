import Solidity.Yul.Views.RecursiveDynamicSequence

namespace Solidity.Yul.Views.Controls

theorem rc_x_read (i : Nat) (bound : i < 18) :
    (Source.readLoc (E := rcEnv) packedStepFrame (Source.Loc.stor (rcX.elementPath i))).run rcRegrowY.step.1.2 =
      (.ok ((rcX.element_type i) ▸ rcX.elementValue rcFixed account i (rcRegrowYRaw (rcX.element rcFixed account i).slot)),rcRegrowY.step.1.2) :=
  rcX.read_owned rcRegrowY rfl rcRegrowY_next _ rfl i
    (rcLayout.live_member rcFixed rcRegrowYRaw rcXEntry _ ((rcX.elements_member rcFixed account _ _).mpr ⟨i,bound,rfl⟩))

theorem rc_y_read (i : Nat) (bound : i < 12) :
    (Source.readLoc (E := rcEnv) packedStepFrame (Source.Loc.stor (rcY.elementPath i))).run rcRegrowY.step.1.2 =
      (.ok ((rcY.element_type i) ▸ rcY.elementValue rcFixed account i (rcRegrowYRaw (rcY.element rcFixed account i).slot)),rcRegrowY.step.1.2) :=
  rcY.read_owned rcRegrowY rfl rcRegrowY_next _ rfl i
    (rcLayout.live_member rcFixed rcRegrowYRaw rcYEntry _ ((rcY.elements_member rcFixed account _ _).mpr ⟨i,bound,rfl⟩))

theorem rc_unsigned_tail77 :
    (Source.readLoc (E := rcEnv) packedStepFrame (Source.Loc.stor (τ := .int rcU16)
      ⟨rcName "box",[.field 1,.field 1,.field 0,.index 16]⟩)).run rcRegrowY.step.1.2 =
      (.ok (.int 77 (by decide)),rcRegrowY.step.1.2) := rc_x_read 16 (by decide)

theorem rc_signed_minus1 :
    (Source.readLoc (E := rcEnv) packedStepFrame (Source.Loc.stor (τ := .int rcI24)
      ⟨rcName "box",[.field 1,.field 1,.field 1,.index 0]⟩)).run rcRegrowY.step.1.2 =
      (.ok (.int (-1) (by decide)),rcRegrowY.step.1.2) := rc_y_read 0 (by decide)

def rcArray : Source.STy := .array .storage (.int rcU16) none
def rcAliases : Source.EMState rcEnv [rcArray,rcArray] :=
  ⟨.cons rcX.reference (.cons rcX.reference .nil),rcRegrowY.step.1.2.2⟩

theorem rc_alias_length : (Source.readLen (E := rcEnv) packedStepFrame rcXPath).run rcAliases = (.ok 18,rcAliases) := by
  have view := rcRegrowY.view_at rfl rcRegrowY_next (rcX.registration account)
    (rcLayout.inventory.root_member rcFixed _ _ (rcLayout.header_member rcXEntry))
  exact rcX.readLen packedStepFrame rcAliases (rcRegrowYRaw 2) rfl (rcX.view_length_cell account _ rcRegrowYRaw view)

theorem rc_alias_value :
    (Source.readLoc (E := rcEnv) packedStepFrame (Source.Loc.stor (τ := .int rcU16)
      ⟨rcName "box",[.field 1,.field 1,.field 0,.index 16]⟩)).run rcAliases = (.ok (.int 77 (by decide)),rcAliases) :=
  rcX.read_owned rcRegrowY rfl rcRegrowY_next rcAliases rfl 16
    (rcLayout.live_member rcFixed rcRegrowYRaw rcXEntry _ ((rcX.elements_member rcFixed account _ _).mpr ⟨16,by decide,rfl⟩))

theorem rc_two_actual_aliases :
    (do let loc ← Source.indexLoc (E := rcEnv) packedStepFrame (rcAliases.1.get .here) 16
        Source.readLoc packedStepFrame loc).run rcAliases = (.ok (.int 77 (by decide)),rcAliases) ∧
    (do let loc ← Source.indexLoc (E := rcEnv) packedStepFrame (rcAliases.1.get (.there .here)) 16
        Source.readLoc packedStepFrame loc).run rcAliases = (.ok (.int 77 (by decide)),rcAliases) := by
  have first : (Source.indexLoc (E := rcEnv) packedStepFrame (rcAliases.1.get .here) 16).run rcAliases =
      (.ok (.stor ⟨rcName "box",[.field 1,.field 1,.field 0,.index 16]⟩),rcAliases) := rcX.indexLoc packedStepFrame rcAliases 18 rc_alias_length 16
  have second : (Source.indexLoc (E := rcEnv) packedStepFrame (rcAliases.1.get (.there .here)) 16).run rcAliases =
      (.ok (.stor ⟨rcName "box",[.field 1,.field 1,.field 0,.index 16]⟩),rcAliases) := rcX.indexLoc packedStepFrame rcAliases 18 rc_alias_length 16
  constructor
  · rw [Source.Hoare.run_bind,first]; exact rc_alias_value
  · rw [Source.Hoare.run_bind,second]; exact rc_alias_value

theorem rc_alias_bounds : (Source.indexLoc (E := rcEnv) packedStepFrame (rcAliases.1.get .here) 18).run rcAliases =
    (.error (.revert (Source.panicData .index)),rcAliases) := rcX.indexLoc packedStepFrame rcAliases 18 rc_alias_length 18

theorem rc_alias_MemOK : Source.MemOK rcEnv rcState.2.heap.ty rcAliases := by
  have h := rc_written_MemOK
  exact ⟨⟨h.1.1,⟨rfl,rfl,trivial⟩⟩,h.2⟩

end Solidity.Yul.Views.Controls
