import Solidity.Taclets.Remaining.LoopsModifiers.Unwound

/-!
# The loops with modifiers of `taclets/Loops.sol`: valid, and stuck at the annotated loop

`invariantCalleeModifierWritesMemory`, `invariantCalleeModifierReadsMemory` and
`invariantInModifier` stay pending: no `f.proved` is here.  Each is valid in the model
(`f.valid`), so none can be refuted by a counterexample.  But `Stmt.step` gives an annotated
loop one premise, `false` for all three, and the walk is left with `false` to prove behind
a context that holds at a state (`f.stuck`):

* the two callee modifiers: `whileClose`.  Inlined, the modifier binds its memory parameter
  by a `declMem`, which no frame admits (`Stmt.within`; the writer's `a[0] = 9` neither), so
  the body has none (`Prog.frame`).  The writer's leaf is `…, { se := n == 1 }, se = true,
  { arr := freshId(…) ‖ memory := copySt(…) }, { i := 0 } ⟹ false`; the reader's has
  `n == 2`, and `{ memory := write(memory, arr[0], 4) }, { s := 0 }` before `{ i := 0 }`;
* the loop in a modifier: `whileNoVariantDiamond`.  The obligation is the diamond and the
  loop has no `decreases`; the leaf is `…, { se1 := 5 }, { se2 := 0 } ⟹ false`.

`f.stuck` is about the walk; that no other derivation of `f` exists is not proved here.

With the invariant read as `LoopAnn.auto` (`f.unwound`) `sol_prove` derives each as it is
(`f.unwound_proved`).  So one rule is enough for all three: an annotated loop which
`whileClose` or `whileNoVariantDiamond` closes goes on as the unannotated loop, sound by
`Premise.sound_loopAnnotation`.  solkey unwinds a body that writes memory and a diamond loop
with no variant (`docs/lean-key-rule-map.md`); the reader writes none, and its refusal is
Lean's own.
-/

namespace Solidity.Taclets.Remaining.LoopsModifiers

open Solidity ComposedCallReceiver
open scoped Scoped

/-! ## `invariantCalleeModifierWritesMemory` -/

def invariantCalleeModifierWritesMemory.unwound : Fml Solkey.Taclets.Loops [] :=
  unwound% Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem

theorem invariantCalleeModifierWritesMemory.unwound_proved : ⊢ invariantCalleeModifierWritesMemory.unwound := by
  sol_prove (steps := 512)

theorem invariantCalleeModifierWritesMemory.valid : Fml.Valid Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem :=
  show Fml.Valid invariantCalleeModifierWritesMemory.unwound from (invariantCalleeModifierWritesMemory.unwound_proved).fmlValid

theorem invariantCalleeModifierWritesMemory.stuck : Stuck Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem :=
  .at (nIs 1) (by kernel_eq) (by kernel_eq)

/-! ## `invariantCalleeModifierReadsMemory` -/

def invariantCalleeModifierReadsMemory.unwound : Fml Solkey.Taclets.Loops [] :=
  unwound% Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem

theorem invariantCalleeModifierReadsMemory.unwound_proved : ⊢ invariantCalleeModifierReadsMemory.unwound := by
  sol_prove (steps := 512)

theorem invariantCalleeModifierReadsMemory.valid : Fml.Valid Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem :=
  show Fml.Valid invariantCalleeModifierReadsMemory.unwound from (invariantCalleeModifierReadsMemory.unwound_proved).fmlValid

theorem invariantCalleeModifierReadsMemory.stuck : Stuck Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem :=
  .at (nIs 2) (by kernel_eq) (by kernel_eq)

/-! ## `invariantInModifier` -/

def invariantInModifier.unwound : Fml Solkey.Taclets.Loops [] :=
  unwound% Solkey.Taclets.Loops.invariantInModifier.problem

theorem invariantInModifier.unwound_proved : ⊢ invariantInModifier.unwound := by
  sol_prove (steps := 512)

theorem invariantInModifier.valid : Fml.Valid Solkey.Taclets.Loops.invariantInModifier.problem :=
  show Fml.Valid invariantInModifier.unwound from (invariantInModifier.unwound_proved).fmlValid

theorem invariantInModifier.stuck : Stuck Solkey.Taclets.Loops.invariantInModifier.problem :=
  .at [] (by kernel_eq) (by kernel_eq)

/--
info: 'Solidity.Taclets.Remaining.LoopsModifiers.invariantCalleeModifierWritesMemory.valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariantCalleeModifierWritesMemory.valid

/--
info: 'Solidity.Taclets.Remaining.LoopsModifiers.invariantCalleeModifierWritesMemory.stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariantCalleeModifierWritesMemory.stuck

/--
info: 'Solidity.Taclets.Remaining.LoopsModifiers.invariantCalleeModifierReadsMemory.valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariantCalleeModifierReadsMemory.valid

/--
info: 'Solidity.Taclets.Remaining.LoopsModifiers.invariantCalleeModifierReadsMemory.stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariantCalleeModifierReadsMemory.stuck

/--
info: 'Solidity.Taclets.Remaining.LoopsModifiers.invariantInModifier.valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariantInModifier.valid

/--
info: 'Solidity.Taclets.Remaining.LoopsModifiers.invariantInModifier.stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariantInModifier.stuck

end Solidity.Taclets.Remaining.LoopsModifiers
