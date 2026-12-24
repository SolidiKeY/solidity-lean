import Solidity.WordLevel.Extension.LocalNot

/-! `!`, `~`, `int(…)` and `uint(…)` on typed locals, at the extreme values of the operand type. -/
namespace Solidity.Examples.WordLevel.LocalNot

open Solidity.WordLevel

/-! Word evaluation: `!` at both booleans, the rest at least and greatest value. -/

example : evalLocalUn .bool .not rfl 0 = some 1 ∧ evalLocalUn .bool .not rfl 1 = some 0 := by
  decide +kernel
example : evalLocalUn .uint .bnot rfl 0 = some (2 ^ 256 - 1) ∧
    evalLocalUn .uint .bnot rfl (2 ^ 256 - 1) = some 0 := by decide +kernel
example : evalLocalUn .uint .toInt rfl 0 = some 0 ∧
    evalLocalUn .uint .toInt rfl (2 ^ 256 - 1) = some (2 ^ 256 - 1) := by decide +kernel
example : evalLocalUn .int .toUint rfl (2 ^ 255) = some (2 ^ 255) ∧
    evalLocalUn .int .toUint rfl (2 ^ 255 - 1) = some (2 ^ 255 - 1) := by decide +kernel

/-! The typed values behind those words: `int(type(uint).max)` is `-1`, and
`uint(type(int).min)` is `2^255`. -/

private def uMax : PrimTy.uint.Denote := ⟨2 ^ 256 - 1, by decide +kernel⟩
private def iMin : PrimTy.int.Denote := ⟨-2 ^ 255, by decide +kernel⟩

example : UnOp.toInt.evalT rfl uMax = some ⟨-1, by decide +kernel⟩ := by decide +kernel
example : UnOp.toUint.evalT rfl iMin = some ⟨2 ^ 255, by decide +kernel⟩ := by decide +kernel

/-! The compiled assignments `x = op y`, `x` in cell 5 and `y` in cell 4, run on the EVM machine. -/

private def machine (n : Nat) : Evm.Machine :=
  { Evm.Machine.init with mem := fun x => if x = 4 then ew n else ew 17 }

/-- Cells 5, 4 and 0 after the run, if it succeeds. -/
private def cells : Evm.Out → Option (List Evm.Word)
  | .ok m _ => some [m.mem 5, m.mem 4, m.mem 0]
  | _ => none

example : cells (Evm.run (localUnCode .not 5 4) (machine 0)) = some [ew 1, ew 0, ew 17] ∧
    cells (Evm.run (localUnCode .not 5 4) (machine 1)) = some [ew 0, ew 1, ew 17] := by
  decide +kernel
example : cells (Evm.run (localUnCode .bnot 5 4) (machine 0)) =
      some [ew (2 ^ 256 - 1), ew 0, ew 17] ∧
    cells (Evm.run (localUnCode .bnot 5 4) (machine (2 ^ 256 - 1))) =
      some [ew 0, ew (2 ^ 256 - 1), ew 17] := by decide +kernel
example : cells (Evm.run (localUnCode .toInt 5 4) (machine (2 ^ 256 - 1))) =
    some [ew (2 ^ 256 - 1), ew (2 ^ 256 - 1), ew 17] := by decide +kernel
example : cells (Evm.run (localUnCode .toUint 5 4) (machine (2 ^ 255))) =
    some [ew (2 ^ 255), ew (2 ^ 255), ew 17] := by decide +kernel

/-- `x = !x` in place: the source is the destination. -/
example {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ} {ws : WState}
    {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m) (x : Idx Γ (.val .bool)) :
    ∃ ws' m', runLocalUn .bool .not rfl (Evm.lvl base x) (Evm.lvl base x) ws = some ws' ∧
      Evm.run (localUnCode .not (Evm.lvl base x) (Evm.lvl base x)) m = .ok m' 0 ∧
      Assigned base (TEnv.set x (!TEnv.get x env) env) (Evm.lvl base x) ws ws' m m' :=
  local_un_assign (op := .not) hl hm (by decide) rfl x x

private theorem same {α : Type} (f : Nat → α) (r : α) (c : Nat) :
    (fun z => if z = c then f z else if z = c then r else f z) = f := by
  funext z; split <;> rfl

/-- `x = !x; x = !x;` restores the whole word and machine state. -/
example {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ} {ws : WState}
    {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m) (x : Idx Γ (.val .bool)) :
    (runLocalUn .bool .not rfl (Evm.lvl base x) (Evm.lvl base x) ws).bind
        (runLocalUn .bool .not rfl (Evm.lvl base x) (Evm.lvl base x)) = some ws ∧
      Evm.run (localUnCode .not (Evm.lvl base x) (Evm.lvl base x) ++
        localUnCode .not (Evm.lvl base x) (Evm.lvl base x)) m = .ok m 0 := by
  obtain ⟨r, hw, he⟩ := local_un_undo_assign (op := .not) hl hm (by decide) rfl (Evm.lvl base x) x
  rw [same] at hw he
  exact ⟨hw, he⟩

/-- `x = ~x; x = ~x;` restores the whole word and machine state. -/
example {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ} {ws : WState}
    {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m) (x : Idx Γ (.val .uint)) :
    (runLocalUn .uint .bnot rfl (Evm.lvl base x) (Evm.lvl base x) ws).bind
        (runLocalUn .uint .bnot rfl (Evm.lvl base x) (Evm.lvl base x)) = some ws ∧
      Evm.run (localUnCode .bnot (Evm.lvl base x) (Evm.lvl base x) ++
        localUnCode .bnot (Evm.lvl base x) (Evm.lvl base x)) m = .ok m 0 := by
  obtain ⟨r, hw, he⟩ := local_un_undo_assign (op := .bnot) hl hm (by decide) rfl (Evm.lvl base x) x
  rw [same] at hw he
  exact ⟨hw, he⟩

/-- info: 'Solidity.WordLevel.local_un_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_un_tail
/-- info: 'Solidity.WordLevel.local_un_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_un_assign
/-- info: 'Solidity.WordLevel.local_un_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_un_succeeds
/-- info: 'Solidity.WordLevel.evalLocalUn_undo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalLocalUn_undo
/-- info: 'Solidity.WordLevel.local_un_undo_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_un_undo_assign
/-- info: 'Solidity.WordLevel.compileVal_unop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms compileVal_unop

end Solidity.Examples.WordLevel.LocalNot
