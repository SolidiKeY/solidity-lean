import Solidity.WordLevel.Extension.LocalBoolean

/-! Short-circuit `&&`/`||` on Boolean locals: a failing right operand skipped, and run. -/
namespace Solidity.Examples.WordLevel.LocalBoolean

open Solidity.WordLevel

/-! Locals `bool a, b; uint x, y, z` at levels 8 to 4 above base 4; every other cell holds 17. -/

private abbrev C : Contract := { vars := [] }
private abbrev Γ : Ctx := [.val .bool, .val .bool, .val .uint, .val .uint, .val .uint]
private abbrev ia : Idx Γ (.val .bool) := .here
private abbrev ib : Idx Γ (.val .bool) := .there .here
private abbrev ix : Idx Γ (.val .uint) := .there (.there .here)
private abbrev iy : Idx Γ (.val .uint) := .there (.there (.there .here))
private abbrev iz : Idx Γ (.val .uint) := .there (.there (.there (.there .here)))

private def u1 : PrimTy.uint.Denote := ⟨1, rfl⟩
private def u9 : PrimTy.uint.Denote := ⟨9, rfl⟩
private def uMax : PrimTy.uint.Denote := ⟨((2 ^ 256 - 1 : Nat) : Int), by decide +kernel⟩

private def env (a b : Bool) (x : PrimTy.uint.Denote) : TEnv C [] Γ :=
  (a, b, x, u1, u9, ())
private def words (a b : Bool) (x : PrimTy.uint.Denote) (l : Nat) : Nat :=
  if l = 8 then WordLevel.PrimTy.word .bool a else if l = 7 then WordLevel.PrimTy.word .bool b
  else if l = 6 then WordLevel.PrimTy.word .uint x else if l = 5 then 1
  else if l = 4 then 9 else 17
private def machine (a b : Bool) (x : PrimTy.uint.Denote) : Evm.Machine :=
  { Evm.Machine.init with mem := fun l => ew (words a b x l) }
private def state (a b : Bool) (x : PrimTy.uint.Denote) : WState :=
  { locals := words a b x, phys := physOf (machine a b x) }
private theorem rel (a b : Bool) (x : PrimTy.uint.Denote) :
    LocalRel 4 (env a b x) (state a b x) := by
  intro q i
  rcases i with _ | _ | _ | _ | _ | i
  any_goals rfl
  cases i
private theorem sim (a b : Bool) (x : PrimTy.uint.Denote) :
    SimB (state a b x) (machine a b x) := by
  refine ⟨rfl, fun _ => rfl, fun l => ?_⟩
  change words a b x l < 2 ^ 256
  unfold words
  repeat' split
  all_goals first | exact WordLevel.PrimTy.word_lt _ _ | decide

/-- `x + y < z` over the levels of the frame, as word code and as EVM code. -/
private abbrev right : WState → Option Nat := evalLocalBinCmp .uint .add .lt rfl rfl 6 5 4
private abbrev code : List Evm.Instr := localBinCmpCode .uint .add .lt 6 5 4

/-- With `x = 2^256 - 1, y = 1`, `x + y` overflows: the right operand alone fails. -/
theorem right_fails (a b : Bool) :
    right (state a b uMax) = none ∧ Evm.run code (machine a b uMax) = .revert := by
  have h := local_bin_cmp_agrees (rel a b uMax) (sim a b uMax) (op := .add) (cmp := .lt)
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl ix iy iz
  change RightAgrees ((BinOp.add.evalT (p := .uint) rfl uMax u1).bind _) _ _ _ _ at h
  rwa [show BinOp.add.evalT (p := .uint) rfl uMax u1 = none by decide +kernel] at h

/-- `b = a && (x + y < z)` with `a = false`: the failing right operand is skipped. -/
theorem and_skips : right (state false true uMax) = none ∧
    ∃ ws' m', runLocalShort .and rfl 7 8 right (state false true uMax) = some ws' ∧
      Evm.run (localShortCode .and 7 8 code) (machine false true uMax) = .ok m' 0 ∧
      ws'.locals 7 = 0 ∧ m'.store = (machine false true uMax).store := by
  obtain ⟨ws', m', hw, he, hl, _, _, hs, _⟩ := local_short_decided (rel false true uMax)
    (sim false true uMax) (op := .and) (.inl rfl) rfl ib ia (r := false) rfl right code
  exact ⟨(right_fails _ _).1, ws', m', hw, he, hl .bool ib, hs⟩

/-- `a = a || (x + y < z)` with `a = true`: skipped too, with the destination an operand. -/
theorem or_skips : right (state true false uMax) = none ∧
    ∃ ws' m', runLocalShort .or rfl 8 8 right (state true false uMax) = some ws' ∧
      Evm.run (localShortCode .or 8 8 code) (machine true false uMax) = .ok m' 0 ∧
      ws'.locals 8 = 1 ∧ m'.store = (machine true false uMax).store := by
  obtain ⟨ws', m', hw, he, hl, _, _, hs, _⟩ := local_short_decided (rel true false uMax)
    (sim true false uMax) (op := .or) (.inr rfl) rfl ia ia (r := true) rfl right code
  exact ⟨(right_fails _ _).1, ws', m', hw, he, hl .bool ia, hs⟩

/-- `b = a && (x + y < z)` with `a = true`: the right operand is run and the code reverts. -/
theorem and_reverts :
    runLocalShort .and rfl 7 8 right (state true true uMax) = none ∧
      Evm.run (localShortCode .and 7 8 code) (machine true true uMax) = .revert :=
  local_short_assign (rel true true uMax) (sim true true uMax) (op := .and) (.inl rfl)
    rfl ib ia (t := none) fun _ => right_fails true true

/-- `b = a && (x + y < z)` with `a = true, x = 1`: the right operand is run and gives `true`. -/
theorem and_runs :
    ∃ ws' m', runLocalShort .and rfl 7 8 right (state true false u1) = some ws' ∧
      Evm.run (localShortCode .and 7 8 code) (machine true false u1) = .ok m' 0 ∧
      ws'.locals 7 = 1 := by
  have h := local_short_bin_cmp_assign (rel true false u1) (sim true false u1)
    (sc := .and) (.inl rfl) rfl ib ia (op := .add) (cmp := .lt)
    rfl (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl ix iy iz
  rw [show binopT .and rfl (TEnv.get ia (env true false u1))
    ((BinOp.add.evalT (p := .uint) rfl (TEnv.get ix (env true false u1))
      (TEnv.get iy (env true false u1))).bind fun r =>
        BinOp.lt.evalT (p := .uint) rfl r (TEnv.get iz (env true false u1))) =
      some true by decide +kernel] at h
  obtain ⟨ws', m', hw, he, hl, _⟩ := h
  exact ⟨ws', m', hw, he, hl .bool ib⟩

/-- `b = a || b` on two locals, with the destination the right operand. -/
theorem or_local :
    ∃ ws' m', runLocalShort .or rfl 7 8 (fun s => some (s.locals 7)) (state false true u1) =
        some ws' ∧
      Evm.run (localShortCode .or 7 8 [.mload 7]) (machine false true u1) = .ok m' 0 ∧
      ws'.locals 7 = 1 := by
  obtain ⟨v, ws', m', hv, hw, he, hl, _⟩ := local_short_local_assign
    (rel false true u1) (sim false true u1) (op := .or) (.inr rfl) rfl ib ia ib
  obtain rfl : true = v := Option.some.inj hv
  exact ⟨ws', m', hw, he, hl .bool ib⟩

/-- `a = !a`. -/
theorem not_local :
    ∃ ws' m', runLocalNot 8 8 (state true false u1) = some ws' ∧
      Evm.run (localNotCode 8 8) (machine true false u1) = .ok m' 0 ∧ ws'.locals 8 = 0 := by
  obtain ⟨v, ws', m', hv, hw, he, hl, _⟩ := local_not_assign
    (rel true false u1) (sim true false u1) ia ia
  obtain rfl : false = v := Option.some.inj hv
  exact ⟨ws', m', hw, he, hl .bool ia⟩

/-- info: 'Solidity.WordLevel.local_short_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_short_assign
/-- info: 'Solidity.WordLevel.local_short_local_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_short_local_assign
/-- info: 'Solidity.WordLevel.local_short_bin_cmp_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_short_bin_cmp_assign
/-- info: 'Solidity.WordLevel.local_not_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_not_assign
/-- info: 'Solidity.Examples.WordLevel.LocalBoolean.and_skips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms and_skips
/-- info: 'Solidity.Examples.WordLevel.LocalBoolean.and_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms and_reverts

end Solidity.Examples.WordLevel.LocalBoolean
