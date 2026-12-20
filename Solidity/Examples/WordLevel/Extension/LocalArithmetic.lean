import Solidity.WordLevel.Extension.LocalArithmetic

/-! Checked and wrapping local arithmetic: values, failure boundaries, typed frames. -/
namespace Solidity.Examples.WordLevel.LocalArithmetic

open Solidity.WordLevel

/-- `uint256` and `int256` operators on raw words: checked, wrapping, failing. -/
example : evalLocalBin .uint .add rfl 7 9 = some 16 := by decide +kernel
example : evalLocalBin .uint .add rfl (2 ^ 256 - 1) 1 = none := by decide +kernel
example : evalLocalBin .uint .sub rfl 0 1 = none := by decide +kernel
example : evalLocalBin .uint .div rfl 4 0 = none := by decide +kernel
example : evalLocalBin .uint .addW rfl (2 ^ 256 - 1) 1 = some 0 := by decide +kernel
example : evalLocalBin .uint .subW rfl 0 1 = some (2 ^ 256 - 1) := by decide +kernel
example : evalLocalBin .uint .mulW rfl (2 ^ 255) 2 = some 0 := by decide +kernel
example : evalLocalBin .uint .powW rfl 2 256 = some 0 := by decide +kernel
example : evalLocalBin .int .add rfl (2 ^ 256 - 1) 2 = some 1 := by decide +kernel
example : evalLocalBin .int .add rfl (2 ^ 255 - 1) 1 = none := by decide +kernel
example : evalLocalBin .int .div rfl (2 ^ 255) (2 ^ 256 - 1) = none := by decide +kernel
example : evalLocalNeg 1 = some (2 ^ 256 - 1) := by decide +kernel
example : evalLocalNeg (2 ^ 255) = none := by decide +kernel

/-- For every `uint256` `a > 0`: `(2^256 - a) + a` overflows; unchecked it is `0`. -/
example (a : Nat) (hA : a < 2 ^ 256) (h : 0 < a) :
    evalLocalBin .uint .add rfl (2 ^ 256 - a) a = none ∧
      evalLocalBin .uint .addW rfl (2 ^ 256 - a) a = some 0 := by
  rw [evalLocalBin_uint_add (by omega) hA, if_neg (by omega), evalLocalBin_uint_addW (by omega) hA]
  exact ⟨rfl, congrArg some (by omega)⟩

/-! A frame `(T x, T y)` at levels 5 and 4 above base 4; every other cell holds 17. -/

private def env (C : Contract) (H : HTy) (p : PrimTy) (a b : p.Denote) :
    TEnv C H [.val p, .val p] := (a, b, ())
private def words (p : PrimTy) (a b : p.Denote) (x : Nat) : Nat :=
  if x = 5 then WordLevel.PrimTy.word p a else if x = 4 then WordLevel.PrimTy.word p b else 17
private def machine (p : PrimTy) (a b : p.Denote) : Evm.Machine :=
  { Evm.Machine.init with mem := fun x => ew (words p a b x) }
private def state (p : PrimTy) (a b : p.Denote) : WState :=
  { locals := words p a b, phys := physOf (machine p a b) }
private theorem rel (C : Contract) (H : HTy) (p : PrimTy) (a b : p.Denote) :
    LocalRel 4 (env C H p a b) (state p a b) := by
  intro q i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k
private theorem sim (p : PrimTy) (a b : p.Denote) : SimB (state p a b) (machine p a b) := by
  refine ⟨rfl, fun _ => rfl, fun x => ?_⟩
  change words p a b x < 2 ^ 256
  unfold words
  split
  · exact WordLevel.PrimTy.word_lt p a
  · split
    · exact WordLevel.PrimTy.word_lt p b
    · decide
private theorem get0 (C : Contract) (H : HTy) (p : PrimTy) (a b : p.Denote) :
    TEnv.get (.here : Idx [.val p, .val p] (.val p)) (env C H p a b) = a := rfl
private theorem get1 (C : Contract) (H : HTy) (p : PrimTy) (a b : p.Denote) :
    TEnv.get (.there .here : Idx [.val p, .val p] (.val p)) (env C H p a b) = b := rfl
private def u0 : PrimTy.uint.Denote := ⟨0, rfl⟩
private def u1 : PrimTy.uint.Denote := ⟨1, rfl⟩
private def u7 : PrimTy.uint.Denote := ⟨7, rfl⟩
private def u9 : PrimTy.uint.Denote := ⟨9, rfl⟩
private def uMax : PrimTy.uint.Denote := ⟨((2 ^ 256 - 1 : Nat) : Int), by decide +kernel⟩
private def i7 : PrimTy.int.Denote := ⟨7, rfl⟩
private def iMin : PrimTy.int.Denote := ⟨-((2 ^ 255 : Nat) : Int), by decide +kernel⟩

/-- `x = x + y` with `x = 7, y = 9`: `x` becomes 16, other cells and storage kept. -/
example (C : Contract) (H : HTy) :
    ∃ ws' m', runLocalBin .uint .add rfl 5 5 4 (state .uint u7 u9) = some ws' ∧
      Evm.run (localBinCode .uint .add 5 5 4) (machine .uint u7 u9) = .ok m' 0 ∧
      ws'.locals 5 = 16 ∧ ws'.locals 0 = 17 ∧ ws'.phys = (state .uint u7 u9).phys ∧
      m'.store = (machine .uint u7 u9).store := by
  have h := local_bin_assign (rel C H .uint u7 u9) (sim .uint u7 u9)
    (op := .add) rfl (by decide) (by decide) rfl .here .here (.there .here)
  obtain ⟨ws', m', hw, he, hl, _, hp, hs, _, ho⟩ := h
  exact ⟨ws', m', hw, he, hl .uint .here, (ho 0 (by decide)).1, hp, hs⟩

/-- `x = x + y` with `x = 2^256 - 1, y = 1` reverts; `unchecked` it stores `0`. -/
example (C : Contract) (H : HTy) :
    (runLocalBin .uint .add rfl 5 5 4 (state .uint uMax u1) = none ∧
      Evm.run (localBinCode .uint .add 5 5 4) (machine .uint uMax u1) = .revert) ∧
    ∃ ws' m', runLocalBin .uint .addW rfl 5 5 4 (state .uint uMax u1) = some ws' ∧
      Evm.run (localBinCode .uint .addW 5 5 4) (machine .uint uMax u1) = .ok m' 0 ∧
      ws'.locals 5 = 0 ∧ ws'.phys = (state .uint uMax u1).phys := by
  have h := local_bin_assign (rel C H .uint uMax u1) (sim .uint uMax u1)
    (op := .add) rfl (by decide) (by decide) rfl .here .here (.there .here)
  have hW := local_bin_assign (rel C H .uint uMax u1) (sim .uint uMax u1)
    (op := .addW) rfl (by decide) (by decide) rfl .here .here (.there .here)
  simp only [get0, get1] at h hW
  rw [show BinOp.add.evalT (p := .uint) rfl uMax u1 = none by decide +kernel] at h
  rw [show BinOp.addW.evalT (p := .uint) rfl uMax u1 = some u0 by decide +kernel] at hW
  obtain ⟨ws', m', hw, he, hl, _, hp, _⟩ := hW
  exact ⟨h, ws', m', hw, he, hl .uint .here, hp⟩

/-- `x = -y` with `y = 7` stores the word of `-7`; with `y = type(int256).min` it reverts. -/
example (C : Contract) (H : HTy) :
    (∃ ws' m', runLocalNeg 5 4 (state .int i7 i7) = some ws' ∧
      Evm.run (localNegCode 5 4) (machine .int i7 i7) = .ok m' 0 ∧ ws'.locals 5 = 2 ^ 256 - 7 ∧
      m'.store = (machine .int i7 i7).store) ∧
    runLocalNeg 5 4 (state .int i7 iMin) = none ∧
      Evm.run (localNegCode 5 4) (machine .int i7 iMin) = .revert := by
  have h := local_neg_assign (rel C H .int i7 i7) (sim .int i7 i7) .here (.there .here)
  have hF := local_neg_assign (rel C H .int i7 iMin) (sim .int i7 iMin) .here (.there .here)
  simp only [get1] at h hF
  rw [show UnOp.neg.evalT rfl i7 = some ⟨-7, by decide +kernel⟩ by decide +kernel] at h
  rw [show UnOp.neg.evalT rfl iMin = none by decide +kernel] at hF
  obtain ⟨ws', m', hw, he, hl, _, _, hs, _⟩ := h
  exact ⟨⟨ws', m', hw, he, (hl .int .here).trans (show WordLevel.PrimTy.word .int
    (⟨-7, by decide +kernel⟩ : PrimTy.int.Denote) = 2 ^ 256 - 7 by decide +kernel), hs⟩, hF⟩

#guard_msgs (drop info) in #check And.intro @local_set_run @local_set_evm
#guard_msgs (drop info) in #check And.intro @runLocalBin_set @evalLocalBin_int_arith
end Solidity.Examples.WordLevel.LocalArithmetic
