import Solidity.WordLevel.Extension.LocalArithmetic

/-! Concrete checked and wrapping arithmetic, including the failure boundary. -/
namespace Solidity.Examples.WordLevel.LocalArithmetic

open Solidity.WordLevel

example : evalLocalBin .uint .add rfl 7 9 = some 16 := by decide +kernel
example : evalLocalBin .uint .add rfl (2 ^ 256 - 1) 1 = none := by decide +kernel
example : evalLocalBin .uint .sub rfl 0 1 = none := by decide +kernel
example : evalLocalBin .uint .mul rfl (2 ^ 255) 2 = none := by decide +kernel
example : evalLocalBin .uint .div rfl 4 0 = none := by decide +kernel
example : evalLocalBin .uint .addW rfl (2 ^ 256 - 1) 1 = some 0 := by decide +kernel
example : evalLocalBin .uint .subW rfl 0 1 = some (2 ^ 256 - 1) := by decide +kernel
example : evalLocalBin .uint .mulW rfl (2 ^ 255) 2 = some 0 := by decide +kernel
example : evalLocalBin .uint .powW rfl 2 256 = some 0 := by decide +kernel
example : evalLocalBin .int .add rfl (2 ^ 256 - 1) 2 = some 1 := by decide +kernel
example : evalLocalBin .int .add rfl (2 ^ 255 - 1) 1 = none := by decide +kernel
example : evalLocalBin .int .div rfl (2 ^ 255) (2 ^ 256 - 1) = none := by decide +kernel
example : evalLocalBin .bool .eqB rfl 1 1 = some 1 := by decide +kernel
example : evalLocalBin .bool .eqB rfl 2 1 = none := by decide +kernel
example : evalLocalNeg 1 = some (2 ^ 256 - 1) := by decide +kernel
example : evalLocalNeg (2 ^ 255) = none := by decide +kernel

private def machine (a b : Nat) : Evm.Machine :=
  { Evm.Machine.init with mem := fun x => ew (if x = 0 then a else b) }

private def localState (a b : Nat) : WState :=
  { locals := fun x => if x = 0 then a else b, phys := physOf (machine a b) }

example : runLocalBin .uint .add rfl 0 0 1 (localState 7 9) =
    some {localState 7 9 with locals := fun x => if x = 0 then 16 else (localState 7 9).locals x} := by
  rfl

example : runLocalBin .uint .add rfl 0 0 1 (localState (2 ^ 256 - 1) 1) = none := by
  rfl

private def frameEnv (C : Contract) (H : HTy) (a b : PrimTy.uint.Denote) :
    TEnv C H [.val .uint, .val .uint] := (a, b, ())

private def frameWords (a b : PrimTy.uint.Denote) (x : Nat) : Nat :=
  if x = 5 then WordLevel.PrimTy.word .uint a else
  if x = 4 then WordLevel.PrimTy.word .uint b else 17

private def frameMachine (a b : PrimTy.uint.Denote) : Evm.Machine :=
  { Evm.Machine.init with mem := fun x => ew (frameWords a b x) }

private def frameState (a b : PrimTy.uint.Denote) : WState :=
  { locals := frameWords a b, phys := physOf (frameMachine a b) }

private theorem frameRel (C : Contract) (H : HTy) (a b : PrimTy.uint.Denote) :
    LocalRel 4 (frameEnv C H a b) (frameState a b) := by
  intro p i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k

private theorem frameSim (a b : PrimTy.uint.Denote) : SimB (frameState a b) (frameMachine a b) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  intro x
  change frameWords a b x < 2 ^ 256
  unfold frameWords
  split
  · exact WordLevel.PrimTy.word_lt .uint a
  · split
    · exact WordLevel.PrimTy.word_lt .uint b
    · decide

/-- The destination aliases the left operand in a nonzero frame, with an
unrelated memory cell and physical storage preserved. -/
example (C : Contract) (H : HTy) :
    let a : PrimTy.uint.Denote := ⟨7, rfl⟩
    let b : PrimTy.uint.Denote := ⟨9, rfl⟩
    ∃ ws' m', runLocalBin .uint .add rfl 5 5 4 (frameState a b) = some ws' ∧
      Evm.run (localBinCode .uint .add 5 5 4) (frameMachine a b) = .ok m' 0 ∧
      ws'.locals 5 = 16 ∧ ws'.locals 0 = 17 ∧ ws'.phys = (frameState a b).phys ∧
      m'.store = (frameMachine a b).store := by
  dsimp only
  let a : PrimTy.uint.Denote := ⟨7, rfl⟩
  let b : PrimTy.uint.Denote := ⟨9, rfl⟩
  have h := local_bin_assign (frameRel C H a b) (frameSim a b)
    (p := .uint) (op := .add) rfl (by decide +kernel) (by decide +kernel) rfl .here .here (.there .here)
  obtain ⟨ws', m', hw, he, hl, _, hp, hs, _, ho⟩ := h
  exact ⟨ws', m', hw, he, hl .uint .here, (ho 0 (by decide +kernel)).1, hp, hs⟩

private def maxUint : PrimTy.uint.Denote := ⟨((2 ^ 256 - 1 : Nat) : Int), by decide +kernel⟩
private def oneUint : PrimTy.uint.Denote := ⟨1, rfl⟩

/-- The same typed assignment refuses checked overflow before storing a result. -/
example (C : Contract) (H : HTy) :
    runLocalBin .uint .add rfl 5 5 4 (frameState maxUint oneUint) = none ∧
      Evm.run (localBinCode .uint .add 5 5 4) (frameMachine maxUint oneUint) = .revert := by
  have h := local_bin_assign (frameRel C H maxUint oneUint) (frameSim maxUint oneUint)
    (p := .uint) (op := .add) rfl (by decide +kernel) (by decide +kernel) rfl .here .here (.there .here)
  have he : BinOp.add.evalT (p := .uint) rfl
      (TEnv.get (.here : Idx [.val .uint, .val .uint] (.val .uint)) (frameEnv C H maxUint oneUint))
      (TEnv.get (.there .here : Idx [.val .uint, .val .uint] (.val .uint)) (frameEnv C H maxUint oneUint)) = none := by
    change BinOp.add.evalT (p := .uint) rfl maxUint oneUint = none
    decide +kernel
  rw [he] at h
  exact h

/-- With the wrapping operator, the identical operands successfully store zero. -/
example (C : Contract) (H : HTy) :
    ∃ ws' m', runLocalBin .uint .addW rfl 5 5 4 (frameState maxUint oneUint) = some ws' ∧
      Evm.run (localBinCode .uint .addW 5 5 4) (frameMachine maxUint oneUint) = .ok m' 0 ∧
      ws'.locals 5 = 0 ∧ ws'.phys = (frameState maxUint oneUint).phys := by
  have h := local_bin_assign (frameRel C H maxUint oneUint) (frameSim maxUint oneUint)
    (p := .uint) (op := .addW) rfl (by decide +kernel) (by decide +kernel) rfl .here .here (.there .here)
  let zeroUint : PrimTy.uint.Denote := ⟨0, rfl⟩
  have he : BinOp.addW.evalT (p := .uint) rfl
      (TEnv.get (.here : Idx [.val .uint, .val .uint] (.val .uint)) (frameEnv C H maxUint oneUint))
      (TEnv.get (.there .here : Idx [.val .uint, .val .uint] (.val .uint)) (frameEnv C H maxUint oneUint)) = some zeroUint := by
    change BinOp.addW.evalT (p := .uint) rfl maxUint oneUint = some zeroUint
    decide +kernel
  rw [he] at h
  obtain ⟨ws', m', hw, he, hl, _, hp, _, _, _⟩ := h
  exact ⟨ws', m', hw, he, hl .uint .here, hp⟩

/-! Symbolic unsigned operands: the explicit overflow, failure and wrapping forms. -/

example (a : Nat) (hA : a < 2 ^ 256) : evalLocalBin .uint .add rfl a 0 = some a := by
  rw [evalLocalBin_uint_add hA (Nat.two_pow_pos 256), if_pos (by omega)]
  rfl

example (a : Nat) (hA : a < 2 ^ 256) (h : 0 < a) :
    evalLocalBin .uint .add rfl (2 ^ 256 - a) a = none := by
  rw [evalLocalBin_uint_add (by omega) hA, if_neg (by omega)]

example (a : Nat) (hA : a < 2 ^ 256) (h : 0 < a) :
    evalLocalBin .uint .addW rfl (2 ^ 256 - a) a = some 0 := by
  rw [evalLocalBin_uint_addW (by omega) hA]
  congr 1
  omega

example (a : Nat) (hA : a < 2 ^ 256) (h : 0 < a) :
    evalLocalBin .uint .sub rfl 0 a = none := by
  rw [evalLocalBin_uint_sub (Nat.two_pow_pos 256) hA, if_neg (by omega)]

example (a : Nat) (hA : a < 2 ^ 256) (h : 0 < a) :
    evalLocalBin .uint .subW rfl 0 a = some (2 ^ 256 - a) := by
  rw [evalLocalBin_uint_subW (Nat.two_pow_pos 256) hA]
  congr 1
  omega

example (a : Nat) (hA : a < 2 ^ 256) : evalLocalBin .uint .div rfl a 0 = none := by
  rw [evalLocalBin_uint_div hA (Nat.two_pow_pos 256), if_pos rfl]

example (a : Nat) (hA : a < 2 ^ 256) : evalLocalBin .uint .mod rfl a 0 = none := by
  rw [evalLocalBin_uint_mod hA (Nat.two_pow_pos 256), if_pos rfl]

example : evalLocalBin .uint .mul rfl (2 ^ 128) (2 ^ 128) = none := by
  rw [evalLocalBin_uint_mul (by decide) (by decide), if_neg (by decide)]

example : evalLocalBin .uint .mulW rfl (2 ^ 128) (2 ^ 128) = some 0 := by
  rw [evalLocalBin_uint_mulW (by decide) (by decide)]

/-! Signed negation into a typed local frame. -/

private def intEnv (C : Contract) (H : HTy) (a b : PrimTy.int.Denote) :
    TEnv C H [.val .int, .val .int] := (a, b, ())

private def intWords (a b : PrimTy.int.Denote) (x : Nat) : Nat :=
  if x = 5 then WordLevel.PrimTy.word .int a else
  if x = 4 then WordLevel.PrimTy.word .int b else 17

private def intMachine (a b : PrimTy.int.Denote) : Evm.Machine :=
  { Evm.Machine.init with mem := fun x => ew (intWords a b x) }

private def intState (a b : PrimTy.int.Denote) : WState :=
  { locals := intWords a b, phys := physOf (intMachine a b) }

private theorem intRel (C : Contract) (H : HTy) (a b : PrimTy.int.Denote) :
    LocalRel 4 (intEnv C H a b) (intState a b) := by
  intro p i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k

private theorem intSim (a b : PrimTy.int.Denote) : SimB (intState a b) (intMachine a b) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  intro x
  change intWords a b x < 2 ^ 256
  unfold intWords
  split
  · exact WordLevel.PrimTy.word_lt .int a
  · split
    · exact WordLevel.PrimTy.word_lt .int b
    · decide

private def zeroInt : PrimTy.int.Denote := ⟨0, rfl⟩
private def sevenInt : PrimTy.int.Denote := ⟨7, rfl⟩
private theorem negSevenWord :
    WordLevel.PrimTy.word .int (⟨-7, by decide +kernel⟩ : PrimTy.int.Denote) = 2 ^ 256 - 7 := by
  decide +kernel

private def minInt : PrimTy.int.Denote := ⟨-((2 ^ 255 : Nat) : Int), by decide +kernel⟩

/-- Negating `7` stores the two's-complement word of `-7`, keeps an unrelated
cell, and leaves physical storage intact. -/
example (C : Contract) (H : HTy) :
    ∃ ws' m', runLocalNeg 5 4 (intState zeroInt sevenInt) = some ws' ∧
      Evm.run (localNegCode 5 4) (intMachine zeroInt sevenInt) = .ok m' 0 ∧
      ws'.locals 5 = 2 ^ 256 - 7 ∧ ws'.locals 0 = 17 ∧
      ws'.phys = (intState zeroInt sevenInt).phys ∧
      m'.store = (intMachine zeroInt sevenInt).store := by
  have h := local_neg_assign (intRel C H zeroInt sevenInt) (intSim zeroInt sevenInt)
    .here (.there .here)
  have he : UnOp.neg.evalT rfl
      (TEnv.get (.there .here : Idx [.val .int, .val .int] (.val .int))
        (intEnv C H zeroInt sevenInt)) = some ⟨-7, by decide +kernel⟩ := by
    change UnOp.neg.evalT rfl sevenInt = _
    decide +kernel
  rw [he] at h
  obtain ⟨ws', m', hw, hc, hl, _, hp, hs, _, ho⟩ := h
  exact ⟨ws', m', hw, hc, (hl .int .here).trans negSevenWord,
    (ho 0 (by decide +kernel)).1, hp, hs⟩

/-- Negating the minimum signed integer fails at both levels: no word state,
and the guarded EVM sequence reverts. -/
example (C : Contract) (H : HTy) :
    runLocalNeg 5 4 (intState zeroInt minInt) = none ∧
      Evm.run (localNegCode 5 4) (intMachine zeroInt minInt) = .revert := by
  have h := local_neg_assign (intRel C H zeroInt minInt) (intSim zeroInt minInt)
    .here (.there .here)
  have he : UnOp.neg.evalT rfl
      (TEnv.get (.there .here : Idx [.val .int, .val .int] (.val .int))
        (intEnv C H zeroInt minInt)) = none := by
    change UnOp.neg.evalT rfl minInt = none
    decide +kernel
  rw [he] at h
  exact h

/-- Checked signed subtraction overflows at the minimum, while the typed frame
stays related to the word and EVM states. -/
example (C : Contract) (H : HTy) :
    runLocalBin .int .sub rfl 5 4 5 (intState sevenInt minInt) = none ∧
      Evm.run (localBinCode .int .sub 5 4 5) (intMachine sevenInt minInt) = .revert := by
  have h := local_bin_assign (intRel C H sevenInt minInt) (intSim sevenInt minInt)
    (p := .int) (op := .sub) rfl (by decide +kernel) (by decide +kernel) rfl .here
    (.there .here) .here
  have he : BinOp.sub.evalT (p := .int) rfl
      (TEnv.get (.there .here : Idx [.val .int, .val .int] (.val .int)) (intEnv C H sevenInt minInt))
      (TEnv.get (.here : Idx [.val .int, .val .int] (.val .int)) (intEnv C H sevenInt minInt)) =
        none := by
    change BinOp.sub.evalT (p := .int) rfl minInt sevenInt = none
    decide +kernel
  rw [he] at h
  exact h

#guard_msgs (drop info) in #check @local_neg_assign
#guard_msgs (drop info) in #check @LocalRel.store
#guard_msgs (drop info) in #check @evalLocalBin_uint_add

#guard_msgs (drop info) in #check @local_bin_assign
#guard_msgs (drop info) in #check @local_set_run

end Solidity.Examples.WordLevel.LocalArithmetic
