import Solidity.WordLevel.Extension.LocalSequence

/-! Sequences over a frame `(T x, T y)`, at cells 5 and 4 above base 4: a swap by three
arithmetic steps, an overflow in the second step, and the typed run of a signed negation. -/
namespace Solidity.Examples.WordLevel.LocalSequence

open Solidity.WordLevel

private abbrev Frame (p : PrimTy) : Ctx := [.val p, .val p]
private def x {p : PrimTy} : Idx (Frame p) (.val p) := .here
private def y {p : PrimTy} : Idx (Frame p) (.val p) := .there .here
private def bin {p : PrimTy} (op : BinOp) (dst : Idx (Frame p) (.val (op.ret p)))
    (lhs rhs : Idx (Frame p) (.val p)) (hop : Evm.binInFrag op p = true := by rfl)
    (hand : op ≠ .and := by decide) (hor : op ≠ .or := by decide)
    (hacc : op.accepts p = true := by rfl) : LocalStep (Frame p) :=
  .bin hop hand hor hacc dst lhs rhs
private def uint (n : Nat) (h : n < 2 ^ 256 := by decide) : PrimTy.uint.Denote := uintOfWord n h

/-- `x = x + y; y = x - y; x = x - y;`: every destination is also an operand. -/
def swap : LocalSeq (Frame .uint) := [bin .add x x y, bin .sub y x y, bin .sub x x y]

theorem swap_typed (C : Contract) (H : HTy) :
    swap.typedRun (C := C) (H := H) (uint 7, uint 9, ()) = some (uint 9, uint 7, ()) := rfl

/-- `x = x - y; x = x + x; y = y + y;` -/
def overflow : LocalSeq (Frame .uint) := [bin .sub x x y, bin .add x x x, bin .add y y y]

/-- From `x = 2^256 - 1, y = 1` the first step succeeds and the second overflows. -/
theorem overflow_typed (C : Contract) (H : HTy) :
    LocalSeq.typedRun (C := C) (H := H) (overflow.take 1) (uint (2 ^ 256 - 1), uint 1, ()) =
        some (uint (2 ^ 256 - 2), uint 1, ()) ∧
      LocalSeq.typedRun (C := C) (H := H) (overflow.take 2)
        (uint (2 ^ 256 - 1), uint 1, ()) = none ∧
      overflow.typedRun (C := C) (H := H) (uint (2 ^ 256 - 1), uint 1, ()) = none :=
  ⟨rfl, rfl, rfl⟩

/-- `x = -y; y = x + y;` -/
def cancel : LocalSeq (Frame .int) := [.neg x y, bin .add y x y]

theorem cancel_typed (C : Contract) (H : HTy) :
    cancel.typedRun (C := C) (H := H) (⟨0, rfl⟩, ⟨7, rfl⟩, ()) = some (⟨-7, rfl⟩, ⟨0, rfl⟩, ()) :=
  rfl

/-! The word and EVM executions, from a frame whose other cells hold 17. -/

private def words (a b : Nat) (c : Nat) : Nat := if c = 5 then a else if c = 4 then b else 17
private def machine (a b : Nat) : Evm.Machine :=
  { Evm.Machine.init with mem := fun c => ew (words a b c) }
private def state (a b : Nat) : WState := ⟨words a b, physOf (machine a b)⟩

private theorem related (C : Contract) (H : HTy) {p : PrimTy} (a b : p.Denote) :
    LocalRel (C := C) (H := H) (Γ := Frame p) 4 (a, b, ())
      (state (PrimTy.word p a) (PrimTy.word p b)) := by
  intro q i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k

private theorem sim {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SimB (state a b) (machine a b) := by
  refine ⟨rfl, fun _ => rfl, fun c => ?_⟩
  change words a b c < 2 ^ 256
  unfold words
  split
  · exact ha
  · split
    · exact hb
    · decide

/-- The swap ends with `x = 9, y = 7`; the other cells, storage and the stack are kept. -/
example (C : Contract) :
    ∃ ws' m', swap.wordRun 4 (state 7 9) = some ws' ∧
      Evm.run (swap.code 4) (machine 7 9) = .ok m' 0 ∧
      ws'.locals 5 = 9 ∧ ws'.locals 4 = 7 ∧ m'.mem 5 = ew 9 ∧ m'.mem 4 = ew 7 ∧
      (∀ c, c ≠ 5 → c ≠ 4 → ws'.locals c = 17 ∧ m'.mem c = ew 17) ∧
      ws'.phys = (state 7 9).phys ∧ m'.store = (machine 7 9).store ∧ m'.stack = [] := by
  have h := swap.simulates (related C [] (uint 7) (uint 9)) (sim (by decide) (by decide))
  rw [swap_typed] at h
  obtain ⟨ws', m', hw, he, hl, hm, hp, hs, hk, hf⟩ := h
  have h5 : ws'.locals 5 = 9 := hl .uint x
  have h4 : ws'.locals 4 = 7 := hl .uint y
  refine ⟨ws', m', hw, he, h5, h4, h5 ▸ hm.locals 5, h4 ▸ hm.locals 4,
    fun c hc5 hc4 => ?_, hp, hs, hk⟩
  have hc : words 7 9 c = 17 := by rw [words, if_neg hc5, if_neg hc4]
  have := hf c (by
    intro s hs
    simp only [swap, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> assumption)
  exact ⟨this.1.trans hc, this.2.trans (congrArg ew hc)⟩

/-- The overflow in the second step fails the word run and reverts the EVM code. -/
example (C : Contract) :
    overflow.wordRun 4 (state (2 ^ 256 - 1) 1) = none ∧
      Evm.run (overflow.code 4) (machine (2 ^ 256 - 1) 1) = .revert := by
  have h := overflow.simulates (related C [] (uint (2 ^ 256 - 1)) (uint 1))
    (sim (by decide) (by decide))
  rwa [(overflow_typed C []).2.2] at h

/-- info: 'Solidity.WordLevel.LocalSeq.simulates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LocalSeq.simulates
/-- info: 'Solidity.WordLevel.LocalSeq.all_or_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LocalSeq.all_or_revert
/-- info: 'Solidity.WordLevel.LocalSeq.typedRun_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LocalSeq.typedRun_frame
/-- info: 'Solidity.WordLevel.LocalSeq.code_append_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LocalSeq.code_append_run
/-- info: 'Solidity.WordLevel.LocalSeq.typedRun_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LocalSeq.typedRun_append
/-- info: 'Solidity.WordLevel.LocalSeq.wordRun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LocalSeq.wordRun_append

end Solidity.Examples.WordLevel.LocalSequence
