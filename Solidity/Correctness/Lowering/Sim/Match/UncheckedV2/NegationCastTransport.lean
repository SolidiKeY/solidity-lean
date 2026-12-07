import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Lowering.V07.SignedNegation
import Solidity.Lowering.V07.UnsignedAddition
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Semantics.RunFuel

/-! Execution of the retained unsigned and signed captures for unchecked
negation. This module does not claim public elaboration or producer selection. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.NegationCastTransport
open Solidity.Lowering.V07

/-- `uint(operand)`, retained as the first fresh local. -/
def uintCapture {C : Contract} {Γ : Ctx} (operand : Val C Γ .int) :
    Stmt C Γ (.val .uint :: Γ) :=
  .declLocal .uint (.user "neg_uint") (some (.unop .toUint rfl rfl operand))

/-- `intN(0 -% word)`, retained as the second fresh local. -/
def signedCapture {C : Contract} {Γ : Ctx} (bits : Nat) :
    Stmt C (.val .uint :: Γ) (.val .int :: .val .uint :: Γ) :=
  .declLocal .int (.user "neg_signed") (some (UncheckedEntryV2.signedWord bits
    (.binop .subW rfl rfl (.simple (.lit 0 (by decide))) (.simple (.local .here)))))

/-- Both captures remain live until the destination assignment finishes. -/
def sequence {C : Contract} {Γ : Ctx} (bits : Nat)
    (out : Idx Γ (.val .int)) (operand : Val C Γ .int) :
    Prog C Γ (.val .int :: .val .uint :: Γ) :=
  .cons (uintCapture operand) (.cons (signedCapture bits)
    (.cons (.assignLocal (.there (.there out)) (.simple (.local .here))) .nil))

/-- Scope exit removes exactly the two scratch bindings. -/
def program {C : Contract} {Γ : Ctx} (bits : Nat)
    (out : Idx Γ (.val .int)) (operand : Val C Γ .int) : Prog C Γ Γ :=
  .cons (.block (sequence bits out operand)) .nil

/-- Exact heterogeneous execution, including either cast's error. No desired
run equation is a premise; the declarations and assignment are executed. -/
theorem sequence_run {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (out : Idx Γ (.val .int)) (operand : Val C Γ .int) (fuel : Nat) :
    (sequence bits out operand).runF fuel s = (do
      let u ← (Val.unop .toUint rfl rfl operand).evalT s
      let z ← (UncheckedEntryV2.signedWord bits
        (.binop .subW rfl rfl (.simple (.lit 0 (by decide)))
          (.simple (.local .here)))).evalT (s.push (t := .val .uint) u)
      pure (⟨((s.push (t := .val .uint) u).push (t := .val .int) z).setLocal
        (.there (.there out)) z, List.prefix_refl _⟩ :
        Out C s.H (.val .int :: .val .uint :: Γ))) := by
  cases first : (Val.unop .toUint rfl rfl operand).evalT s with
  | error e =>
    simp only [sequence, uintCapture, signedCapture, Prog.runF,
      TRun.seq, TRun.declLocal, first, bind, Except.bind]
  | ok u =>
    cases second : (UncheckedEntryV2.signedWord bits
      (.binop .subW rfl rfl (.simple (.lit 0 (by decide)))
        (.simple (.local .here)))).evalT (s.push (t := .val .uint) u) <;>
      simp only [sequence, uintCapture, signedCapture, Prog.runF,
        TRun.seq, TRun.declLocal, TRun.assignLocal, TRun.nil, first,
        bind, pure, Except.pure, Except.bind, Except.map, second] <;> rfl

/-- The scoped sequence propagates errors and restores every caller local
except the destination; all global fields and the heap are unchanged. -/
theorem program_run {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (out : Idx Γ (.val .int)) (operand : Val C Γ .int) (fuel : Nat) :
    (program bits out operand).runF fuel s = (do
      let u ← (Val.unop .toUint rfl rfl operand).evalT s
      let z ← (UncheckedEntryV2.signedWord bits
        (.binop .subW rfl rfl (.simple (.lit 0 (by decide)))
          (.simple (.local .here)))).evalT (s.push (t := .val .uint) u)
      pure (⟨s.setLocal out z, List.prefix_refl _⟩ : Out C s.H Γ)) := by
  cases first : (Val.unop .toUint rfl rfl operand).evalT s with
  | error e =>
    simp only [program, sequence, uintCapture, signedCapture, Prog.runF,
      TRun.seq, TRun.block, TRun.declLocal, first, bind, Except.bind, Except.map]
  | ok u =>
    cases second : (UncheckedEntryV2.signedWord bits
      (.binop .subW rfl rfl (.simple (.lit 0 (by decide)))
        (.simple (.local .here)))).evalT (s.push (t := .val .uint) u) <;>
      simp only [program, sequence, uintCapture, signedCapture, Prog.runF,
        TRun.seq, TRun.block, TRun.declLocal, TRun.assignLocal, TRun.nil, first,
        bind, pure, Except.pure, Except.bind, Except.map, second] <;> rfl

/-- The producer's shift/modulus/subtraction cast agrees with signed wrapping. -/
theorem signedWord_run {C : Contract} {Γ : Ctx} (s : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (v : Val C Γ .uint) (x : Int)
    (hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi)
    (read : v.evalT s = .ok (integerValue .u256 x hx)) :
    (UncheckedEntryV2.signedWord bits v).evalT s =
      .ok (integerValue (SignedWidthCasts.ty bits valid)
        ((SignedWidthCasts.ty bits valid).wrap x)
        ((SignedWidthCasts.ty bits valid).wrap_mem x)) := by
  by_cases narrow : bits < 256
  · let h : Int := (2 ^ (bits - 1) : Nat)
    have hr : PrimTy.uint.inRange h = true :=
      UnsignedNarrowing.modulus_range (bits - 1) (by omega)
    let half : Val C Γ .uint := .simple (.lit h hr)
    let a := Val.binop .addW rfl rfl v half
    have added : a.evalT s = .ok (integerValue .u256
        (Source.IntTy.u256.wrap (x+h)) (Source.IntTy.u256.wrap_mem (x+h))) := by
      change (do let xv ← v.evalT s; let yv ← half.evalT s
                 TRes.ofOpt (BinOp.evalT .addW rfl xv yv)) = _
      rw [read]
      change TRes.ofOpt (BinOp.evalT .addW rfl (integerValue .u256 x hx) ⟨h,hr⟩) = _
      rw [UnsignedAddition.word_add_eval]
      rfl
    let q := (UnsignedNarrowing.ty bits valid).wrap (x+h)
    have reduced : (UncheckedEntryV2.lowWord bits a).evalT s =
        .ok (integerValue (UnsignedNarrowing.ty bits valid) q
          ((UnsignedNarrowing.ty bits valid).wrap_mem (x+h))) := by
      simp only [UncheckedEntryV2.lowWord, dif_pos narrow]
      rw [Val.evalT, added]
      change TRes.ofOpt (BinOp.evalT .mod rfl _ _) = _
      simp only [Simple.evalT, PrimTy.ofLit]
      rw [UnsignedNarrowing.mod_word_eval bits valid narrow]
      rfl
    let w := Val.binop .subW rfl rfl (UncheckedEntryV2.lowWord bits a) half
    have subtracted : w.evalT s = .ok (integerValue .u256
        (Source.IntTy.u256.wrap (q-h)) (Source.IntTy.u256.wrap_mem (q-h))) := by
      change (do let xv ← (UncheckedEntryV2.lowWord bits a).evalT s
                 let yv ← half.evalT s
                 TRes.ofOpt (BinOp.evalT .subW rfl xv yv)) = _
      rw [reduced]
      change TRes.ofOpt (BinOp.evalT .subW (p := .uint) rfl _ ⟨h,hr⟩) = _
      rw [UnsignedNarrowing.word_sub_eval]
      rfl
    have casted := WordCasts.to_int_run s w _ (Source.IntTy.u256.wrap_mem (q-h)) subtracted
    have arithmetic : q-h = (SignedWidthCasts.ty bits valid).wrap x :=
      (Total.Decode.Casts.signed_value (by omega : 1 ≤ bits) x).symm
    have canonical := SignedWordSubtraction.wrap_of_range _
      (SignedWidthCasts.word_range bits valid _ ((SignedWidthCasts.ty bits valid).wrap_mem x))
    simpa only [UncheckedEntryV2.signedWord, dif_pos narrow,
      SignedWordSubtraction.wrap_word, arithmetic, canonical] using casted
  · have full : bits = 256 := by omega
    subst bits
    simpa only [UncheckedEntryV2.signedWord, Nat.lt_irrefl, dif_neg] using
      WordCasts.to_int_run s v x hx read

/-- Wrapping a word before signed narrowing does not change its low bits. -/
theorem wrap_uint (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (x : Int) : (SignedWidthCasts.ty bits valid).wrap (Source.IntTy.u256.wrap x) =
      (SignedWidthCasts.ty bits valid).wrap x := by
  have residue : Source.IntTy.u256.wrap x % ((2^bits : Nat) : Int) =
      x % ((2^bits : Nat) : Int) :=
    UnsignedNarrowing.word_then_narrow bits valid.2.2 x
  simp only [SignedWidthCasts.wrap_eq, residue]

/-- The actual two captures return wrapped negation at every supported signed
width, including the minimum value. Operand/destination aliasing is unrestricted. -/
theorem wrapped_run {C : Contract} {Γ : Ctx} (s : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (out : Idx Γ (.val .int)) (operand : Val C Γ .int) (x : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : operand.evalT s = .ok (integerValue (SignedWidthCasts.ty bits valid) x hx))
    (fuel : Nat) :
    (program bits out operand).runF fuel s =
      .ok (⟨s.setLocal out (integerValue (SignedWidthCasts.ty bits valid)
        ((SignedWidthCasts.ty bits valid).wrap (-x))
        ((SignedWidthCasts.ty bits valid).wrap_mem (-x))), List.prefix_refl _⟩ : Out C s.H Γ) := by
  have first := WordCasts.to_uint_run s operand x
    (SignedWidthCasts.word_range bits valid x hx) read
  let u := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
  let mid := s.push (t := .val .uint) u
  let word : Val C (.val .uint :: Γ) .uint :=
    .binop .subW rfl rfl (.simple (.lit 0 (by decide))) (.simple (.local .here))
  have subtracted : word.evalT mid = .ok (integerValue .u256
      (Source.IntTy.u256.wrap (0 - Source.IntTy.u256.wrap x))
      (Source.IntTy.u256.wrap_mem (0 - Source.IntTy.u256.wrap x))) := by
    change TRes.ofOpt (BinOp.evalT .subW (p := .uint) rfl ⟨0, by decide⟩ u) = _
    rw [UnsignedNarrowing.word_sub_eval]
    rfl
  have second := signedWord_run mid bits valid word _
    (Source.IntTy.u256.wrap_mem (0 - Source.IntTy.u256.wrap x)) subtracted
  have arithmetic : Source.IntTy.u256.wrap (0 - Source.IntTy.u256.wrap x) =
      Source.IntTy.u256.wrap (-x) := by
    simpa only [Source.IntTy.u256, Source.IntTy.wrap, Source.wrapBits,
      Bool.false_eq_true, false_and, if_false, Int.zero_emod, Int.zero_sub] using
      SignedWordSubtraction.unsigned_sub_wrap 0 x
  rw [program_run, first]
  change (do let z ← (UncheckedEntryV2.signedWord bits word).evalT mid
             pure (⟨s.setLocal out z, List.prefix_refl _⟩ : Out C s.H Γ)) = _
  rw [second]
  simp only [arithmetic, wrap_uint]
  rfl


/-- The retained sequence transports the existing signed-negation arithmetic
result. Its program remains the two declarations, assignment and scope exit. -/
theorem negation_transport {C : Contract} {Γ : Ctx} (s : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (out : Idx Γ (.val .int)) (operand : Val C Γ .int) (x : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty bits valid).hi)
    (read : operand.evalT s = .ok (integerValue (SignedWidthCasts.ty bits valid) x hx))
    (fuel : Nat) :
    (program bits out operand).runF fuel s = (do
      let z ← (SignedNegation.negValue bits operand).evalT s
      pure (⟨s.setLocal out z, List.prefix_refl _⟩ : Out C s.H Γ)) := by
  rw [wrapped_run s bits valid out operand x hx read fuel,
    SignedNegation.value_run bits valid s operand x hx read]
  rfl

#print axioms negation_transport
#print axioms sequence_run
#print axioms program_run
#print axioms signedWord_run
#print axioms wrap_uint
#print axioms wrapped_run

end Solidity.Correctness.Lowering.Sim.UncheckedV2.NegationCastTransport
