import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic

/-! Execution of the cast captures used by unchecked power. Concrete syntax here
is not an elaborator receipt; producer binding remains a separate obligation. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

/-- The production shifted-modulus readback, including the full-word case. -/
def signedReadback {C : Contract} {Γ : Ctx} (bits : Nat)
    (word : Val C Γ .uint) : Val C Γ .int :=
  if h : bits < 256 then
    let half : Val C Γ .uint := .simple (.lit ((2^(bits-1) : Nat) : Int)
      (UnsignedNarrowing.modulus_range (bits-1) (by omega)))
    .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl word half)
        (.simple (.lit ((2^bits : Nat) : Int) (UnsignedNarrowing.modulus_range bits h)))) half)
  else .unop .toInt rfl rfl word

/-- The shifted residue is the signed representative at every admitted width. -/
theorem shifted_wrap (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (x : Int) :
    (SignedWidthCasts.ty bits valid).wrap x =
      (x + ((2^(bits-1) : Nat) : Int)) % ((2^bits : Nat) : Int) -
        ((2^(bits-1) : Nat) : Int) := by
  have hm : ((2^bits : Nat) : Int) = 2 * ((2^(bits-1) : Nat) : Int) := by
    rw [Source.two_pow_succ_pred (by omega : 1 ≤ bits), Int.natCast_mul]
    rfl
  have hp : (0 : Int) < ((2^(bits-1) : Nat) : Int) :=
    Int.ofNat_lt.mpr (Source.two_pow_pos _)
  have h0 := Int.emod_nonneg x (by omega : ((2^bits : Nat) : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by omega : (0 : Int) < ((2^bits : Nat) : Int))
  rw [SignedWidthCasts.wrap_eq,
    ← Int.emod_add_emod x ((2^bits : Nat) : Int) ((2^(bits-1) : Nat) : Int)]
  split
  · have low : (x % ((2^bits : Nat) : Int) + ((2^(bits-1) : Nat) : Int)) %
        ((2^bits : Nat) : Int) = x % ((2^bits : Nat) : Int) + ((2^(bits-1) : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [low]
    omega
  · have high : (x % ((2^bits : Nat) : Int) + ((2^(bits-1) : Nat) : Int)) %
        ((2^bits : Nat) : Int) = x % ((2^bits : Nat) : Int) +
          ((2^(bits-1) : Nat) : Int) - ((2^bits : Nat) : Int) := by
      rw [← Int.sub_emod_right (x % ((2^bits : Nat) : Int) + ((2^(bits-1) : Nat) : Int))
        ((2^bits : Nat) : Int)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [high]
    omega

/-- The production readback computes the existing signed representation, with
all word-wrap conversions discharged from the admitted width contract. -/
theorem signedReadback_run {C : Contract} {Γ : Ctx} (s : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (word : Val C Γ .uint) (x : Int)
    (hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi)
    (read : word.evalT s = .ok (integerValue .u256 x hx)) :
    (signedReadback bits word).evalT s = .ok
      (integerValue (SignedWidthCasts.ty bits valid)
        ((SignedWidthCasts.ty bits valid).wrap x)
        ((SignedWidthCasts.ty bits valid).wrap_mem x)) := by
  unfold signedReadback
  split
  · rename_i narrow
    let half := ((2^(bits-1) : Nat) : Int)
    let hhalf := UnsignedNarrowing.modulus_range (bits-1) (by omega : bits-1 < 256)
    let vhalf : Val C Γ .uint := .simple (.lit half hhalf)
    have added : (Val.binop .addW rfl rfl word vhalf).evalT s = .ok
        (integerValue .u256 (Source.IntTy.u256.wrap (x+half))
          (Source.IntTy.u256.wrap_mem (x+half))) := by
      rw [Val.evalT, read]
      change TRes.ofOpt (BinOp.evalT .addW rfl (integerValue .u256 x hx) ⟨half,hhalf⟩) = _
      rw [UnsignedAddition.word_add_eval]
      rfl
    let low : Val C Γ .uint := .binop .mod rfl rfl
      (.binop .addW rfl rfl word vhalf)
      (.simple (.lit ((2^bits : Nat) : Int) (UnsignedNarrowing.modulus_range bits narrow)))
    have lowrun : low.evalT s = .ok (integerValue (UnsignedNarrowing.ty bits valid)
        ((UnsignedNarrowing.ty bits valid).wrap (x+half))
        ((UnsignedNarrowing.ty bits valid).wrap_mem (x+half))) := by
      rw [Val.evalT, added]
      change TRes.ofOpt (BinOp.evalT .mod rfl
        (integerValue .u256 (Source.IntTy.u256.wrap (x+half)) (Source.IntTy.u256.wrap_mem _))
        (⟨((2^bits : Nat) : Int), UnsignedNarrowing.modulus_range bits narrow⟩ : PrimTy.uint.Denote)) = _
      rw [UnsignedNarrowing.mod_word_eval bits valid narrow]
      rfl
    have subtracted : (Val.binop .subW rfl rfl low vhalf).evalT s = .ok
        (integerValue .u256 (Source.IntTy.u256.wrap
          ((UnsignedNarrowing.ty bits valid).wrap (x+half)-half))
          (Source.IntTy.u256.wrap_mem _)) := by
      rw [Val.evalT, lowrun]
      change TRes.ofOpt (BinOp.evalT .subW rfl
        (integerValue (UnsignedNarrowing.ty bits valid) ((UnsignedNarrowing.ty bits valid).wrap (x+half))
          ((UnsignedNarrowing.ty bits valid).wrap_mem _)) (⟨half,hhalf⟩ : PrimTy.uint.Denote)) = _
      rw [UnsignedNarrowing.word_sub_eval]
      rfl
    have result := WordCasts.to_int_run s _ _ (Source.IntTy.u256.wrap_mem _) subtracted
    have shifted : (UnsignedNarrowing.ty bits valid).wrap (x+half)-half =
        (SignedWidthCasts.ty bits valid).wrap x := by
      rw [UnsignedNarrowing.wrap_eq, shifted_wrap]
    simpa only [shifted, SignedWordSubtraction.wrap_word,
      SignedWordSubtraction.wrap_of_range _ (SignedWidthCasts.word_range bits valid _
        ((SignedWidthCasts.ty bits valid).wrap_mem x))] using result
  · have eq : bits = 256 := by omega
    subst bits
    exact WordCasts.to_int_run s word x hx read

/-- Both captures remain in the returned context; the destination may alias
any caller slot with its type. Binder names do not affect intrinsic freshness. -/
def signedPrefix {C : Contract} {Γ : Ctx} (bits : Nat) (baseName resultName : Var)
    (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint) :
    Prog C Γ (.val .int :: .val .uint :: Γ) :=
  .cons (.declLocal .uint baseName (some (.unop .toUint rfl rfl base)))
    (.cons (.declLocal .int resultName (some (signedReadback bits
      (.binop .powW rfl rfl (.simple (.local .here)) exponent))))
      (.cons (.assignLocal (.there (.there dest)) (.simple (.local .here))) .nil))

/-- Exact execution, including the first failing cast, power or readback. This
identity retains complete states and performs the destination write last. -/
theorem signedPrefix_run {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (baseName resultName : Var) (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint) :
    (signedPrefix bits baseName resultName dest base exponent).run s =
      (do
        let word ← (Val.unop .toUint rfl rfl base).evalT s
        let value ← (signedReadback bits
          (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
            (s.push (t := .val .uint) word)
        pure (⟨((s.setLocal dest value).push (t := .val .uint) word).push
          (t := .val .int) value, List.prefix_refl _⟩ :
          Out C s.H (.val .int :: .val .uint :: Γ))) := by
  change TRun.seq (TRun.declLocal .uint (some (.unop .toUint rfl rfl base)))
    (TRun.seq (TRun.declLocal .int (some (signedReadback bits
      (.binop .powW rfl rfl (.simple (.local .here)) exponent))))
      (TRun.seq (TRun.assignLocal (.there (.there dest)) (.simple (.local .here))) TRun.nil)) s = _
  cases first : (Val.unop .toUint rfl rfl base).evalT s with
  | error e => simp only [TRun.seq, TRun.declLocal, first]; rfl
  | ok word =>
    cases second : (signedReadback bits
      (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
        (s.push (t := .val .uint) word) with
    | error e => simp only [TRun.seq, TRun.declLocal, first, second, bind, Except.bind, pure, Except.pure]; rfl
    | ok value => simp only [TRun.seq, TRun.declLocal, first, second, bind, Except.bind, pure, Except.pure]; rfl

/-- A failing base expression stops before the exponent or destination write. -/
theorem signedPrefix_base_error {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (baseName resultName : Var) (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint) (e : THalt)
    (failed : base.evalT s = .error e) :
    (signedPrefix bits baseName resultName dest base exponent).run s = .error e := by
  rw [signedPrefix_run, Val.evalT, failed]
  rfl

/-- A failing power/readback propagates its exact halt after the base capture. -/
theorem signedPrefix_result_error {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (baseName resultName : Var) (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint) (word : PrimTy.uint.Denote) (e : THalt)
    (captured : (Val.unop .toUint rfl rfl base).evalT s = .ok word)
    (failed : (signedReadback bits
      (.binop .powW rfl rfl (.simple (.local .here)) exponent)).evalT
        (s.push (t := .val .uint) word) = .error e) :
    (signedPrefix bits baseName resultName dest base exponent).run s = .error e := by
  rw [signedPrefix_run, captured]
  simp only [bind, Except.bind, failed]

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport
