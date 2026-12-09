import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.Unsigned
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.SignedNarrow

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

/-- Modular exponentiation commutes with the word conversion of the base. -/
private theorem power_residue (x modulus : Int) (n : Nat) :
    (x % modulus)^n % modulus = x^n % modulus := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((x%modulus)^n * (x%modulus)) % modulus = (x^n*x) % modulus
    rw [Int.mul_emod ((x%modulus)^n) (x%modulus) modulus,
      Int.mul_emod (x^n) x modulus, ih, Int.emod_emod]

/-- Typed power executes through the two actual signed captures for every
admitted base/exponent width. No destination/base/exponent exclusion is needed. -/
theorem signedPrefix_power_run {E : Source.Env} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (s : State C Γ)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (baseName resultName : Var) (dest base : Idx Γ (.val .int))
    (exponent : Idx Γ (.val .uint)) (x y : Int)
    (hx : (SignedWidthCasts.ty width widthValid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : TEnv.get base s.env = integerValue (SignedWidthCasts.ty width widthValid) x hx)
    (hb : TEnv.get exponent s.env = integerValue (UnsignedNarrowing.ty bits valid) y hy) :
    let t := SignedWidthCasts.ty width widthValid
    let word := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
    let result := integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat))
    (signedPrefix width baseName resultName dest (.simple (.local base))
      (.simple (.local (.there exponent)))).run s =
      .ok (⟨((s.setLocal dest result).push (t := .val .uint) word).push
        (t := .val .int) result, List.prefix_refl _⟩) := by
  let wx := Source.IntTy.u256.wrap x
  let hwx := Source.IntTy.u256.wrap_mem x
  let word := integerValue .u256 wx hwx
  let reached := s.push (t := .val .uint) word
  have captured := WordCasts.to_uint_run s (.simple (.local base)) x
    (SignedWidthCasts.word_range width widthValid x hx) (congrArg Except.ok ha)
  let fake : Source.EMState E [.int .u256, .int (UnsignedNarrowing.ty bits valid)] :=
    (.cons (.int wx hwx) (.cons (.int y hy) .nil), st)
  have arithmetic := (TypedPower.transport G F 0 fake reached .u256 bits valid
    .here (.there .here) .here (.there exponent) wx y hwx hy rfl rfl rfl hb).2.1
  change (Val.binop .powW rfl rfl (.simple (.local .here))
    (.simple (.local (.there exponent)))).evalT reached =
      .ok (integerValue .u256 (Source.IntTy.u256.wrap (wx^y.toNat))
        (Source.IntTy.u256.wrap_mem (wx^y.toNat))) at arithmetic
  have canonical : Source.IntTy.u256.wrap (wx^y.toNat) =
      Source.IntTy.u256.wrap (x^y.toNat) := power_residue x Semantics.uintBound y.toNat
  have raw : (Val.binop .powW rfl rfl (.simple (.local .here))
    (.simple (.local (.there exponent)))).evalT reached =
      .ok (integerValue .u256 (Source.IntTy.u256.wrap (x^y.toNat))
        (Source.IntTy.u256.wrap_mem (x^y.toNat))) := by
    simpa only [canonical] using arithmetic
  have restored := signedReadback_run reached width widthValid _ _
    (Source.IntTy.u256.wrap_mem (x^y.toNat)) raw
  have narrowed : (SignedWidthCasts.ty width widthValid).wrap
      (Source.IntTy.u256.wrap (x^y.toNat)) =
        (SignedWidthCasts.ty width widthValid).wrap (x^y.toNat) := by
    rw [SignedWidthCasts.wrap_eq, SignedWidthCasts.wrap_eq]
    have residue : Source.IntTy.u256.wrap (x^y.toNat) % ((2^width : Nat) : Int) =
        (x^y.toNat) % ((2^width : Nat) : Int) :=
      UnsignedNarrowing.word_then_narrow width widthValid.2.2 _
    rw [residue]
  simp only [narrowed] at restored
  rw [signedPrefix_run, captured]
  simp only [bind, Except.bind]
  rw [restored]
  rfl

/-- Existing final correspondence lifts through two intrinsic fresh capture
slots without adding source locals or changing any global/frame observation. -/
theorem final_captures {E : Source.Env} {srcΓ : Source.RCtx} {C : Contract}
    {Γ : Ctx} {H : HTy} (m : ContextMap srcΓ Γ) (s : State C Γ)
    (ext : H <+: s.H) (word : PrimTy.uint.Denote) (value : PrimTy.int.Denote)
    (src : Except Source.Halt (Source.Out E.layout srcΓ srcΓ) ×
      (Source.Locals E.layout [] × Source.St E))
    (matched : diagramV3.Final m .refl src (.ok ⟨s, ext⟩)) :
    diagramV3.Final m (.drop (.drop .refl)) src
      (.ok ⟨(s.push (t := .val .uint) word).push (t := .val .int) value, ext⟩) := by
  have lift (ls : Source.Locals E.layout srcΓ)
      (related : m.Related (fun τ u => diagramV3.valRel τ u) ls s.env) :
      (m.wk (.drop (.drop .refl))).Related (fun τ u => diagramV3.valRel τ u) ls
        ((s.push (t := .val .uint) word).push (t := .val .int) value).env := by
    intro τ i
    change diagramV3.valRel τ (m.slot i).1 (ls.get i)
      (TEnv.get ((m.slot i).2.wk (.drop (.drop .refl))) ((value, word, s.env) : TEnv C s.H (.val .int :: .val .uint :: Γ)))
    simpa only [Idx.wk, Idx.wk_refl] using related i
  cases h : src.1 with
  | error e => simp only [Solidity.Goals.Shrink.Lowering.Diagram.Final, h] at matched
  | ok out =>
    cases out <;>
      simp only [Solidity.Goals.Shrink.Lowering.Diagram.Final, h, ContextMap.wk_identity] at matched ⊢
    all_goals first | exact ⟨lift _ matched.1, matched.2⟩ | exact matched

/-- Transport the existing converted Source-power theorem through the two
actual captures, retaining its forward, backward and stability obligations. -/
theorem signed_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int (SignedWidthCasts.ty width widthValid)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .int, out⟩)
    (baseMap : m.slot a = ⟨.val .int, input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty width widthValid))
      (.int (SignedWidthCasts.ty width widthValid)))
    (x y : Int) (hx : (SignedWidthCasts.ty width widthValid).lo ≤ x ∧
      x ≤ (SignedWidthCasts.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (baseName resultName : Var) :
    let t := SignedWidthCasts.ty width widthValid
    let run := fun n => (Source.execS G F n nps ph
      (convertedPowerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
    let program := signedPrefix (C := C) width baseName resultName out (.simple (.local input))
      (.simple (.local (.there exponent)))
    (∀ n, (run n).1 ≠ .error .timeout → diagramV3.Final m (.drop (.drop .refl))
      (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge → ∃ j,
      diagramV3.Final m (.drop (.drop .refl)) (run j) (program.runF n tgt)) ∧
    Solidity.Goals.Shrink.Lowering.FrameRel G F
      (((tgt.setLocal out (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _))).push
        (t := .val .uint) (integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))).push
        (t := .val .int) (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _))) := by
  let t := SignedWidthCasts.ty width widthValid
  let tv := integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem (x^y.toNat))
  let word := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
  let bare : Prog C Γ Γ := .cons (.assignLocal out
    (TypedPower.value t (.simple (.local input)) (.simple (.local exponent)))) .nil
  have base := converted_power_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    t bits valid dest a b out input exponent destMap baseMap exponentMap h x y hx hy readA readB bare rfl
  have ha := (integerFamily m src.1 tgt.env related t (fun _ : Unit => a)
    (fun _ => input) (fun _ => baseMap)).read () x hx readA
  have hb := (integerFamily m src.1 tgt.env related (UnsignedNarrowing.ty bits valid)
    (fun _ : Unit => b) (fun _ => exponent) (fun _ => exponentMap)).read () y hy readB
  have value := (TypedPower.transport G F 0 src tgt t bits valid a b input exponent
    x y hx hy readA readB ha hb).2.1
  have bareRun (n : Nat) : bare.runF n tgt =
      .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
    have assigned : (Stmt.assignLocal out
        (TypedPower.value t (.simple (.local input)) (.simple (.local exponent)))).run tgt =
        .ok (⟨tgt.setLocal out tv, List.prefix_refl _⟩ : Out C tgt.H Γ) := by
      change (do let v ← (TypedPower.value t (.simple (.local input))
                   (.simple (.local exponent))).evalT tgt
                 pure (⟨tgt.setLocal out v, List.prefix_refl _⟩ : Out C tgt.H Γ)) = _
      rw [value]
      rfl
    change bare.run tgt = _
    rw [Prog.run_cons_ok assigned, Prog.run_nil]
    rfl
  let program := signedPrefix (C := C) width baseName resultName out (.simple (.local input))
    (.simple (.local (.there exponent)))
  have actualRun (n : Nat) : program.runF n tgt = .ok
      (⟨((tgt.setLocal out tv).push (t := .val .uint) word).push (t := .val .int) tv,
        List.prefix_refl _⟩ : Out C tgt.H (.val .int :: .val .uint :: Γ)) := by
    change program.run tgt = _
    exact signedPrefix_power_run G F src.2 tgt width widthValid bits valid
      baseName resultName out input exponent x y hx hy ha hb
  refine ⟨?_, base.2.1, ?_, frame⟩
  · intro n done
    have matched := base.1 n done
    rw [bareRun] at matched
    change diagramV3.Final m (.drop (.drop .refl)) _ (program.runF _ tgt)
    rw [actualRun]
    exact final_captures m _ _ word tv _ matched
  · intro n _
    obtain ⟨j, matched⟩ := base.2.2.1 n (by rw [bareRun]; intro bad; cases bad)
    rw [bareRun] at matched
    refine ⟨j, ?_⟩
    change diagramV3.Final m (.drop (.drop .refl)) _ (program.runF n tgt)
    rw [actualRun]
    exact final_captures m _ _ word tv _ matched

/-- The unsigned route introduces no captures; the signed route keeps both. -/
def captureCtx (t : Source.IntTy) (Γ : Ctx) : Ctx :=
  if t.signed then .val .int :: .val .uint :: Γ else Γ

def captureEmb (t : Source.IntTy) (Γ : Ctx) : Thin Γ (captureCtx t Γ) :=
  match t with
  | ⟨false, _, _⟩ => .refl
  | ⟨true, _, _⟩ => .drop (.drop .refl)

/-- Common concrete execution syntax, with no public producer-equation claim. -/
def captureProgram {C : Contract} {Γ : Ctx} (t : Source.IntTy) (baseName resultName : Var)
    (out input : Idx Γ (.val (integerPrim t))) (exponent : Idx Γ (.val .uint)) :
    Prog C Γ (captureCtx t Γ) :=
  match t with
  | ⟨false, width, valid⟩ => .cons (.assignLocal out
      (TypedPower.value ⟨false, width, valid⟩ (.simple (.local input)) (.simple (.local exponent)))) .nil
  | ⟨true, width, _⟩ => signedPrefix width baseName resultName out
      (.simple (.local input)) (.simple (.local (.there exponent)))

/-- Both routes transport the existing arithmetic simulation, without a
singleton-output hypothesis. The signed route uses the enlarged context. -/
theorem simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int t)) (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val (integerPrim t))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (baseMap : m.slot a = ⟨.val (integerPrim t), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (baseName resultName : Var) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedPowerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
    let program := captureProgram t baseName resultName out input exponent
    (∀ n, (run n).1 ≠ .error .timeout → diagramV3.Final m (captureEmb t Γ)
      (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge → ∃ j,
      diagramV3.Final m (captureEmb t Γ) (run j) (program.runF n tgt)) := by
  obtain ⟨sign, width, widthValid⟩ := t
  cases sign with
  | false =>
    have result := converted_power_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
      ⟨false, width, widthValid⟩ bits valid dest a b out input exponent destMap baseMap exponentMap
      h x y hx hy readA readB (captureProgram _ baseName resultName out input exponent) rfl
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  | true =>
    have result := signed_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
      width widthValid bits valid dest a b out input exponent destMap baseMap exponentMap
      h x y hx hy readA readB baseName resultName
    exact ⟨result.1, result.2.1, result.2.2.1⟩

/-- The original context map places every caller slot beyond both captures;
no name-distinctness or alias exclusion premise is added. -/
theorem captures_fresh {srcΓ : Source.RCtx} {Γ : Ctx} {τ : Source.STy}
    (m : ContextMap srcΓ Γ) (i : Source.Idx srcΓ τ) :
    2 ≤ ((m.wk (Thin.drop (t := .val .int) (Thin.drop (t := .val .uint) .refl))).slot i).2.toNat := by
  change 2 ≤ ((m.slot i).2.wk (.drop (.drop .refl))).toNat
  simp only [Idx.wk, Idx.toNat]
  omega

/-! ### Joint composition

The unsigned and narrow-signed child exports are consumed as landed. The
signed256 child imports this module and cannot be imported here; its route
is covered by the width-uniform laws above. -/

/-- Complete outcome of the common program: the destination write and, on the
signed route, both retained captures. `x` is the base and `n` the exponent. -/
def captureOut {C : Contract} {Γ : Ctx} (t : Source.IntTy) (s : State C Γ)
    (out : Idx Γ (.val (integerPrim t))) (x : Int) (n : Nat) : Out C s.H (captureCtx t Γ) :=
  match t with
  | ⟨false, width, valid⟩ =>
    ⟨s.setLocal out (integerValue ⟨false, width, valid⟩ _
      (Source.IntTy.wrap_mem ⟨false, width, valid⟩ (x^n))), List.prefix_refl _⟩
  | ⟨true, width, valid⟩ =>
    let value := integerValue ⟨true, width, valid⟩ _
      (Source.IntTy.wrap_mem ⟨true, width, valid⟩ (x^n))
    ⟨((s.setLocal out value).push (t := .val .uint)
      (integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))).push
        (t := .val .int) value, List.prefix_refl _⟩

/-- Joint transport for every admitted result/base and exponent width: the
three simulation clauses of `simulates`, exact execution to the complete
returned state at every fuel, and the frame contract of that state. The last
two conjuncts relate that state to the named Source locals `src.1.set dest _`
(aliases included) and to the unchanged Source globals; that the Source run
returns them is carried by the `Final` clauses, not restated here. `G` is
arbitrary, so both pipeline orders are covered; no premise is added. -/
theorem transport {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int t)) (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val (integerPrim t))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (integerPrim t), out⟩)
    (baseMap : m.slot a = ⟨.val (integerPrim t), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int t) (.int t))
    (x y : Int) (hx : t.lo ≤ x ∧ x ≤ t.hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (baseName resultName : Var) :
    let run := fun n => (Source.execS G F n nps ph
      (convertedPowerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
    let program := captureProgram t baseName resultName out input exponent
    let final := captureOut t tgt out x y.toNat
    (∀ n, (run n).1 ≠ .error .timeout → diagramV3.Final m (captureEmb t Γ)
      (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge → ∃ j,
      diagramV3.Final m (captureEmb t Γ) (run j) (program.runF n tgt)) ∧
    (∀ n, program.runF n tgt = .ok final) ∧
    Solidity.Goals.Shrink.Lowering.FrameRel G F final.st ∧
    (m.wk (captureEmb t Γ)).Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (Source.intWrap t (x^y.toNat))) final.st.env ∧
    diagramV3.globRel src.2 final.st := by
  have ha := (integerFamily m src.1 tgt.env related t (fun _ : Unit => a)
    (fun _ => input) (fun _ => baseMap)).read () x hx readA
  have hb := (integerFamily m src.1 tgt.env related (UnsignedNarrowing.ty bits valid)
    (fun _ : Unit => b) (fun _ => exponent) (fun _ => exponentMap)).read () y hy readB
  obtain ⟨sign, width, widthValid⟩ := t
  cases sign with
  | false =>
    have result := Unsigned.simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
      width widthValid bits valid dest a b out input exponent destMap baseMap exponentMap
      h x y hx hy readA readB
    have exact := Unsigned.power_run G F src.2 tgt width widthValid bits valid
      out input exponent x y hx hy ha hb
    have written : m.Related (fun τ u => diagramV3.valRel τ u)
        (src.1.set dest (Source.intWrap ⟨false, width, widthValid⟩ (x^y.toNat)))
        (TEnv.set out (integerValue ⟨false, width, widthValid⟩ _
          (Source.IntTy.wrap_mem ⟨false, width, widthValid⟩ (x^y.toNat))) tgt.env) :=
      m.related_write (fun τ u => diagramV3.valRel τ u) src.1 tgt.env
        related dest out destMap _ _ ⟨rfl, integer_related _ _ _⟩
    refine ⟨result.1, result.2.1, result.2.2.1, fun _ => exact, result.2.2.2, ?_, glob⟩
    intro τ i
    simpa only [ContextMap.wk_identity] using written i
  | true =>
    have result := signed_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
      width widthValid bits valid dest a b out input exponent destMap baseMap exponentMap
      h x y hx hy readA readB baseName resultName
    exact ⟨result.1, result.2.1, result.2.2.1,
      fun _ => signedPrefix_power_run G F src.2 tgt width widthValid bits valid
        baseName resultName out input exponent x y hx hy ha hb,
      result.2.2.2,
      SignedNarrow.related_after_assignment m src.1 tgt related width widthValid dest out
        destMap (x^y.toNat) _, glob⟩

/-- A failing wrapped power keeps its halt through the readback at every width. -/
theorem signedReadback_error {C : Contract} {Γ : Ctx} (s : State C Γ) (bits : Nat)
    (word : Val C Γ .uint) (e : THalt) (failed : word.evalT s = .error e) :
    (signedReadback bits word).evalT s = .error e := by
  unfold signedReadback
  split
  · exact SignedNarrow.readback_error s word _ _ e failed
  · rw [Val.evalT, failed]; rfl

/-- The operand context of the exponent: behind the base capture when signed. -/
def operandCtx (t : Source.IntTy) (Γ : Ctx) : Ctx :=
  if t.signed then .val .uint :: Γ else Γ

/-- The state the exponent is evaluated in, after the base capture `word`. -/
def operandState {C : Contract} {Γ : Ctx} (t : Source.IntTy) (s : State C Γ)
    (word : PrimTy.uint.Denote) : State C (operandCtx t Γ) :=
  match t with
  | ⟨false, _, _⟩ => s
  | ⟨true, _, _⟩ => s.push (t := .val .uint) word

/-- The word read first: the base itself, or its actual unsigned cast capture. -/
def capturedBase {C : Contract} {Γ : Ctx} (t : Source.IntTy)
    (base : Val C Γ (integerPrim t)) : Val C Γ .uint :=
  match t with
  | ⟨false, _, _⟩ => base
  | ⟨true, _, _⟩ => .unop .toUint rfl rfl base

/-- The common program at arbitrary operand expressions, which may fail. -/
def captureCode {C : Contract} {Γ : Ctx} (t : Source.IntTy) (baseName resultName : Var)
    (out : Idx Γ (.val (integerPrim t))) (base : Val C Γ (integerPrim t))
    (exponent : Val C (operandCtx t Γ) .uint) : Prog C Γ (captureCtx t Γ) :=
  match t with
  | ⟨false, width, _⟩ => Unsigned.program width out base exponent
  | ⟨true, width, _⟩ => signedPrefix width baseName resultName out base exponent

/-- The exponent slot as an operand, lifted behind the base capture when signed. -/
def exponentLocal {C : Contract} {Γ : Ctx} (t : Source.IntTy)
    (exponent : Idx Γ (.val .uint)) : Val C (operandCtx t Γ) .uint :=
  match t with
  | ⟨false, _, _⟩ => .simple (.local exponent)
  | ⟨true, _, _⟩ => .simple (.local (.there exponent))

/-- `captureProgram` is the common program at local operands. -/
theorem captureProgram_code {C : Contract} {Γ : Ctx} (t : Source.IntTy)
    (baseName resultName : Var) (out input : Idx Γ (.val (integerPrim t)))
    (exponent : Idx Γ (.val .uint)) :
    captureProgram (C := C) t baseName resultName out input exponent =
      captureCode t baseName resultName out (.simple (.local input)) (exponentLocal t exponent) := by
  obtain ⟨sign, width, valid⟩ := t
  cases sign <;> rfl

/-- A failing base is the program's halt: nothing later is evaluated or written. -/
theorem captureCode_base_error {C : Contract} {Γ : Ctx} (s : State C Γ) (t : Source.IntTy)
    (baseName resultName : Var) (out : Idx Γ (.val (integerPrim t)))
    (base : Val C Γ (integerPrim t)) (exponent : Val C (operandCtx t Γ) .uint) (e : THalt)
    (failed : base.evalT s = .error e) :
    (captureCode t baseName resultName out base exponent).run s = .error e := by
  obtain ⟨sign, width, valid⟩ := t
  cases sign with
  | false => exact Unsigned.base_error s width out base exponent e failed
  | true => exact signedPrefix_base_error s width baseName resultName out base exponent e failed

/-- A failing first read, including a failing signed cast capture of a base
that itself evaluated, is the program's halt. -/
theorem captureCode_capture_error {C : Contract} {Γ : Ctx} (s : State C Γ) (t : Source.IntTy)
    (baseName resultName : Var) (out : Idx Γ (.val (integerPrim t)))
    (base : Val C Γ (integerPrim t)) (exponent : Val C (operandCtx t Γ) .uint) (e : THalt)
    (failed : (capturedBase t base).evalT s = .error e) :
    (captureCode t baseName resultName out base exponent).run s = .error e := by
  obtain ⟨sign, width, valid⟩ := t
  cases sign with
  | false => exact Unsigned.base_error s width out base exponent e failed
  | true =>
    change (signedPrefix width baseName resultName out base exponent).run s = _
    rw [signedPrefix_run,
      show (Val.unop .toUint rfl rfl base).evalT s = .error e from failed]
    rfl

/-- After the base is read, a failing exponent is the program's halt, before
the power, the readback and the destination write. -/
theorem captureCode_exponent_error {C : Contract} {Γ : Ctx} (s : State C Γ)
    (t : Source.IntTy) (baseName resultName : Var) (out : Idx Γ (.val (integerPrim t)))
    (base : Val C Γ (integerPrim t)) (exponent : Val C (operandCtx t Γ) .uint)
    (word : PrimTy.uint.Denote) (e : THalt)
    (captured : (capturedBase t base).evalT s = .ok word)
    (failed : exponent.evalT (operandState t s word) = .error e) :
    (captureCode t baseName resultName out base exponent).run s = .error e := by
  obtain ⟨sign, width, valid⟩ := t
  cases sign with
  | false => exact Unsigned.exponent_error s width out base exponent word e captured failed
  | true =>
    refine signedPrefix_result_error s width baseName resultName out base exponent word e
      captured (signedReadback_error _ width _ e ?_)
    change (do
      let b ← exponent.evalT (s.push (t := .val .uint) word)
      TRes.ofOpt (BinOp.evalT .powW rfl word b)) = .error e
    rw [show exponent.evalT (s.push (t := .val .uint) word) = .error e from failed]
    rfl

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport
