import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.EffectPower

/-! Unsigned execution transport. These concrete programs do not assert public
elaborator selection; producer binding and aggregate acceptance remain separate. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic
open Solidity.Goals.Shrink.Lowering

/-- Unsigned power reads back the result width without signed cast captures. -/
def value {C : Contract} {Γ : Ctx} (width : Nat)
    (base exponent : Val C Γ .uint) : Val C Γ .uint :=
  UnsignedCasts.castValue width (.binop .powW rfl rfl base exponent)

/-- The concrete unsigned spelling is the existing typed arithmetic model. -/
theorem value_typed {C : Contract} {Γ : Ctx} (width : Nat)
    (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (base exponent : Val C Γ .uint) :
    value width base exponent = TypedPower.value (UnsignedNarrowing.ty width valid)
      base exponent := rfl

/-- The unsigned destination write leaves the caller context unchanged. -/
def program {C : Contract} {Γ : Ctx} (width : Nat) (dest : Idx Γ (.val .uint))
    (base exponent : Val C Γ .uint) : Prog C Γ Γ :=
  .cons (.assignLocal dest (value width base exponent)) .nil

/-- Complete execution, including exact readback failures, writes only after
both operands and readback have succeeded. -/
theorem program_run {C : Contract} {Γ : Ctx} (s : State C Γ) (width : Nat)
    (dest : Idx Γ (.val .uint)) (base exponent : Val C Γ .uint) :
    (program width dest base exponent).run s =
      (do let v ← (value width base exponent).evalT s
          pure (⟨s.setLocal dest v, List.prefix_refl _⟩ : Out C s.H Γ)) := by
  change TRun.seq (TRun.assignLocal dest (value width base exponent)) TRun.nil s = _
  cases h : (value width base exponent).evalT s <;>
    simp only [TRun.seq, TRun.assignLocal, h, bind, Except.bind, pure, Except.pure] <;> rfl

/-- Failed readback preserves the exact halt rather than replacing it. -/
theorem readback_error {C : Contract} {Γ : Ctx} (s : State C Γ) (width : Nat)
    (v : Val C Γ .uint) (e : THalt) (failed : v.evalT s = .error e) :
    (UnsignedCasts.castValue width v).evalT s = .error e := by
  unfold UnsignedCasts.castValue
  split
  · rw [Val.evalT, failed]; rfl
  · exact failed

/-- A failing base takes precedence over the exponent and destination write. -/
theorem base_error {C : Contract} {Γ : Ctx} (s : State C Γ) (width : Nat)
    (dest : Idx Γ (.val .uint)) (base exponent : Val C Γ .uint)
    (e : THalt) (failed : base.evalT s = .error e) :
    (program width dest base exponent).run s = .error e := by
  have raw : (Val.binop .powW rfl rfl base exponent).evalT s = .error e := by
    rw [Val.evalT, failed]; rfl
  rw [program_run, value, readback_error s width _ e raw]
  rfl

/-- After a successful base read, an exponent failure propagates exactly. -/
theorem exponent_error {C : Contract} {Γ : Ctx} (s : State C Γ) (width : Nat)
    (dest : Idx Γ (.val .uint)) (base exponent : Val C Γ .uint)
    (v : PrimTy.uint.Denote) (e : THalt) (read : base.evalT s = .ok v)
    (failed : exponent.evalT s = .error e) :
    (program width dest base exponent).run s = .error e := by
  have raw : (Val.binop .powW rfl rfl base exponent).evalT s = .error e := by
    rw [Val.evalT, read]
    change (do let w ← exponent.evalT s; TRes.ofOpt (BinOp.evalT .powW rfl v w)) = _
    rw [failed]; rfl
  rw [program_run, value, readback_error s width _ e raw]
  rfl

/-- Arbitrary unsigned widths execute with no alias exclusion and no extra
exponent bound. The complete returned state retains every other caller field. -/
theorem power_run {E : Source.Env} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (s : State C Γ)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest base exponent : Idx Γ (.val .uint)) (x y : Int)
    (hx : (UnsignedNarrowing.ty width widthValid).lo ≤ x ∧
      x ≤ (UnsignedNarrowing.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (ha : TEnv.get base s.env = integerValue (UnsignedNarrowing.ty width widthValid) x hx)
    (hb : TEnv.get exponent s.env = integerValue (UnsignedNarrowing.ty bits valid) y hy) :
    let t := UnsignedNarrowing.ty width widthValid
    (program width dest (.simple (.local base)) (.simple (.local exponent))).run s =
      .ok (⟨s.setLocal dest (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _)),
        List.prefix_refl _⟩ : Out C s.H Γ) := by
  let t := UnsignedNarrowing.ty width widthValid
  let src : Source.EMState E [.int t, .int (UnsignedNarrowing.ty bits valid)] :=
    (.cons (.int x hx) (.cons (.int y hy) .nil), st)
  have arithmetic := (TypedPower.transport G F 0 src s t bits valid
    .here (.there .here) base exponent x y hx hy rfl rfl ha hb).2.1
  rw [program_run, value_typed width widthValid, arithmetic]
  rfl

/-- Additive local-power transport for composition: forward simulation,
source stability, backward completion, and the original frame contract. -/
theorem simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int (UnsignedNarrowing.ty width widthValid)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val (.uint))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (.uint), out⟩)
    (baseMap : m.slot a = ⟨.val (.uint), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty width widthValid)) (.int (UnsignedNarrowing.ty width widthValid)))
    (x y : Int) (hx : (UnsignedNarrowing.ty width widthValid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy) :
    let code := program width out (.simple (.local input)) (.simple (.local exponent))
    let run := fun n => (Source.execS G F n nps ph
      (convertedPowerBlock (R := R) (M := M) (UnsignedNarrowing.ty width widthValid) bits valid dest a b h) src.1).run (.nil, src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (code.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, code.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (code.runF n tgt)) ∧
    FrameRel G F (tgt.setLocal out
      (integerValue (UnsignedNarrowing.ty width widthValid) ((UnsignedNarrowing.ty width widthValid).wrap (x ^ y.toNat)) ((UnsignedNarrowing.ty width widthValid).wrap_mem (x ^ y.toNat)))) := by
  exact converted_power_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    (UnsignedNarrowing.ty width widthValid) bits valid dest a b out input exponent
    destMap baseMap exponentMap h x y hx hy readA readB _ rfl

/-- Both pipeline orders reuse effectful power's derived post-write lookup.
All compatible aliases, both writes, global state and frame conditions survive;
the captures here are operand-order captures, not signed conversion captures. -/
theorem effect_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest i a : Source.Idx srcΓ (.int (UnsignedNarrowing.ty width widthValid)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out write input : Idx Γ (.val (.uint))) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val (.uint), out⟩)
    (writeMap : m.slot i = ⟨.val (.uint), write⟩)
    (baseMap : m.slot a = ⟨.val (.uint), input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty width widthValid)) (.int (UnsignedNarrowing.ty width widthValid)))
    (x y : Int) (hx : (UnsignedNarrowing.ty width widthValid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty width widthValid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx)
    (readB : (EffectPower.readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy)
 :
    let code : Prog C Γ Γ := .cons (Solidity.Lowering.G17.storePrimitiveOperand out
      (EffectPower.operand (UnsignedNarrowing.ty width widthValid) G.pipeline write input exponent)) .nil
    let run := fun n => (Source.execS G F n nps ph
      (EffectPower.statement (R := R) (M := M) (UnsignedNarrowing.ty width widthValid) bits valid dest i a b h) src.1).run (.nil, src.2)
    let finalState := (tgt.setLocal write (integerValue (UnsignedNarrowing.ty width widthValid) x hx)).setLocal out
      (integerValue (UnsignedNarrowing.ty width widthValid) ((UnsignedNarrowing.ty width widthValid).wrap (x^y.toNat)) ((UnsignedNarrowing.ty width widthValid).wrap_mem (x^y.toNat)))
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m .refl (run n) (code.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, code.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m .refl (run j) (code.runF n tgt)) ∧
    (∀ n, code.runF n tgt = .ok (⟨finalState, List.prefix_refl _⟩ : Out C tgt.H Γ)) ∧
    FrameRel G F finalState := by
  exact EffectPower.simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    (UnsignedNarrowing.ty width widthValid) bits valid dest i a b out write input exponent
    destMap writeMap baseMap exponentMap h x y hx hy readA readB _ rfl

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned
