import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.Unsigned

/-! Aggregate acceptance for unsigned power transport. For every admitted
base/result width and every admitted exponent width, the record conjoins the
existing `Unsigned` exports with their premises unchanged; the proof only
instantiates those exports. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.UnsignedAcceptance
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic
open Solidity.Goals.Shrink.Lowering
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned (value program)

set_option linter.unusedVariables false in
/-- Every unsigned power transport result at base/result width `width` and
exponent width `bits`, each with its original premises (named as in the
exports, hence unused in the field types). -/
structure Acceptance (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) : Prop where
  /-- The concrete unsigned spelling is the typed arithmetic model. -/
  value_typed : ∀ {C : Contract} {Γ : Ctx} (base exponent : Val C Γ .uint),
      value width base exponent = TypedPower.value (UnsignedNarrowing.ty width widthValid)
        base exponent
  /-- Complete execution writes only after base, exponent and readback succeed. -/
  program_run : ∀ {C : Contract} {Γ : Ctx} (s : State C Γ)
      (dest : Idx Γ (.val .uint)) (base exponent : Val C Γ .uint),
      (program width dest base exponent).run s =
        (do let v ← (value width base exponent).evalT s
            pure (⟨s.setLocal dest v, List.prefix_refl _⟩ : Out C s.H Γ))
  /-- Failed readback preserves the exact halt. -/
  readback_error : ∀ {C : Contract} {Γ : Ctx} (s : State C Γ)
      (v : Val C Γ .uint) (e : THalt) (failed : v.evalT s = .error e),
      (UnsignedCasts.castValue width v).evalT s = .error e
  /-- A failing base takes precedence over the exponent, readback and write. -/
  base_error : ∀ {C : Contract} {Γ : Ctx} (s : State C Γ)
      (dest : Idx Γ (.val .uint)) (base exponent : Val C Γ .uint)
      (e : THalt) (failed : base.evalT s = .error e),
      (program width dest base exponent).run s = .error e
  /-- After a successful base read, an exponent failure propagates exactly. -/
  exponent_error : ∀ {C : Contract} {Γ : Ctx} (s : State C Γ)
      (dest : Idx Γ (.val .uint)) (base exponent : Val C Γ .uint)
      (v : PrimTy.uint.Denote) (e : THalt) (read : base.evalT s = .ok v)
      (failed : exponent.evalT s = .error e),
      (program width dest base exponent).run s = .error e
  /-- Complete returned state, with no alias exclusion and no extra exponent bound. -/
  power_run : ∀ {E : Source.Env} {C : Contract} {Γ : Ctx}
      (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (s : State C Γ)
      (dest base exponent : Idx Γ (.val .uint)) (x y : Int)
      (hx : (UnsignedNarrowing.ty width widthValid).lo ≤ x ∧
        x ≤ (UnsignedNarrowing.ty width widthValid).hi)
      (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
      (ha : TEnv.get base s.env = integerValue (UnsignedNarrowing.ty width widthValid) x hx)
      (hb : TEnv.get exponent s.env = integerValue (UnsignedNarrowing.ty bits valid) y hy),
      let t := UnsignedNarrowing.ty width widthValid
      (program width dest (.simple (.local base)) (.simple (.local exponent))).run s =
        .ok (⟨s.setLocal dest (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _)),
          List.prefix_refl _⟩ : Out C s.H Γ)
  /-- Local power: forward simulation, stability, backward completion and frame. -/
  simulates : ∀ {E : Source.Env} {R : List Source.STy} {M : Bool}
      {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
      (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
      (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
      (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
      (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
      (dest a : Source.Idx srcΓ (.int (UnsignedNarrowing.ty width widthValid)))
      (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
      (out input : Idx Γ (.val (.uint))) (exponent : Idx Γ (.val .uint))
      (destMap : m.slot dest = ⟨.val (.uint), out⟩)
      (baseMap : m.slot a = ⟨.val (.uint), input⟩)
      (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
      (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty width widthValid)) (.int (UnsignedNarrowing.ty width widthValid)))
      (x y : Int) (hx : (UnsignedNarrowing.ty width widthValid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty width widthValid).hi)
      (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
      (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy),
      let code := program width out (.simple (.local input)) (.simple (.local exponent))
      let run := fun n => (Source.execS G F n nps ph
        (convertedPowerBlock (R := R) (M := M) (UnsignedNarrowing.ty width widthValid) bits valid dest a b h) src.1).run (.nil, src.2)
      (∀ n, (run n).1 ≠ .error .timeout →
        diagramV3.Final m .refl (run n) (code.runF (diagramV3.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
      (∀ n, code.runF n tgt ≠ .error .diverge →
        ∃ j, diagramV3.Final m .refl (run j) (code.runF n tgt)) ∧
      FrameRel G F (tgt.setLocal out
        (integerValue (UnsignedNarrowing.ty width widthValid) ((UnsignedNarrowing.ty width widthValid).wrap (x ^ y.toNat)) ((UnsignedNarrowing.ty width widthValid).wrap_mem (x ^ y.toNat))))
  /-- Effectful power, both pipeline orders: the four conjuncts and frame. -/
  effect_simulates : ∀ {E : Source.Env} {R : List Source.STy} {M : Bool}
      {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
      (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
      (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
      (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
      (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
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
      (readB : (EffectPower.readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy),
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
      FrameRel G F finalState

/-- Unsigned power transport holds at every admitted base/result width and
every admitted exponent width. -/
theorem acceptance (width : Nat) (widthValid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) :
    Acceptance width widthValid bits valid where
  value_typed := Unsigned.value_typed (width := width) (valid := widthValid)
  program_run := Unsigned.program_run (width := width)
  readback_error := Unsigned.readback_error (width := width)
  base_error := Unsigned.base_error (width := width)
  exponent_error := Unsigned.exponent_error (width := width)
  power_run := Unsigned.power_run (width := width) (widthValid := widthValid)
    (bits := bits) (valid := valid)
  simulates := Unsigned.simulates (width := width) (widthValid := widthValid)
    (bits := bits) (valid := valid)
  effect_simulates := Unsigned.effect_simulates (width := width) (widthValid := widthValid)
    (bits := bits) (valid := valid)

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.UnsignedAcceptance
