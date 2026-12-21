import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport

/-! Full-word signed power through the explicit cast prefix. These additive
exports reuse landed arithmetic and capture transport; they do not select a
public producer or claim the parent lowering goal. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Signed256
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

/-- The full-word route casts the wrapped power directly. -/
theorem readback {C : Contract} {Γ : Ctx} (word : Val C Γ .uint) :
    signedReadback 256 word = .unop .toInt rfl rfl word := rfl

/-- The exponent's exact halt propagates after the unsigned base capture.
No success assumption on the power or readback is required. -/
theorem exponent_error {C : Contract} {Γ : Ctx} (s : State C Γ)
    (baseName resultName : Var) (dest : Idx Γ (.val .int)) (base : Val C Γ .int)
    (exponent : Val C (.val .uint :: Γ) .uint) (word : PrimTy.uint.Denote) (e : THalt)
    (captured : (Val.unop .toUint rfl rfl base).evalT s = .ok word)
    (failed : exponent.evalT (s.push (t := .val .uint) word) = .error e) :
    (signedPrefix 256 baseName resultName dest base exponent).run s = .error e := by
  apply signedPrefix_result_error s 256 baseName resultName dest base exponent word e captured
  rw [readback, Val.evalT, Val.evalT]
  change (do
    let v ← (do
      let b ← exponent.evalT (s.push (t := .val .uint) word)
      TRes.ofOpt (BinOp.evalT .powW rfl word b))
    TRes.ofOpt (UnOp.evalT .toInt rfl v)) = .error e
  rw [failed]
  rfl

/-- Selected slots after writeback: the result, the original base word, and
the caller destination. This remains true when destination and base alias. -/
theorem selected_slots {C : Contract} {Γ : Ctx} (s : State C Γ)
    (dest : Idx Γ (.val .int)) (word : PrimTy.uint.Denote) (value : PrimTy.int.Denote) :
    let post := ((s.setLocal dest value).push (t := .val .uint) word).push
      (t := .val .int) value
    TEnv.get .here post.env = value ∧
    TEnv.get (.there .here) post.env = word ∧
    TEnv.get (.there (.there dest)) post.env = value := by
  exact ⟨rfl, rfl, TEnv.get_set dest value s.env⟩

/-- Complete Source simulation and exact target execution, for every admitted
unsigned exponent width and either pipeline. Reads follow from the original
context-map contract; no alias exclusion or emitted singleton premise is added. -/
theorem simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest a : Source.Idx srcΓ (.int (WordCasts.signed)))
    (b : Source.Idx srcΓ (.int (UnsignedNarrowing.ty bits valid)))
    (out input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .int, out⟩)
    (baseMap : m.slot a = ⟨.val .int, input⟩)
    (exponentMap : m.slot b = ⟨.val .uint, exponent⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (WordCasts.signed))
      (.int (WordCasts.signed)))
    (x y : Int) (hx : (WordCasts.signed).lo ≤ x ∧
      x ≤ (WordCasts.signed).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get a = .int x hx) (readB : src.1.get b = .int y hy)
    (baseName resultName : Var) :
    let t := WordCasts.signed
    let run := fun n => (Source.execS G F n nps ph
      (convertedPowerBlock (R := R) (M := M) t bits valid dest a b h) src.1).run (.nil, src.2)
    let program := signedPrefix (C := C) 256 baseName resultName out (.simple (.local input))
      (.simple (.local (.there exponent)))
    (∀ n, (run n).1 ≠ .error .timeout → diagramV3.Final m (.drop (.drop .refl))
      (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge → ∃ j,
      diagramV3.Final m (.drop (.drop .refl)) (run j) (program.runF n tgt)) ∧
    Solidity.Goals.Shrink.Lowering.FrameRel G F
      (((tgt.setLocal out (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _))).push
        (t := .val .uint) (integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))).push
        (t := .val .int) (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _))) ∧
    (∀ n, program.runF n tgt = .ok
      (⟨((tgt.setLocal out (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _))).push
        (t := .val .uint) (integerValue .u256 (Source.IntTy.u256.wrap x)
          (Source.IntTy.u256.wrap_mem x))).push
        (t := .val .int) (integerValue t (t.wrap (x^y.toNat)) (t.wrap_mem _)),
        List.prefix_refl _⟩)) := by
  have result := signed_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    256 (by decide) bits valid dest a b out input exponent destMap baseMap exponentMap
    h x y hx hy readA readB baseName resultName
  refine ⟨result.1, result.2.1, result.2.2.1, result.2.2.2, ?_⟩
  have ha := (integerFamily m src.1 tgt.env related WordCasts.signed
    (fun _ : Unit => a) (fun _ => input) (fun _ => baseMap)).read () x hx readA
  have hb := (integerFamily m src.1 tgt.env related (UnsignedNarrowing.ty bits valid)
    (fun _ : Unit => b) (fun _ => exponent) (fun _ => exponentMap)).read () y hy readB
  intro n
  change (signedPrefix 256 baseName resultName out (.simple (.local input))
    (.simple (.local (.there exponent)))).run tgt = _
  exact signedPrefix_power_run G F src.2 tgt 256 (by decide) bits valid
    baseName resultName out input exponent x y hx hy ha hb

end Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Signed256
