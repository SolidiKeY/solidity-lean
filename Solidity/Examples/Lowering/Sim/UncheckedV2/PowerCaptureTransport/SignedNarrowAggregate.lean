import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

/-! Controls consuming the narrow signed power aggregate at an int8 result/base and a uint16
exponent, from its original premises only: the continuation law of `transport` and the exact
returned state of `effect_simulates` in the pipeline's own order. Not producer receipts. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAggregate
open Solidity.Correctness.Lowering.Sim Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAcceptance
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

private abbrev i8 := SignedWidthCasts.ty 8 (by decide)
private abbrev u16 := UnsignedNarrowing.ty 16 (by decide)

variable {E : Source.Env} {R : List Source.STy} {M : Bool} {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
  (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
  (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
  (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
  (glob : diagramV3.globRel src.2 tgt) (frame : Solidity.Goals.Shrink.Lowering.FrameRel G F tgt)
  (dest a : Source.Idx srcΓ (.int i8)) (b : Source.Idx srcΓ (.int u16))
  (out input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint))
  (destMap : m.slot dest = ⟨.val .int, out⟩) (baseMap : m.slot a = ⟨.val .int, input⟩)
  (exponentMap : m.slot b = ⟨.val .uint, exponent⟩) (h : Source.Conv E.isBase E.mapFree (.int i8) (.int i8))
  (x y : Int) (hx : i8.lo ≤ x ∧ x ≤ i8.hi) (hy : u16.lo ≤ y ∧ y ≤ u16.hi)
  (readA : src.1.get a = .int x hx) (baseName resultName : Var)
include R M G F nps ph src m related glob frame dest a b destMap baseMap exponentMap h hx hy readA

/-- `int8 ** uint16`: any emitted continuation runs from the complete returned state. -/
example (readB : src.1.get b = .int y hy) {Δ : Ctx} (tail : Prog C (.val .int :: .val .uint :: Γ) Δ) :
    (code 8 baseName resultName out (.simple (.local input)) (.simple (.local (.there exponent))) tail).run tgt =
      tail.run (final tgt 8 (by decide) out x y.toNat) :=
  (transport (R := R) (M := M) G F nps ph src tgt m related glob frame 8 (by decide) (by decide) 16 (by decide)
    dest a b out input exponent destMap baseMap exponentMap h x y hx hy readA readB baseName resultName).continued tail

/-- `dest = (i = a) ** b` at the same widths: the exact complete state at every fuel, in either order. -/
example (i : Source.Idx srcΓ (.int i8)) (write : Idx Γ (.val .int)) (writeMap : m.slot i = ⟨.val .int, write⟩)
    (readB : (EffectPower.readLocals G.pipeline src.1 i (.int x hx)).get b = .int y hy) (n : Nat) :
    (effectCode (C := C) 8 G.pipeline baseName resultName out write input exponent).runF n tgt =
      .ok (effectOut tgt 8 (by decide) 16 (by decide) G.pipeline out write x y hx hy) :=
  (effect_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame 8 (by decide) 16 (by decide)
    dest i a b out write input exponent destMap writeMap baseMap exponentMap h x y hx hy readA readB
    baseName resultName).2.2.2.1 n

end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAggregate
