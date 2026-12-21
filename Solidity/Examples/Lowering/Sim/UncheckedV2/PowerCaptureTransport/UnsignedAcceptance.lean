import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

/-! Acceptance controls for unsigned power transport: intermediate widths,
mixed base/exponent widths, distinct and aliased locals, both pipeline
orders, and readback failure. Kernel execution controls only. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.UnsignedAcceptance
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic
open Solidity.Goals.Shrink.Lowering Solidity.Correctness.Lowering.Sim

private def C : Contract := { vars := [] }
private def one (x : Int) (hx : PrimTy.uint.inRange x = true) : State C [.val .uint] :=
  (State.init C).push (t := .val .uint) ⟨x, hx⟩
/-- Three locals: `.here` = c, `.there .here` = b, `.there (.there .here)` = a. -/
private def three (a b c : Int) (ha : PrimTy.uint.inRange a = true)
    (hb : PrimTy.uint.inRange b = true) (hc : PrimTy.uint.inRange c = true) :
    State C [.val .uint, .val .uint, .val .uint] :=
  (((State.init C).push (t := .val .uint) ⟨a, ha⟩).push (t := .val .uint) ⟨b, hb⟩).push
    (t := .val .uint) ⟨c, hc⟩

/-- `uint16 a = 300; unchecked { a = a ** 2; }` wraps 90000 to 24464. -/
theorem wrap16 : (program 16 .here (.simple (.local .here))
    (.simple (.lit 2 (by decide)))).run (one 300 (by decide)) =
    .ok ⟨(one 300 (by decide)).setLocal .here ⟨24464, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `uint16 a = 300; unchecked { a = a ** 0; }` gives 1. -/
theorem zero16 : (program 16 .here (.simple (.local .here))
    (.simple (.lit 0 (by decide)))).run (one 300 (by decide)) =
    .ok ⟨(one 300 (by decide)).setLocal .here ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `uint128 a = 2**127; unchecked { a = a ** 2; }` wraps to 0. -/
theorem wrap128 : (program 128 .here (.simple (.local .here))
    (.simple (.lit 2 (by decide)))).run
      (one 170141183460469231731687303715884105728 (by decide)) =
    .ok ⟨(one 170141183460469231731687303715884105728 (by decide)).setLocal .here
      ⟨0, by decide⟩, List.prefix_refl _⟩ := by rfl

/-- `uint128 a = type(uint128).max; unchecked { a = a ** 0; }` gives 1. -/
theorem zero128 : (program 128 .here (.simple (.local .here))
    (.simple (.lit 0 (by decide)))).run
      (one 340282366920938463463374607431768211455 (by decide)) =
    .ok ⟨(one 340282366920938463463374607431768211455 (by decide)).setLocal .here
      ⟨1, by decide⟩, List.prefix_refl _⟩ := by rfl

/-- `uint16 a; uint16 b = 300; uint128 c = 2; unchecked { a = b ** c; }`:
distinct locals, base narrower than exponent; only `a` changes. -/
theorem distinct_base16_exp128 {E : Source.Env} (G : Source.Glob E)
    (F : Source.Fr) (st : Source.St E) :
    let s := three 7 300 2 (by decide) (by decide) (by decide)
    (program 16 (.there (.there .here)) (.simple (.local (.there .here)))
      (.simple (.local .here))).run s =
      .ok ⟨s.setLocal (.there (.there .here)) ⟨24464, by decide⟩,
        List.prefix_refl _⟩ := by
  dsimp only
  have run := power_run G F st (three 7 300 2 (by decide) (by decide) (by decide))
    16 (by decide) 128 (by decide) (.there (.there .here)) (.there .here) .here 300 2
    (by decide) (by decide) rfl rfl
  exact run

/-- `uint128 a; uint128 b = 2**127; uint16 c = 2; unchecked { a = b ** c; }`:
distinct locals, base wider than exponent; wraps to 0. -/
theorem distinct_base128_exp16 {E : Source.Env} (G : Source.Glob E)
    (F : Source.Fr) (st : Source.St E) :
    let s := three 7 170141183460469231731687303715884105728 2
      (by decide) (by decide) (by decide)
    (program 128 (.there (.there .here)) (.simple (.local (.there .here)))
      (.simple (.local .here))).run s =
      .ok ⟨s.setLocal (.there (.there .here)) ⟨0, by decide⟩,
        List.prefix_refl _⟩ := by
  dsimp only
  have run := power_run G F st (three 7 170141183460469231731687303715884105728 2
      (by decide) (by decide) (by decide))
    128 (by decide) 16 (by decide) (.there (.there .here)) (.there .here) .here
    170141183460469231731687303715884105728 2 (by decide) (by decide) rfl rfl
  exact run

/-- Distinct locals by direct execution: `a = b ** c` with `b = 3, c = 5` at
uint8 gives 243 and leaves `b`, `c` untouched. -/
example : (program 8 (.there (.there .here)) (.simple (.local (.there .here)))
    (.simple (.local .here))).run (three 9 3 5 (by decide) (by decide) (by decide)) =
    .ok ⟨(three 9 3 5 (by decide) (by decide) (by decide)).setLocal
      (.there (.there .here)) ⟨243, by decide⟩, List.prefix_refl _⟩ := by rfl

/-- Destination aliases the exponent: `uint16 c = 3; b = 10; c = b ** c;`
reads `c` before writing it: 1000. -/
example : (program 16 .here (.simple (.local (.there .here)))
    (.simple (.local .here))).run (three 0 10 3 (by decide) (by decide) (by decide)) =
    .ok ⟨(three 0 10 3 (by decide) (by decide) (by decide)).setLocal .here
      ⟨1000, by decide⟩, List.prefix_refl _⟩ := by rfl

/-- Destination aliases the exponent across widths, via `power_run`
(base uint8 `b = 2`, exponent uint16 `c = 9`, `c = b ** c` wraps 512 to 0). -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    (program 8 .here (.simple (.local (.there .here))) (.simple (.local .here))).run
      (three 0 2 9 (by decide) (by decide) (by decide)) =
    .ok ⟨(three 0 2 9 (by decide) (by decide) (by decide)).setLocal .here
      ⟨0, by decide⟩, List.prefix_refl _⟩ := by
  exact power_run G F st (three 0 2 9 (by decide) (by decide) (by decide))
    8 (by decide) 16 (by decide) .here (.there .here) .here 2 9
    (by decide) (by decide) rfl rfl

/-- `effect_simulates` at the legacy order, uint16, with the write/exponent
alias `dest = (i = a) ** i` (`b := i`, `exponent := write`): the exponent is
the value `y` that `i` held before the write, so the result is `x ** y`. -/
theorem effect_alias_legacy {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (dest i a : Source.Idx srcΓ (.int (UnsignedNarrowing.ty 16 (by decide))))
    (out write input : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .uint, out⟩) (writeMap : m.slot i = ⟨.val .uint, write⟩)
    (baseMap : m.slot a = ⟨.val .uint, input⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty 16 (by decide)))
      (.int (UnsignedNarrowing.ty 16 (by decide))))
    (x : Int) (hx : (UnsignedNarrowing.ty 16 (by decide)).lo ≤ x ∧
      x ≤ (UnsignedNarrowing.ty 16 (by decide)).hi)
    (readA : src.1.get a = .int x hx)
    (y : Int) (hy : (UnsignedNarrowing.ty 16 (by decide)).lo ≤ y ∧
      y ≤ (UnsignedNarrowing.ty 16 (by decide)).hi)
    (readI : src.1.get i = .int y hy) (hG : G.pipeline = .legacy) (n : Nat) :
    (Prog.cons (Solidity.Lowering.G17.storePrimitiveOperand out
      (EffectPower.operand (UnsignedNarrowing.ty 16 (by decide)) .legacy write input
        write)) .nil).runF n tgt =
      .ok ⟨(tgt.setLocal write (integerValue (UnsignedNarrowing.ty 16 (by decide)) x hx)).setLocal
        out (integerValue (UnsignedNarrowing.ty 16 (by decide))
          ((UnsignedNarrowing.ty 16 (by decide)).wrap (x^y.toNat))
          ((UnsignedNarrowing.ty 16 (by decide)).wrap_mem (x^y.toNat))),
        List.prefix_refl _⟩ := by
  have run := (effect_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    16 (by decide) 16 (by decide) dest i a i out write input write
    destMap writeMap baseMap writeMap h x y hx hy readA
    (by rw [hG]; exact readI)).2.2.2.1 n
  rw [hG] at run
  exact run

/-- `effect_simulates` at the viaIR order, same alias: the exponent reads `i`
after the write, so it is the written `x` and the result is `x ** x`
(whatever `i` held before). -/
theorem effect_alias_viaIR {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (dest i a : Source.Idx srcΓ (.int (UnsignedNarrowing.ty 16 (by decide))))
    (out write input : Idx Γ (.val .uint))
    (destMap : m.slot dest = ⟨.val .uint, out⟩) (writeMap : m.slot i = ⟨.val .uint, write⟩)
    (baseMap : m.slot a = ⟨.val .uint, input⟩)
    (h : Source.Conv E.isBase E.mapFree (.int (UnsignedNarrowing.ty 16 (by decide)))
      (.int (UnsignedNarrowing.ty 16 (by decide))))
    (x : Int) (hx : (UnsignedNarrowing.ty 16 (by decide)).lo ≤ x ∧
      x ≤ (UnsignedNarrowing.ty 16 (by decide)).hi)
    (readA : src.1.get a = .int x hx)
    (hG : G.pipeline = .viaIR) (n : Nat) :
    (Prog.cons (Solidity.Lowering.G17.storePrimitiveOperand out
      (EffectPower.operand (UnsignedNarrowing.ty 16 (by decide)) .viaIR write input
        write)) .nil).runF n tgt =
      .ok ⟨(tgt.setLocal write (integerValue (UnsignedNarrowing.ty 16 (by decide)) x hx)).setLocal
        out (integerValue (UnsignedNarrowing.ty 16 (by decide))
          ((UnsignedNarrowing.ty 16 (by decide)).wrap (x^x.toNat))
          ((UnsignedNarrowing.ty 16 (by decide)).wrap_mem (x^x.toNat))),
        List.prefix_refl _⟩ := by
  have run := (effect_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    16 (by decide) 16 (by decide) dest i a i out write input write
    destMap writeMap baseMap writeMap h x x hx hx readA
    (by rw [hG]; exact source_locals_get_set _ _ _)).2.2.2.1 n
  rw [hG] at run
  exact run

private def pair : State C [.val .uint, .val .uint] :=
  ((State.init C).push (t := .val .uint) ⟨5, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩

private def aliasCode (p : Roadmap.Pipeline) :
    Prog C [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .cons (Solidity.Lowering.G17.storePrimitiveOperand (.there .here)
    (EffectPower.operand (UnsignedNarrowing.ty 16 (by decide)) p
      .here (.there .here) .here)) .nil

/-- Concrete target runs of the same alias at both orders.
Legacy order, `a = (i = a) ** i` at uint16 with `a = 5, i = 3`:
the exponent reads `i` before the write, 5 ** 3 = 125. -/
theorem alias_legacy : (aliasCode .legacy).run pair =
    .ok ⟨(pair.setLocal .here ⟨5, by decide⟩).setLocal (.there .here) ⟨125, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- The viaIR order reads `i` after the write, 5 ** 5 = 3125. -/
theorem alias_viaIR : (aliasCode .viaIR).run pair =
    .ok ⟨(pair.setLocal .here ⟨5, by decide⟩).setLocal (.there .here) ⟨3125, by decide⟩,
      List.prefix_refl _⟩ := by rfl

private def fail : Val C [.val .uint] .uint :=
  .binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide)))

/-- Narrow (uint8) readback of a failing value keeps the exact halt. -/
example : (UnsignedCasts.castValue 8 fail).evalT (one 4 (by decide)) = .error .revert :=
  readback_error _ 8 fail .revert rfl

/-- Full-width readback of a failing value keeps the exact halt. -/
example : (UnsignedCasts.castValue 256 fail).evalT (one 4 (by decide)) = .error .revert :=
  readback_error _ 256 fail .revert rfl

/-- Failed narrow readback leaves the state unwritten: the run halts. -/
example : (program 16 .here fail (.simple (.local .here))).run (one 4 (by decide)) =
    .error .revert := base_error _ 16 _ _ _ .revert rfl

/-- Failed full-width readback leaves the state unwritten: the run halts. -/
example : (program 256 .here fail (.simple (.local .here))).run (one 4 (by decide)) =
    .error .revert := base_error _ 256 _ _ _ .revert rfl

/-! Aggregate acceptance (`UnsignedAcceptance.acceptance`) at the boundary widths. -/
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.UnsignedAcceptance
  (acceptance)

/-- `uint8 a; uint8 b = 20; uint8 c = 2; unchecked { a = b ** c; }` through the
aggregate at width 8: 400 wraps to 144; only `a` changes. -/
theorem accepted_distinct8 {E : Source.Env} (G : Source.Glob E)
    (F : Source.Fr) (st : Source.St E) :
    let s := three 7 20 2 (by decide) (by decide) (by decide)
    (program 8 (.there (.there .here)) (.simple (.local (.there .here)))
      (.simple (.local .here))).run s =
      .ok ⟨s.setLocal (.there (.there .here)) ⟨144, by decide⟩,
        List.prefix_refl _⟩ := by
  dsimp only
  have run := (acceptance 8 (by decide) 8 (by decide)).2.2.2.2.2.1 G F st
    (three 7 20 2 (by decide) (by decide) (by decide)) (.there (.there .here))
    (.there .here) .here 20 2 (by decide) (by decide) rfl rfl
  exact run

/-- `uint256 a; uint256 b = 2**255; uint256 c = 2; unchecked { a = b ** c; }`
through the aggregate at width 256: wraps to 0; only `a` changes. -/
theorem accepted_distinct256 {E : Source.Env} (G : Source.Glob E)
    (F : Source.Fr) (st : Source.St E) :
    let s := three 7 57896044618658097711785492504343953926634992332820282019728792003956564819968
      2 (by decide) (by decide) (by decide)
    (program 256 (.there (.there .here)) (.simple (.local (.there .here)))
      (.simple (.local .here))).run s =
      .ok ⟨s.setLocal (.there (.there .here)) ⟨0, by decide⟩,
        List.prefix_refl _⟩ := by
  dsimp only
  have run := (acceptance 256 (by decide) 256 (by decide)).2.2.2.2.2.1 G F st
    (three 7 57896044618658097711785492504343953926634992332820282019728792003956564819968
      2 (by decide) (by decide) (by decide)) (.there (.there .here)) (.there .here) .here
    57896044618658097711785492504343953926634992332820282019728792003956564819968 2
    (by decide) (by decide) rfl rfl
  exact run

/-- Through the aggregate at width 256, a failing base halts before the exponent. -/
example : (program 256 .here fail (.simple (.local .here))).run (one 4 (by decide)) =
    .error .revert := (acceptance 256 (by decide) 256 (by decide)).2.2.2.1 _ _ _ _ .revert rfl

/-- Through the aggregate at width 8, a successful base then a failing exponent
halts with the exponent's exact error; nothing is written. -/
example : (program 8 .here (.simple (.local .here)) fail).run (one 4 (by decide)) =
    .error .revert :=
  (acceptance 8 (by decide) 8 (by decide)).2.2.2.2.1 _ _ _ _ _ .revert rfl rfl

/-- Through the aggregate at width 8, a failing readback keeps the exact halt. -/
example : (UnsignedCasts.castValue 8 fail).evalT (one 4 (by decide)) = .error .revert :=
  (acceptance 8 (by decide) 256 (by decide)).2.2.1 _ fail .revert rfl

#print axioms power_run
#print axioms simulates
#print axioms effect_simulates
#print axioms acceptance
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.UnsignedAcceptance
