import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

-- Check each proof before elaborating the next to bound retained proof-task memory.
set_option Elab.async false

namespace Solidity.Examples.Lowering.Sim.UncheckedEffectPower
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.UncheckedV2.EffectPower
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

private abbrev u : Source.IntTy := UnsignedNarrowing.ty 8 (by decide)
private abbrev s : Source.IntTy := SignedWidthCasts.ty 8 (by decide)
private def aliasMap := (ContextMap.empty.cons (.int u) (.val .uint)).cons (.int u) (.val .uint)
private def signedMap := ((ContextMap.empty.cons (.int .u256) (.val .uint)).cons
  (.int s) (.val .int)).cons (.int s) (.val .int)

/-- `unchecked { a = (i = a) ** i; }`: the destination aliases the base read,
and the exponent aliases the base write. Legacy gives 8; viaIR gives 4. -/
theorem alias_control {E : Source.Env} {C : Contract}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (initial : State C [])
    (glob : diagramV3.globRel st initial) (frame : FrameRel G F initial) :
    let target := (initial.push (t := .val .uint) (integerValue u 2 (by decide))).push
      (t := .val .uint) (integerValue u 3 (by decide))
    let program : Prog C [.val .uint, .val .uint] [.val .uint, .val .uint] :=
      .cons (Solidity.Lowering.G17.storePrimitiveOperand (.there .here)
        (operand u G.pipeline .here (.there .here) .here)) .nil
    ∀ n, program.runF n target = .ok (⟨(target.setLocal .here (integerValue u 2 (by decide))).setLocal
      (.there .here) (integerValue u (if G.pipeline = .legacy then 8 else 4)
        (by cases G.pipeline <;> decide)), List.prefix_refl _⟩ : Out C target.H _) := by
  let source : Source.EMState E [.int u, .int u] :=
    (.cons (.int 3 (by decide)) (.cons (.int 2 (by decide)) .nil), st)
  let target := (initial.push (t := .val .uint) (integerValue u 2 (by decide))).push
    (t := .val .uint) (integerValue u 3 (by decide))
  have related : aliasMap.Related (fun τ v => diagramV3.valRel τ v) source.1 target.env := by
    intro τ i
    cases i with
    | here => exact ⟨rfl, integer_related u 3 (by decide)⟩
    | there i => cases i with
      | here => exact ⟨rfl, integer_related u 2 (by decide)⟩
      | there i => cases i
  let y : Int := if G.pipeline = .legacy then 3 else 2
  have hy : u.lo ≤ y ∧ y ≤ u.hi := by dsimp only [y]; cases G.pipeline <;> decide
  have read : (readLocals G.pipeline source.1 .here (.int 2 (by decide))).get .here =
      .int y hy := by
    cases order : G.pipeline <;>
      simp only [y, order, reduceCtorEq, if_true, if_false] <;> rfl
  have result := simulates (R := []) (M := false) G F 0 none source target aliasMap related glob frame
    u 8 (by decide) (.there .here) .here (.there .here) .here
    (.there .here) .here (.there .here) .here rfl rfl rfl rfl (.inl rfl)
    2 y (by decide) hy rfl read _ rfl
  dsimp only
  intro n
  have exactState := result.2.2.2.1 n
  cases order : G.pipeline <;> simpa only [y, order, reduceCtorEq, if_true, if_false] using exactState

/-- `unchecked { i = (i = a) ** e; }` with int8 a=-3 and uint256 e=3.
The final destination overwrites the intermediate base write with -27. -/
theorem signed_control {E : Source.Env} {C : Contract}
    (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) (initial : State C [])
    (glob : diagramV3.globRel st initial) (frame : FrameRel G F initial) :
    let target := ((initial.push (t := .val .uint) (integerValue .u256 3 (by decide))).push
      (t := .val .int) (integerValue s (-3) (by decide))).push
      (t := .val .int) (integerValue s 7 (by decide))
    let program : Prog C [.val .int, .val .int, .val .uint] [.val .int, .val .int, .val .uint] :=
      .cons (Solidity.Lowering.G17.storePrimitiveOperand .here
        (operand s G.pipeline .here (.there .here) (.there (.there .here)))) .nil
    ∀ n, program.runF n target = .ok (⟨(target.setLocal .here (integerValue s (-3) (by decide))).setLocal
      .here (integerValue s (-27) (by decide)), List.prefix_refl _⟩ : Out C target.H _) := by
  let source : Source.EMState E [.int s, .int s, .int .u256] :=
    (.cons (.int 7 (by decide)) (.cons (.int (-3) (by decide)) (.cons (.int 3 (by decide)) .nil)), st)
  let target := ((initial.push (t := .val .uint) (integerValue .u256 3 (by decide))).push
    (t := .val .int) (integerValue s (-3) (by decide))).push
    (t := .val .int) (integerValue s 7 (by decide))
  have related : signedMap.Related (fun τ v => diagramV3.valRel τ v) source.1 target.env := by
    intro τ i
    cases i with
    | here => exact ⟨rfl, integer_related s 7 (by decide)⟩
    | there i => cases i with
      | here => exact ⟨rfl, integer_related s (-3) (by decide)⟩
      | there i => cases i with
        | here => exact ⟨rfl, integer_related .u256 3 (by decide)⟩
        | there i => cases i
  have read : (readLocals G.pipeline source.1 .here (.int (-3) (by decide))).get
      (.there (.there .here)) = .int 3 (by decide) := by cases G.pipeline <;> rfl
  have result := simulates (R := []) (M := false) G F 0 none source target signedMap related glob frame
    s 256 (by decide) .here .here (.there .here) (.there (.there .here))
    .here .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl (.inl rfl)
    (-3) 3 (by decide) (by decide) rfl read _ rfl
  exact result.2.2.2.1

#print axioms simulates
#print axioms alias_control
#print axioms signed_control
end Solidity.Examples.Lowering.Sim.UncheckedEffectPower
