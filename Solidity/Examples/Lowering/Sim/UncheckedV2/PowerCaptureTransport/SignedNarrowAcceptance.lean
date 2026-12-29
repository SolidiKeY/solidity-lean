import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.SignedNarrow
import Solidity.Source.SemanticsExamples

/-! Acceptance controls for the narrow signed power transport. Each control runs
the actual cast-capture prefix and destination write from a complete caller
state, and the relational controls also run the Source block in both pipeline
orders. The target program and its states do not depend on the pipeline; only
the Source run and the frame relation do. Admitted widths are byte multiples (`width % 8 = 0`), so int8 and int16
are the narrow widths exercised. These are not producer receipts and do not
close `loweringBySimulationV3`. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAcceptance
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport
open Solidity.Source.SemanticsExamples
local notation "srcGlob" => G0
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic
open Solidity.Goals.Shrink.Lowering

private def C : Contract := { vars := [] }
/-- Nonzero transaction globals, so an unchanged global part is observable. -/
private def initial : State C [] :=
  { State.init C with tx := { selfAddress := ⟨1, by decide⟩, msgSender := ⟨2, by decide⟩ } }
private abbrev u8 := UnsignedNarrowing.ty 8 (by decide)
private abbrev Valid (width : Nat) := width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256
private abbrev ity (width : Nat) (valid : Valid width) := SignedWidthCasts.ty width valid

/-- Caller slots: `z`, base `a`, exponent `b` and an unrelated Boolean. -/
private structure Sample (width : Nat) (valid : Valid width) where
  z : Int
  x : Int
  y : Int
  hz : (ity width valid).lo ≤ z ∧ z ≤ (ity width valid).hi
  hx : (ity width valid).lo ≤ x ∧ x ≤ (ity width valid).hi
  hy : u8.lo ≤ y ∧ y ≤ u8.hi

private abbrev srcCtx (t : Source.IntTy) : Source.RCtx := [.int t, .int t, .int u8, .bool]
private abbrev tgtCtx : Ctx := [.val .int, .val .int, .val .uint, .val .bool]

section
variable {width : Nat} {valid : Valid width}

private def source (q : Sample width valid) : Source.EMState E0 (srcCtx (ity width valid)) :=
  (.cons (.int q.z q.hz) (.cons (.int q.x q.hx) (.cons (.int q.y q.hy)
    (.cons (.bool true) .nil))), s0)
private def target (q : Sample width valid) : State C tgtCtx :=
  (((initial.push (t := .val .bool) true).push (t := .val .uint)
    (integerValue u8 q.y q.hy)).push (t := .val .int)
      (integerValue (ity width valid) q.x q.hx)).push (t := .val .int)
        (integerValue (ity width valid) q.z q.hz)
private def mapping (width : Nat) (valid : Valid width) :
    ContextMap (srcCtx (ity width valid)) tgtCtx :=
  (((ContextMap.empty.cons .bool (.val .bool)).cons (.int u8) (.val .uint)).cons
    (.int (ity width valid)) (.val .int)).cons (.int (ity width valid)) (.val .int)
private theorem related (q : Sample width valid) :
    (mapping width valid).Related (fun τ u => diagramV3.valRel τ u) (source q).1
      (target q).env := by
  intro τ i
  cases i with
  | here => exact ⟨rfl, (integer_observe _ q.z q.hz).symm⟩
  | there i => cases i with
    | here => exact ⟨rfl, (integer_observe _ q.x q.hx).symm⟩
    | there i => cases i with
      | here => exact ⟨rfl, rfl⟩
      | there i => cases i with
        | here => rfl
        | there i => nomatch i
private theorem globals (q : Sample width valid) :
    diagramV3.globRel (source q).2 (target q) := by
  refine ⟨addr 1, rfl, ?_, ?_⟩
  · trivial
  · intro _; rfl
private theorem frame (p : Roadmap.Pipeline) (q : Sample width valid) :
    FrameRel (srcGlob p) F0 (target q) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private def conversion (t : Source.IntTy) : Source.Conv E0.isBase E0.mapFree (.int t) (.int t) :=
  .inr rfl

/-- `unchecked { dest = a ** b; }` in the Source, in pipeline order `p`. -/
private def sourceRun (p : Roadmap.Pipeline) (q : Sample width valid)
    (dest : Source.Idx (srcCtx (ity width valid)) (.int (ity width valid))) (n : Nat) :=
  (Source.execS (srcGlob p) F0 n 0 none
    (convertedPowerBlock (R := []) (M := false) (ity width valid) 8 (by decide)
      dest (.there .here) (.there (.there .here)) (conversion _)) (source q).1).run
        (.nil, (source q).2)

/-- The common capture program: base `a`, exponent `b`, destination `out`. -/
private def code (width : Nat) (valid : Valid width) (out : Idx tgtCtx (.val .int)) :
    Prog C tgtCtx (.val .int :: .val .uint :: tgtCtx) :=
  captureProgram (ity width valid) (.user "base") (.user "result") out (.there .here)
    (.there (.there .here))

/-- The complete state the transport returns: destination write, base word
capture and result capture over the unchanged caller state. -/
private def final (q : Sample width valid) (out : Idx tgtCtx (.val .int)) :
    State C (.val .int :: .val .uint :: tgtCtx) :=
  let t := ity width valid
  let result := integerValue t (t.wrap (q.x ^ q.y.toNat)) (t.wrap_mem _)
  (((target q).setLocal out result).push (t := .val .uint)
    (integerValue .u256 (Source.IntTy.u256.wrap q.x) (Source.IntTy.u256.wrap_mem _))).push
    (t := .val .int) result

/-- Every clause the exported transport gives at this fixture. -/
private def Accepted (p : Roadmap.Pipeline) (q : Sample width valid)
    (dest : Source.Idx (srcCtx (ity width valid)) (.int (ity width valid)))
    (out : Idx tgtCtx (.val .int)) : Prop :=
  let emb : Thin tgtCtx (.val .int :: .val .uint :: tgtCtx) := .drop (.drop .refl)
  let prog := code width valid out
  (∀ n, (sourceRun p q dest n).1 ≠ .error .timeout → diagramV3.Final (mapping width valid) emb
    (sourceRun p q dest n) (prog.runF (diagramV3.fuel n) (target q))) ∧
  (∀ n n', n ≤ n' → (sourceRun p q dest n).1 ≠ .error .timeout →
    sourceRun p q dest n' = sourceRun p q dest n) ∧
  (∀ n, prog.runF n (target q) ≠ .error .diverge → ∃ j,
    diagramV3.Final (mapping width valid) emb (sourceRun p q dest j) (prog.runF n (target q))) ∧
  (∀ n, prog.runF n (target q) = .ok ⟨final q out, List.prefix_refl _⟩) ∧
  FrameRel (srcGlob p) F0 (final q out) ∧
  ((mapping width valid).wk emb).Related (fun τ u => diagramV3.valRel τ u)
    ((source q).1.set dest (Source.intWrap (ity width valid) (q.x ^ q.y.toNat)))
    (final q out).env ∧
  diagramV3.globRel (source q).2 (final q out)

private theorem accepted (p : Roadmap.Pipeline) (q : Sample width valid)
    (dest : Source.Idx (srcCtx (ity width valid)) (.int (ity width valid)))
    (out : Idx tgtCtx (.val .int))
    (destMap : (mapping width valid).slot dest = ⟨.val .int, out⟩) :
    Accepted p q dest out :=
  PowerCaptureTransport.transport (R := []) (M := false) (srcGlob p) F0 0 none (source q)
    (target q) (mapping width valid) (related q) (globals q) (frame p q) (ity width valid)
    8 (by decide) dest (.there .here) (.there (.there .here)) out (.there .here)
    (.there (.there .here)) destMap rfl rfl (conversion _) q.x q.y q.hx q.hy rfl rfl
    (.user "base") (.user "result")

/-- Forward and stability from the completed Source run at fuel 12, and
backward correspondence for every target fuel. -/
private def Checks (p : Roadmap.Pipeline) (q : Sample width valid)
    (dest : Source.Idx (srcCtx (ity width valid)) (.int (ity width valid)))
    (out : Idx tgtCtx (.val .int)) : Prop :=
  let emb : Thin tgtCtx (.val .int :: .val .uint :: tgtCtx) := .drop (.drop .refl)
  let prog := code width valid out
  diagramV3.Final (mapping width valid) emb (sourceRun p q dest 12)
    (prog.runF (diagramV3.fuel 12) (target q)) ∧
  (∀ n, 12 ≤ n → sourceRun p q dest n = sourceRun p q dest 12) ∧
  (∀ n, ∃ j, diagramV3.Final (mapping width valid) emb (sourceRun p q dest j)
    (prog.runF n (target q)))

private theorem checks_of (p : Roadmap.Pipeline) (q : Sample width valid)
    (dest : Source.Idx (srcCtx (ity width valid)) (.int (ity width valid)))
    (out : Idx tgtCtx (.val .int)) (h : Accepted p q dest out)
    (srcDone : (sourceRun p q dest 12).1 ≠ .error .timeout) : Checks p q dest out :=
  ⟨h.1 12 srcDone, fun n hn => h.2.1 12 n hn srcDone,
    fun n => h.2.2.1 n (by rw [h.2.2.2.1 n]; intro e; cases e)⟩

end

private abbrev i8 := ity 8 (by decide)
private abbrev i16 := ity 16 (by decide)

/-! ### int8 -/

/-- `int8 z = 7; int8 a = -3; uint8 b = 5;` -/
private def negOdd8 : Sample 8 (by decide) := ⟨7, -3, 5, by decide, by decide, by decide⟩
/-- `int8 z = 7; int8 a = -5; uint8 b = 4;` -/
private def negEven8 : Sample 8 (by decide) := ⟨7, -5, 4, by decide, by decide, by decide⟩

/-- `unchecked { a = a ** b; }` with `a = -3, b = 5`: `-243` wraps to `13`
through the shifted-modulus readback; destination equals the base. Both
pipeline orders complete in the Source, the actual prefix returns the complete
state at every fuel, and `z`, `b`, the Boolean and the globals are unchanged. -/
theorem int8_alias_negative_odd (p : Roadmap.Pipeline) :
    sourceRun p negOdd8 (.there .here) 12 =
      (.ok (.normal ((source negOdd8).1.set (.there .here) (.int 13 (by decide)))),
        (.nil, (source negOdd8).2)) ∧
    Checks p negOdd8 (.there .here) (.there .here) ∧
    (∀ n, (code 8 (by decide) (.there .here)).runF n (target negOdd8) =
      .ok ⟨(((target negOdd8).setLocal (.there .here) ⟨13, by decide⟩).push
        (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639933, by decide⟩).push
        (t := .val .int) ⟨13, by decide⟩, List.prefix_refl _⟩) ∧
    FrameRel (srcGlob p) F0 (final negOdd8 (.there .here)) ∧
    diagramV3.globRel (source negOdd8).2 (final negOdd8 (.there .here)) ∧
    (final negOdd8 (.there .here)).glob = (target negOdd8).glob ∧
    TEnv.get (.there (.there .here)) (final negOdd8 (.there .here)).env =
      (⟨7, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there (.there (.there (.there .here)))) (final negOdd8 (.there .here)).env =
      (⟨5, by decide⟩ : PrimTy.uint.Denote) ∧
    TEnv.get (.there (.there (.there (.there (.there .here))))) (final negOdd8 (.there .here)).env =
      true := by
  have h := accepted p negOdd8 (.there .here) (.there .here) rfl
  have src : sourceRun p negOdd8 (.there .here) 12 =
      (.ok (.normal ((source negOdd8).1.set (.there .here) (.int 13 (by decide)))),
        (.nil, (source negOdd8).2)) := by cases p <;> rfl
  refine ⟨src, checks_of p _ _ _ h (by rw [src]; intro e; cases e),
    fun n => by rw [h.2.2.2.1 n]; rfl, h.2.2.2.2.1, h.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-- `unchecked { z = a ** b; }` with `a = -5, b = 4`: `625` wraps to `113`;
destination distinct from the base. The base `a`, `b`, the Boolean and the
globals are unchanged, in both pipeline orders. -/
theorem int8_distinct_negative_even (p : Roadmap.Pipeline) :
    sourceRun p negEven8 .here 12 =
      (.ok (.normal ((source negEven8).1.set .here (.int 113 (by decide)))),
        (.nil, (source negEven8).2)) ∧
    Checks p negEven8 .here .here ∧
    (∀ n, (code 8 (by decide) .here).runF n (target negEven8) =
      .ok ⟨(((target negEven8).setLocal .here ⟨113, by decide⟩).push
        (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639931, by decide⟩).push
        (t := .val .int) ⟨113, by decide⟩, List.prefix_refl _⟩) ∧
    FrameRel (srcGlob p) F0 (final negEven8 .here) ∧
    diagramV3.globRel (source negEven8).2 (final negEven8 .here) ∧
    (final negEven8 .here).glob = (target negEven8).glob ∧
    TEnv.get (.there (.there (.there .here))) (final negEven8 .here).env =
      (⟨-5, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there (.there (.there (.there .here)))) (final negEven8 .here).env =
      (⟨4, by decide⟩ : PrimTy.uint.Denote) ∧
    TEnv.get (.there (.there (.there (.there (.there .here))))) (final negEven8 .here).env =
      true := by
  have h := accepted p negEven8 .here .here rfl
  have src : sourceRun p negEven8 .here 12 =
      (.ok (.normal ((source negEven8).1.set .here (.int 113 (by decide)))),
        (.nil, (source negEven8).2)) := by cases p <;> rfl
  refine ⟨src, checks_of p _ _ _ h (by rw [src]; intro e; cases e),
    fun n => by rw [h.2.2.2.1 n]; rfl, h.2.2.2.2.1, h.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-! ### int16 -/

/-- `int16 z = 7; int16 a = -200; uint8 b = 2;` -/
private def negEven16 : Sample 16 (by decide) := ⟨7, -200, 2, by decide, by decide, by decide⟩
/-- `int16 z = 7; int16 a = -40; uint8 b = 3;` -/
private def negOdd16 : Sample 16 (by decide) := ⟨7, -40, 3, by decide, by decide, by decide⟩

/-- `unchecked { a = a ** b; }` with `a = -200, b = 2`: `40000` wraps to
`-25536`; destination equals the base, in both pipeline orders. -/
theorem int16_alias_negative_even (p : Roadmap.Pipeline) :
    sourceRun p negEven16 (.there .here) 12 =
      (.ok (.normal ((source negEven16).1.set (.there .here) (.int (-25536) (by decide)))),
        (.nil, (source negEven16).2)) ∧
    Checks p negEven16 (.there .here) (.there .here) ∧
    (∀ n, (code 16 (by decide) (.there .here)).runF n (target negEven16) =
      .ok ⟨(((target negEven16).setLocal (.there .here) ⟨-25536, by decide⟩).push
        (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639736, by decide⟩).push
        (t := .val .int) ⟨-25536, by decide⟩, List.prefix_refl _⟩) ∧
    FrameRel (srcGlob p) F0 (final negEven16 (.there .here)) ∧
    diagramV3.globRel (source negEven16).2 (final negEven16 (.there .here)) ∧
    (final negEven16 (.there .here)).glob = (target negEven16).glob ∧
    TEnv.get (.there (.there .here)) (final negEven16 (.there .here)).env =
      (⟨7, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there (.there (.there (.there .here)))) (final negEven16 (.there .here)).env =
      (⟨2, by decide⟩ : PrimTy.uint.Denote) ∧
    TEnv.get (.there (.there (.there (.there (.there .here))))) (final negEven16 (.there .here)).env =
      true := by
  have h := accepted p negEven16 (.there .here) (.there .here) rfl
  have src : sourceRun p negEven16 (.there .here) 12 =
      (.ok (.normal ((source negEven16).1.set (.there .here) (.int (-25536) (by decide)))),
        (.nil, (source negEven16).2)) := by cases p <;> rfl
  refine ⟨src, checks_of p _ _ _ h (by rw [src]; intro e; cases e),
    fun n => by rw [h.2.2.2.1 n]; rfl, h.2.2.2.2.1, h.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-- `unchecked { z = a ** b; }` with `a = -40, b = 3`: `-64000` wraps to
`1536`; destination distinct, base unchanged, in both pipeline orders. -/
theorem int16_distinct_negative_odd (p : Roadmap.Pipeline) :
    sourceRun p negOdd16 .here 12 =
      (.ok (.normal ((source negOdd16).1.set .here (.int 1536 (by decide)))),
        (.nil, (source negOdd16).2)) ∧
    Checks p negOdd16 .here .here ∧
    (∀ n, (code 16 (by decide) .here).runF n (target negOdd16) =
      .ok ⟨(((target negOdd16).setLocal .here ⟨1536, by decide⟩).push
        (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639896, by decide⟩).push
        (t := .val .int) ⟨1536, by decide⟩, List.prefix_refl _⟩) ∧
    FrameRel (srcGlob p) F0 (final negOdd16 .here) ∧
    diagramV3.globRel (source negOdd16).2 (final negOdd16 .here) ∧
    (final negOdd16 .here).glob = (target negOdd16).glob ∧
    TEnv.get (.there (.there (.there .here))) (final negOdd16 .here).env =
      (⟨-40, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there (.there (.there (.there .here)))) (final negOdd16 .here).env =
      (⟨3, by decide⟩ : PrimTy.uint.Denote) ∧
    TEnv.get (.there (.there (.there (.there (.there .here))))) (final negOdd16 .here).env =
      true := by
  have h := accepted p negOdd16 .here .here rfl
  have src : sourceRun p negOdd16 .here 12 =
      (.ok (.normal ((source negOdd16).1.set .here (.int 1536 (by decide)))),
        (.nil, (source negOdd16).2)) := by cases p <;> rfl
  refine ⟨src, checks_of p _ _ _ h (by rw [src]; intro e; cases e),
    fun n => by rw [h.2.2.2.1 n]; rfl, h.2.2.2.2.1, h.2.2.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-! ### Exact halts

These are target-side controls of the actual prefix; they state no Source halt.
The readback itself (add, mod by a nonzero literal, sub, `toInt`) never fails
on a word, and `powW` fails only through its exponent, so the readback error is
an exponent failure carried through `SignedNarrow.readback_error`: it differs
from the exponent-error control in width, destination and route, not in cause. -/

private def fail {Γ : Ctx} : Val C Γ .uint :=
  .binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide)))

/-- int8, destination equals the base: any exponent halt `e`, evaluated behind
the actual base capture of `-3`, is the halt of the whole prefix; nothing is
assigned. -/
theorem int8_exponent_error (e : THalt) (exponent : Val C (.val .uint :: tgtCtx) .uint)
    (failed : exponent.evalT ((target negOdd8).push (t := .val .uint)
      ⟨115792089237316195423570985008687907853269984665640564039457584007913129639933, by decide⟩) =
        .error e) :
    (signedPrefix 8 (.user "base") (.user "result") (.there .here)
      (.simple (.local (.there .here))) exponent).run (target negOdd8) = .error e := by
  apply SignedNarrow.exponent_error (word :=
    ⟨115792089237316195423570985008687907853269984665640564039457584007913129639933, by decide⟩)
  · rfl
  · exact failed

/-- `a = a ** (1 / 0)` at int8 reverts, exactly. -/
theorem int8_exponent_revert :
    (signedPrefix 8 (.user "base") (.user "result") (.there .here)
      (.simple (.local (.there .here))) fail).run (target negOdd8) = .error .revert :=
  int8_exponent_error .revert fail rfl

/-- int16, destination distinct: a failing power word keeps its exact halt `e`
through the shifted-modulus readback (`SignedNarrow.readback_error`) after the
actual base capture of `-40`; nothing is assigned. -/
theorem int16_readback_error (e : THalt) (exponent : Val C (.val .uint :: tgtCtx) .uint)
    (failed : (Val.binop .powW rfl rfl (.simple (.local .here)) exponent).evalT
      ((target negOdd16).push (t := .val .uint)
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639896, by decide⟩) =
          .error e) :
    (signedPrefix 16 (.user "base") (.user "result") .here
      (.simple (.local (.there .here))) exponent).run (target negOdd16) = .error e :=
  signedPrefix_result_error _ 16 _ _ _ _ _
    ⟨115792089237316195423570985008687907853269984665640564039457584007913129639896, by decide⟩
    e rfl (SignedNarrow.readback_error _ _ _ _ e failed)

/-- `z = a ** (1 / 0)` at int16 reverts, exactly. -/
theorem int16_readback_revert :
    (signedPrefix 16 (.user "base") (.user "result") .here
      (.simple (.local (.there .here))) fail).run (target negOdd16) = .error .revert :=
  int16_readback_error .revert fail rfl

#print axioms int8_alias_negative_odd
#print axioms int8_distinct_negative_even
#print axioms int16_alias_negative_even
#print axioms int16_distinct_negative_odd
#print axioms int8_exponent_error
#print axioms int8_exponent_revert
#print axioms int16_readback_error
#print axioms int16_readback_revert
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrowAcceptance
