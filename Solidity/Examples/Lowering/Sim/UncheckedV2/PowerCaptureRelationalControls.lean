import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport.Unsigned
import Solidity.Source.SemanticsExamples

/-! Inhabited relational controls for the published explicit transport programs.
These are not public elaborator receipts and do not close loweringBySimulationV3. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureRelationalControls
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport
open Solidity.Source.SemanticsExamples
local notation "srcGlob" => G0
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic
open Solidity.Goals.Shrink.Lowering

private def C : Contract := { vars := [] }
private def initial : State C [] :=
  { State.init C with tx := { selfAddress := ⟨1, by decide⟩, msgSender := ⟨2, by decide⟩ } }
private abbrev u8 := UnsignedNarrowing.ty 8 (by decide)
private abbrev i8 := SignedWidthCasts.ty 8 (by decide)
private abbrev i256 := SignedWidthCasts.ty 256 (by decide)

/-- The third caller slot is an unaffected Boolean, independent of the exponent. -/
private structure Sample (t : Source.IntTy) where
  x : Int
  y : Int
  hx : t.lo ≤ x ∧ x ≤ t.hi
  hy : u8.lo ≤ y ∧ y ≤ u8.hi

private abbrev srcCtx (t : Source.IntTy) : Source.RCtx := [.int t, .int u8, .bool]
private abbrev tgtCtx (t : Source.IntTy) : Ctx := [.val (integerPrim t), .val .uint, .val .bool]
private def source {t} (q : Sample t) : Source.EMState E0 (srcCtx t) :=
  (.cons (.int q.x q.hx) (.cons (.int q.y q.hy) (.cons (.bool true) .nil)), s0)
private def target {t} (q : Sample t) : State C (tgtCtx t) :=
  ((initial.push (t := .val .bool) true).push (t := .val .uint)
    (integerValue u8 q.y q.hy)).push (t := .val (integerPrim t)) (integerValue t q.x q.hx)
private def mapping (t : Source.IntTy) : ContextMap (srcCtx t) (tgtCtx t) :=
  ((ContextMap.empty.cons .bool (.val .bool)).cons (.int u8) (.val .uint)).cons
    (.int t) (.val (integerPrim t))
private theorem related {t} (q : Sample t) :
    (mapping t).Related (fun τ u => diagramV3.valRel τ u) (source q).1 (target q).env := by
  intro τ i
  cases i with
  | here => exact ⟨rfl, (integer_observe t q.x q.hx).symm⟩
  | there i => cases i with
    | here => exact ⟨rfl, rfl⟩
    | there i => cases i with
      | here => rfl
      | there i => nomatch i
private theorem globals {t} (q : Sample t) : diagramV3.globRel (source q).2 (target q) := by
  refine ⟨addr 1, rfl, ?_, ?_⟩
  · trivial
  · intro _; rfl
private theorem frame {t} (q : Sample t) : FrameRel (srcGlob .legacy) F0 (target q) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private def conversion (t : Source.IntTy) : Source.Conv E0.isBase E0.mapFree (.int t) (.int t) :=
  .inr rfl
private def sourceRun {t} (q : Sample t) (n : Nat) :=
  (Source.execS (srcGlob .legacy) F0 n 0 none
    (convertedPowerBlock (R := []) (M := false) t 8 (by decide)
      .here .here (.there .here) (conversion t)) (source q).1).run (.nil, (source q).2)
private def code (t : Source.IntTy) : Prog C (tgtCtx t) (captureCtx t (tgtCtx t)) :=
  captureProgram t (.user "base") (.user "result") .here .here (.there .here)

/-- Each clause has the same complete Source/target outcomes as the export. -/
private def Relations {t Δ} (q : Sample t) (emb : Thin (tgtCtx t) Δ)
    (p : Prog C (tgtCtx t) Δ) : Prop :=
  (∀ n, (sourceRun q n).1 ≠ .error .timeout →
    diagramV3.Final (mapping t) emb (sourceRun q n) (p.runF (diagramV3.fuel n) (target q))) ∧
  (∀ n n', n ≤ n' → (sourceRun q n).1 ≠ .error .timeout → sourceRun q n' = sourceRun q n) ∧
  (∀ n, p.runF n (target q) ≠ .error .diverge → ∃ j,
    diagramV3.Final (mapping t) emb (sourceRun q j) (p.runF n (target q)))

private theorem common_transport {t} (q : Sample t) :
    Relations q (captureEmb t (tgtCtx t)) (code t) := by
  exact PowerCaptureTransport.simulates (R := []) (M := false)
    (srcGlob .legacy) F0 0 none (source q) (target q) (mapping t)
    (related q) (globals q) (frame q) t 8 (by decide)
    .here .here (.there .here) .here .here (.there .here)
    rfl rfl rfl (conversion t) q.x q.y q.hx q.hy rfl rfl (.user "base") (.user "result")

private def signedFinal (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (q : Sample (SignedWidthCasts.ty width valid)) :=
  let t := SignedWidthCasts.ty width valid
  let result := integerValue t (t.wrap (q.x ^ q.y.toNat)) (t.wrap_mem _)
  (((target q).setLocal .here result).push (t := .val .uint)
    (integerValue .u256 (Source.IntTy.u256.wrap q.x) (Source.IntTy.u256.wrap_mem _))).push
    (t := .val .int) result

/-- Elaborate the heap-prefix witness before specializing the arithmetic inputs. -/
private def signedOut (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (q : Sample (SignedWidthCasts.ty width valid)) :
    Out C (target q).H (.val .int :: .val .uint :: tgtCtx (SignedWidthCasts.ty width valid)) :=
  ⟨signedFinal width valid q, List.prefix_refl _⟩

private theorem signed_run (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (q : Sample (SignedWidthCasts.ty width valid)) (n : Nat) :
    (code (SignedWidthCasts.ty width valid)).runF n (target q) = .ok (signedOut width valid q) := by
  exact signedPrefix_power_run (srcGlob .legacy) F0 (source q).2 (target q)
    width valid 8 (by decide) (.user "base") (.user "result")
    .here .here (.there .here) q.x q.y q.hx q.hy rfl rfl

private theorem signed_transport (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (q : Sample (SignedWidthCasts.ty width valid)) :
    Relations q (.drop (.drop .refl)) (code (SignedWidthCasts.ty width valid)) ∧
    FrameRel (srcGlob .legacy) F0 (signedFinal width valid q) := by
  have h := PowerCaptureTransport.signed_simulates (R := []) (M := false)
    (srcGlob .legacy) F0 0 none (source q) (target q) (mapping _)
    (related q) (globals q) (frame q) width valid 8 (by decide)
    .here .here (.there .here) .here .here (.there .here)
    rfl rfl rfl (conversion _) q.x q.y q.hx q.hy rfl rfl (.user "base") (.user "result")
  exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

private def unsigned8 : Sample u8 := ⟨20, 2, by decide, by decide⟩
private def signed8 : Sample i8 := ⟨12, 2, by decide, by decide⟩
private def signed256 : Sample i256 := ⟨0, 0, by decide, by decide⟩

/-- Full Source completion, including unchanged global/memo state and caller locals. -/
theorem unsigned8_source : sourceRun unsigned8 12 =
    (.ok (.normal ((source unsigned8).1.set .here (.int 144 (by decide)))),
      (.nil, (source unsigned8).2)) := by rfl

theorem signed8_source : sourceRun signed8 12 =
    (.ok (.normal ((source signed8).1.set .here (.int (-112) (by decide)))),
      (.nil, (source signed8).2)) := by rfl

theorem signed256_source : sourceRun signed256 12 =
    (.ok (.normal ((source signed256).1.set .here (.int 1 (by decide)))),
      (.nil, (source signed256).2)) := by rfl

/-- Exact target completion at every fuel; destination and base are the same index. -/
theorem unsigned8_target (n : Nat) : (code u8).runF n (target unsigned8) =
    .ok ⟨(target unsigned8).setLocal .here (integerValue u8 144 (by decide)),
      List.prefix_refl _⟩ := by rfl

theorem signed8_target (n : Nat) : (code i8).runF n (target signed8) =
    .ok (signedOut 8 (by decide) signed8) := signed_run 8 (by decide) signed8 n

theorem signed256_target (n : Nat) : (code i256).runF n (target signed256) =
    .ok (signedOut 256 (by decide) signed256) := signed_run 256 (by decide) signed256 n

/-- Forward/stability start from an actual completed Source execution;
backward correspondence holds for every actual completed target execution. -/
private def Checks {t Δ} (q : Sample t) (emb : Thin (tgtCtx t) Δ)
    (p : Prog C (tgtCtx t) Δ) : Prop :=
  diagramV3.Final (mapping t) emb (sourceRun q 12) (p.runF (diagramV3.fuel 12) (target q)) ∧
  (∀ n, 12 ≤ n → sourceRun q n = sourceRun q 12) ∧
  (∀ n, ∃ j, diagramV3.Final (mapping t) emb (sourceRun q j) (p.runF n (target q)))

private theorem checks_of {t Δ} (q : Sample t) (emb : Thin (tgtCtx t) Δ)
    (p : Prog C (tgtCtx t) Δ) (h : Relations q emb p)
    (srcDone : (sourceRun q 12).1 ≠ .error .timeout)
    (tgtDone : ∀ n, p.runF n (target q) ≠ .error .diverge) : Checks q emb p :=
  ⟨h.1 12 srcDone, fun n hn => h.2.1 12 n hn srcDone, fun n => h.2.2 n (tgtDone n)⟩

/-- The common published export is applied with inhabited uint8 inputs. -/
theorem unsigned8_common : Checks unsigned8 .refl (code u8) := by
  apply checks_of _ _ _ (common_transport unsigned8)
  · rw [unsigned8_source]; intro h; cases h
  · intro n; rw [unsigned8_target]; intro h; cases h

/-- Independently exercise the published unsigned export with the same completed runs. -/
theorem unsigned8_relational : Checks unsigned8 .refl
    (Unsigned.program 8 .here (.simple (.local .here)) (.simple (.local (.there .here)))) := by
  have h := Unsigned.simulates (R := []) (M := false)
    (srcGlob .legacy) F0 0 none (source unsigned8) (target unsigned8) (mapping u8)
    (related unsigned8) (globals unsigned8) (frame unsigned8) 8 (by decide) 8 (by decide)
    .here .here (.there .here) .here .here (.there .here)
    rfl rfl rfl (conversion u8) 20 2 (by decide) (by decide) rfl rfl
  apply checks_of _ _ _ ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [unsigned8_source]; intro h; cases h
  · intro n; change (code u8).runF n (target unsigned8) ≠ _
    rw [unsigned8_target]; intro h; cases h

/-- Signed8 readback is -112; the complete frame survives both fresh slots. -/
theorem signed8_relational : Checks signed8 (.drop (.drop .refl)) (code i8) ∧
    FrameRel (srcGlob .legacy) F0 (signedFinal 8 (by decide) signed8) := by
  have h := signed_transport 8 (by decide) signed8
  refine ⟨checks_of _ _ _ h.1 ?_ ?_, h.2⟩
  · rw [signed8_source]; intro h; cases h
  · intro n; rw [signed8_target]; intro h; cases h

/-- Signed256 exponent zero completes at one, with both captures and frame retained. -/
theorem signed256_relational : Checks signed256 (.drop (.drop .refl)) (code i256) ∧
    FrameRel (srcGlob .legacy) F0 (signedFinal 256 (by decide) signed256) := by
  have h := signed_transport 256 (by decide) signed256
  refine ⟨checks_of _ _ _ h.1 ?_ ?_, h.2⟩
  · rw [signed256_source]; intro h; cases h
  · intro n; rw [signed256_target]; intro h; cases h

/-- Lookups distinguish the two captures, caller alias, and unaffected local. -/
theorem signed8_slots :
    TEnv.get .here (signedFinal 8 (by decide) signed8).env = (⟨-112, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there .here) (signedFinal 8 (by decide) signed8).env = (⟨12, by decide⟩ : PrimTy.uint.Denote) ∧
    TEnv.get (.there (.there .here)) (signedFinal 8 (by decide) signed8).env = (⟨-112, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there (.there (.there (.there .here)))) (signedFinal 8 (by decide) signed8).env = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem signed256_slots :
    TEnv.get .here (signedFinal 256 (by decide) signed256).env = (⟨1, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there .here) (signedFinal 256 (by decide) signed256).env = (⟨0, by decide⟩ : PrimTy.uint.Denote) ∧
    TEnv.get (.there (.there .here)) (signedFinal 256 (by decide) signed256).env = (⟨1, by decide⟩ : PrimTy.int.Denote) ∧
    TEnv.get (.there (.there (.there (.there .here)))) (signedFinal 256 (by decide) signed256).env = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem unsigned8_unaffected :
    TEnv.get (.there (.there .here))
      ((target unsigned8).setLocal .here (integerValue u8 144 (by decide))).env = true := rfl

#print axioms unsigned8_common
#print axioms unsigned8_relational
#print axioms signed8_relational
#print axioms signed256_relational
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureRelationalControls
