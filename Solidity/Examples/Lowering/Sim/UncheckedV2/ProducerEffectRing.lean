import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerEffectRing
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerEffectRing
open Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerEffectRing
open Solidity.Source.SemanticsExamples
open Solidity.Lowering.V07
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering

private def initial : State contract [] :=
  { State.init contract with tx := { selfAddress := ⟨1, by decide⟩, msgSender := ⟨2, by decide⟩ } }

private def target : State contract [.val .uint, .val .uint, .val .uint] :=
  ((initial.push (integerValue .u256 7 (by decide))).push
    (integerValue .u256 2 (by decide))).push (integerValue .u256 0 (by decide))

private def source : Source.EMState E0 [.int .u256, .int .u256, .int .u256] :=
  (.cons (.int 0 (by decide)) (.cons (.int 2 (by decide))
    (.cons (.int 7 (by decide)) .nil)), s0)

/-- Close the actual placed output in a test block, then observe caller locals.
This added block restores temporaries without changing the caller writes.
The counter pair also detects omitted/extra captures. -/
def probe (i : String) (alias : Bool := false) : Except String (Int × Int × Nat × Nat) := do
  let (program, before, after) ← produce i alias
  match (Prog.cons (.block program.2) .nil).runF 0 target with
  | .error _ => throw "target halted"
  | .ok result => pure ((TEnv.get .here result.st.env).val,
      (TEnv.get (.there .here) result.st.env).val, before.1.2, after.1.2)

/-- info: Except.ok (5, 7, 10, 12) -/
#guard_msgs in
#eval probe "i"
/-- info: Except.ok (0, 7, 10, 11) -/
#guard_msgs in
#eval probe "se0"
/-- info: Except.ok (0, 0, 10, 11) -/
#guard_msgs in
#eval probe "se0" true

/-- Executable printed-shape comparison of the closed producer output and the
candidate. This proves neither structural equality nor a kernel receipt. -/
def shape : Except String Bool := do
  let (program, _, _) ← produce "se0"
  let names := [Var.user "z", Var.fresh "se" 0, Var.user "a"]
  pure ((Prog.cons (.block program.2) .nil).toStr names == candidate.toStr names)
/-- info: Except.ok true -/
#guard_msgs in
#eval shape

/-- The legacy Source RHS reads the old right local, then writes seven. -/
theorem source_rhs (fuel : Nat) :
    (Source.evalE (G0 .legacy) {F0 with checked := false} (fuel + 4)
      (.binary .sub (.assign (.local (.there .here))
        (.local (.there (.there .here)))) (.local (.there .here)))).run source =
      (.ok (.val (.int 5 (by decide))),
        (source.1.set (.there .here) (.int 7 (by decide)), source.2)) :=
  source_assign_sub_run _ _ fuel source .u256 (.there .here) (.there (.there .here))
    7 2 (by decide) (by decide) rfl rfl (by decide)

/-- The candidate's entire result restores its temporary and retains both
writes. Unlike the preceding executable checks, this equality is kernel checked. -/
theorem candidate_run (fuel : Nat) : candidate.runF fuel target =
    .ok (⟨(target.setLocal (.there .here) (integerValue .u256 7 (by decide))).setLocal
      .here (integerValue .u256 0 (by decide)), List.prefix_refl _⟩) := by
  rfl


/-- The typed unchecked Source block keeps both writes and its complete memo
state. Its destination is five, whereas the producer control above yields zero. -/
theorem source_block :
    (Source.execS (G0 .legacy) F0 12 0 none
      (.block typed.toR) source.1).run (.nil, source.2) =
      (.ok (.normal ((source.1.set (.there .here) (.int 7 (by decide))).set
        .here (.int 5 (by decide)))), (.nil, source.2)) := by
  rfl


/-- Positional correspondence for all three primitive caller locals. -/
private def mapping :
    ContextMap [.int .u256, .int .u256, .int .u256]
      [.val .uint, .val .uint, .val .uint] :=
  ((ContextMap.empty.cons (.int .u256) (.val .uint)).cons
    (.int .u256) (.val .uint)).cons (.int .u256) (.val .uint)

/-- The mismatch is not caused by unrelated initial locals. -/
theorem initial_related :
    mapping.Related (fun τ u => diagramV3.valRel τ u) source.1 target.env := by
  intro τ i
  cases i with
  | here => exact ⟨rfl, rfl⟩
  | there i => cases i with
    | here => exact ⟨rfl, rfl⟩
    | there i => cases i with
      | here => exact ⟨rfl, rfl⟩
      | there i => nomatch i

theorem initial_globals : diagramV3.globRel source.2 target := by
  refine ⟨addr 1, rfl, ?_, ?_⟩
  · trivial
  · intro _
    rfl

theorem initial_frame : FrameRel (G0 .legacy) F0 target :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At every target horizon, the complete candidate result violates the
published final-state relation at the destination slot. Actual producer
provenance remains the executable probe above, not a premise of this theorem. -/
theorem candidate_not_final (fuel : Nat) :
    ¬ diagramV3.Final mapping .refl
      ((Source.execS (G0 .legacy) F0 12 0 none
        (.block typed.toR) source.1).run (.nil, source.2))
      (candidate.runF fuel target) := by
  rw [source_block, candidate_run]
  intro final
  have dest := final.1 (.here : Source.Idx [.int .u256, .int .u256, .int .u256] (.int .u256))
  have impossible : (5 : Int) = 0 := Option.some.inj dest.2
  omega

/-- Review the H8250 candidate using actual producer output. All contexts
have the same three uint slots; only their raw spellings change. -/
def probeV2 (dest i : String) : Except String (Int × Int × Nat × Nat) := do
  let ec : ECtx := [(dest, .val .uint), (i, .val .uint), ("a", .val .uint)]
  let (program, before, after) ← produceV2 contract ec scope .sub dest i "a" 10 {}
  match (Prog.cons (.block program.2) .nil).runF 0 target with
  | .error _ => throw "target halted"
  | .ok result => pure ((TEnv.get .here result.st.env).val,
      (TEnv.get (.there .here) result.st.env).val, before.1.2, after.1.2)

/-- info: Except.ok (5, 7, 10, 12) -/
#guard_msgs in
#eval probeV2 "z" "se0"

-- Distinct raw identifiers still collide in the intrinsic name representation.
-- This is a rejection control for adoption, not an accepted-input exclusion.
/-- info: Except.ok (7, 2, 10, 12) -/
#guard_msgs in
#eval probeV2 "se01" "se1"

private def aliasLocals : List (String × Source.STy) :=
  [("se01", .int .u256), ("se1", .int .u256), ("a", .int .u256)]
private def aliasItems : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident "se01") (.addSub .sub
      (.assign .assign (.ident "se1") (.ident "a")) (.ident "se1")))))) .nil))) .nil

/-- `unchecked { se01 = (se1 = a) - se1; }` accepts both distinct raw
identifiers at the same primitive type, without a new name restriction. -/
private def aliasTyped : Source.ItemsD sourceContext aliasLocals aliasItems aliasLocals := by
  have a : Source.Typed (sourceContext.at aliasLocals) (.ident "a") (.int .u256) :=
    .loc (i := 2) rfl rfl
  have i : Source.Typed (sourceContext.at aliasLocals) (.ident "se1") (.int .u256) :=
    .loc (i := 1) rfl rfl
  have write : Source.Typed (sourceContext.at aliasLocals)
      (.assign .assign (.ident "se1") (.ident "a")) (.int .u256) :=
    .assign (.loc (i := 1) rfl rfl) a rfl rfl
  exact .unchecked (.stmt (.expr (.assign (.loc (i := 0) rfl rfl)
    (.arith rfl write i rfl rfl rfl) rfl rfl) rfl) .nil) .nil

/-- The accepted alias-spelling block resolves to the same Source computation:
its complete Source result is destination5 and operand7, not producer7 and2. -/
theorem alias_source_block :
    (Source.execS (G0 .legacy) F0 12 0 none
      (.block aliasTyped.toR) source.1).run (.nil, source.2) =
      (.ok (.normal ((source.1.set (.there .here) (.int 7 (by decide))).set
        .here (.int 5 (by decide)))), (.nil, source.2)) := source_block

/-- The primitive intrinsic lookup still aliases distinct Source spellings.
This kernel check identifies why the versioned scope guard alone is insufficient. -/
theorem alias_selected :
    synth contract (ECtx.toNCtx [("se01", .val .uint), ("se1", .val .uint), ("a", .val .uint)])
      (.name "se1") = .ok (.val .uint (.simple (.local .here))) := by
  rw [synth]
  rfl

/-- The guarded entry actually captures the incoming se0 read. -/
theorem captureV2_se0 : captureExpr contract (.name "se0") (scopeV2 locals scope)
    (locals, 10) {} =
    .ok ((([.of locals.toNCtx (.declLocal .uint (.fresh "se" 10)
      (some (.simple (.local (.there .here)))))], .name "se10"),
      (("se10", .val .uint 256 []) :: locals, 11)), {}) := by
  have hs : synth contract locals.toNCtx (.name "se0") =
      .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se0" = .fresh "se" 0 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [show (contract.rootType "se0").isSome = false from rfl, TExpr.toVal?]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
    show (scopeV2 locals scope).mutableFreshNames.contains "se0" = true from rfl,
    Bool.or_true, Bool.true_or, ↓reduceIte, hs]
  rfl

#print axioms aliasTyped
#print axioms alias_source_block
#print axioms alias_selected
#print axioms scopeV2_contains
#print axioms captureV2_se0

#print axioms initial_related
#print axioms initial_globals
#print axioms initial_frame
#print axioms candidate_not_final

#print axioms source_block

#print axioms skipped_read
#print axioms candidate_accepted
#print axioms resolved_eq
#print axioms typed
#print axioms source_rhs
#print axioms candidate_run
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerEffectRing
