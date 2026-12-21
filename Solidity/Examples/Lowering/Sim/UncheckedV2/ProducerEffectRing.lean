import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation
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
its complete Source result is destination5 and operand7. This theorem does not
assert an end-to-end production receipt. -/
theorem alias_source_block :
    (Source.execS (G0 .legacy) F0 12 0 none
      (.block aliasTyped.toR) source.1).run (.nil, source.2) =
      (.ok (.normal ((source.1.set (.there .here) (.int 7 (by decide))).set
        .here (.int 5 (by decide)))), (.nil, source.2)) := source_block

/-- The primitive intrinsic lookup still aliases distinct Source spellings.
This kernel check reports existing lookup behavior; it implements no repair. -/
theorem alias_selected :
    synth contract (ECtx.toNCtx [("se01", .val .uint), ("se1", .val .uint), ("a", .val .uint)])
      (.name "se1") = .ok (.val .uint (.simple (.local .here))) := by
  rw [synth]
  rfl

#print axioms aliasTyped
#print axioms alias_source_block
#print axioms alias_selected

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
