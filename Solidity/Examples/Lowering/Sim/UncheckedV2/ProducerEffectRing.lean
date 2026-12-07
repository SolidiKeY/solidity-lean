import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerEffectRing
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerEffectRing
open Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerEffectRing
open Solidity.Source.SemanticsExamples
open Solidity.Lowering.V07

private def target : State contract [.val .uint, .val .uint, .val .uint] :=
  (((State.init contract).push (integerValue .u256 7 (by decide))).push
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

#print axioms source_block

#print axioms skipped_read
#print axioms candidate_accepted
#print axioms resolved_eq
#print axioms typed
#print axioms source_rhs
#print axioms candidate_run
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerEffectRing
