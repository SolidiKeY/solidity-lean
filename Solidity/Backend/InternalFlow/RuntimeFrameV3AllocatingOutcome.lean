import Solidity.Backend.InternalFlow.RuntimeFrameV3ArgumentCalleeFailure

/-! Uniform zero/return/read-failure transport for the existing allocating
countdown image. Demand is source-computed for this family; it is not an
approved-profile predicate or a replacement for the published loop cost.
Successful-return frame obligations are required only on the returning path. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.AllocatingOutcome
open Evm Evm.Memory RecursiveSource RecursiveActivation GuardedRecursion GuardedPrefixes
abbrev A : RefTy := CountdownWitness.A

/-- A bad first read is reached after one allocation, not count allocations. -/
def demand (count length : Nat) : Nat := if count≤length then 4*count else 4

structure ReturnRoom {Γ : Ctx} (b frame need lo pointer bottom start count : Nat)
 (F : Frag Γ) (before : Machine) : Prop where
 prefixBound : b+need≤lo
 boundary : lo≤frame
 pointerAbove : lo≤pointer
 pointerBelow : pointer<frame
 bottomAbove : lo≤bottom
 bottomBelow : bottom<frame
 current : before.mem pointer=.val (wmod start)
 bottomValue : before.mem bottom=.val (wmod start)
 localBound : 0<count → b+Γ.length+2<lo
 payload : 0<count → lo≤start
 pointerBefore : 0<count → pointer<start
 savedRoom : 0<count → start+2*count≤frame
 savedFits : 0<count → start+2*count<W
 bottomLocal : 0<count → b+Γ.length+2<bottom
 bottomBefore : 0<count → bottom<start
 separate : 0<count → bottom≠pointer
 notFragile : 0<count → ∀ {R : RefTy} (i : Idx Γ (.alias R)), F.get i≠.fragile


namespace Checks
open CountdownWitness
abbrev Γ := MemoryArgument.Γ
abbrev F := MemoryArgument.F
abbrev caller := MemoryArgument.caller
abbrev ref := Evm.Memory.CompileExamples.r1

namespace Positive
abbrev checked := ArgumentEntry.Checks.checked

theorem room : ReturnRoom 1 16 checked.need 7 8 7 10 1 (checked.frag.restrict Γ) MemoryArgument.input where
 prefixBound := by rw [ArgumentEntry.Checks.need_eq];decide
 boundary := by decide
 pointerAbove := by decide
 pointerBelow := by decide
 bottomAbove := by decide
 bottomBelow := by decide
 current := rfl
 bottomValue := rfl
 localBound := by intro positive;decide
 payload := by intro positive;decide
 pointerBefore := by intro positive;decide
 savedRoom := by intro positive;decide
 savedFits := by intro positive;decide
 bottomLocal := by intro positive;decide
 bottomBefore := by intro positive;decide
 separate := by intro positive;decide
 notFragile := by intro positive R i;cases i with | there i => cases i with | there i => cases i with | there i => cases i

theorem observations :
 (ArgumentCall.last.stack,[ArgumentCall.last.mem 0,ArgumentCall.last.mem 1,ArgumentCall.last.mem 2,ArgumentCall.last.mem 3,ArgumentCall.last.mem 4,ArgumentCall.last.mem 5,ArgumentCall.last.mem 7,ArgumentCall.last.mem 8,ArgumentCall.last.mem 9,
 ArgumentCall.last.mem 10,ArgumentCall.last.mem 11,ArgumentCall.last.mem 12,ArgumentCall.last.mem 13,ArgumentCall.last.mem 16,ArgumentCall.last.mem 17,ArgumentCall.last.mem 18,ArgumentCall.last.mem 20,ArgumentCall.last.mem 21])=
 ([w[77]],[w[26],w[20],w[16],w[9],w[20],w[1],w[10],w[10],w[99],w[20],w[1],w[0],w[0],w[2],w[7],w[9],w[1],w[4]]) := ArgumentCall.observations

end Positive

namespace Zero
abbrev Z := AllocatingZero.Checks.input
abbrev checked := AllocatingZero.Checks.checked

theorem room : ReturnRoom 1 16 checked.need 6 8 7 10 0 (checked.frag.restrict Γ) Z where
 prefixBound := by rw [AllocatingZero.Checks.need_eq];decide
 boundary := by decide
 pointerAbove := by decide
 pointerBelow := by decide
 bottomAbove := by decide
 bottomBelow := by decide
 current := rfl
 bottomValue := rfl
 localBound := by intro positive;omega
 payload := by intro positive;omega
 pointerBefore := by intro positive;omega
 savedRoom := by intro positive;omega
 savedFits := by intro positive;omega
 bottomLocal := by intro positive;omega
 bottomBefore := by intro positive;omega
 separate := by intro positive;omega
 notFragile := by intro positive;omega


theorem observations :
 (AllocatingZero.Checks.target.stack,[AllocatingZero.Checks.target.mem 0,AllocatingZero.Checks.target.mem 1,AllocatingZero.Checks.target.mem 2,AllocatingZero.Checks.target.mem 3,AllocatingZero.Checks.target.mem 4,AllocatingZero.Checks.target.mem 5,AllocatingZero.Checks.target.mem 6,
 AllocatingZero.Checks.target.mem 7,AllocatingZero.Checks.target.mem 8,AllocatingZero.Checks.target.mem 9,AllocatingZero.Checks.target.mem 10,AllocatingZero.Checks.target.mem 11,AllocatingZero.Checks.target.mem 16,AllocatingZero.Checks.target.mem 17,AllocatingZero.Checks.target.mem 18,AllocatingZero.Checks.target.mem 20,AllocatingZero.Checks.target.mem 21])=
 ([w[77]],[w[0],w[20],w[16],w[9],w[20],w[0],w[0],w[10],w[10],w[99],w[0],w[0],w[2],w[7],w[9],w[1],w[4]]) := AllocatingZero.Checks.observations

end Zero

namespace Failure
abbrev B := ArgumentCalleeFailure.Checks.checked
abbrev input := MemoryArgument.input

theorem safe : Composition.ProgramSafe B := by
 intro L frame lo σ base m target repr room boundary capacity actual
 have same : target=writeMachine (writeMachine m 4 (m.mem 1)) 5 w[3] := by
   rw [ArgumentCalleeFailure.Checks.code_eq] at actual
   exact (Evm.Out.ok.inj actual).1.symm
 subst target
 rw [ArgumentCalleeFailure.Checks.need_eq] at room
 intro x above below
 exact (upd_other _ w[3] (by omega)).trans (upd_other _ (m.mem 1) (by omega))

def prepared : Composition.Program 1 F ArgumentCalleeFailure.Checks.program := ⟨B,safe⟩


def code := B.code++AllocatingReturn.image (C:=P.C) 4 CountdownWitness.F 0 0





theorem observations :
 (ArgumentCalleeFailure.Checks.reached.stack,[ArgumentCalleeFailure.Checks.reached.mem 0,ArgumentCalleeFailure.Checks.reached.mem 1,ArgumentCalleeFailure.Checks.reached.mem 2,ArgumentCalleeFailure.Checks.reached.mem 3,ArgumentCalleeFailure.Checks.reached.mem 4,ArgumentCalleeFailure.Checks.reached.mem 5,ArgumentCalleeFailure.Checks.reached.mem 6,
 ArgumentCalleeFailure.Checks.reached.mem 7,ArgumentCalleeFailure.Checks.reached.mem 8,ArgumentCalleeFailure.Checks.reached.mem 9,ArgumentCalleeFailure.Checks.reached.mem 16,ArgumentCalleeFailure.Checks.reached.mem 17,ArgumentCalleeFailure.Checks.reached.mem 18,ArgumentCalleeFailure.Checks.reached.mem 20,ArgumentCalleeFailure.Checks.reached.mem 21,
 ArgumentCalleeFailure.Checks.reached.mem 22,ArgumentCalleeFailure.Checks.reached.mem 23,ArgumentCalleeFailure.Checks.reached.mem 24,ArgumentCalleeFailure.Checks.reached.mem 25])=
 ([w[77]],[w[26],w[20],w[16],w[9],w[20],w[3],w[22],w[10],w[10],w[99],w[2],w[7],w[9],w[1],w[4],w[3],w[0],w[0],w[0]]) := ArgumentCalleeFailure.Checks.allocation_observations

end Failure

end Checks
end Solidity.Backend.InternalFlow.RuntimeFrame.AllocatingOutcome
