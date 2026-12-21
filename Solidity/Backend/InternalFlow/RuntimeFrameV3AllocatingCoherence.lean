import Solidity.Backend.InternalFlow.RuntimeFrameV3AllocatingSource
import Solidity.Backend.InternalFlow.RuntimeFrameResultAgreement

/-! Successful allocating recursive returns agree at all actual quotation
indices, including caller export. No read-domain or target simulation premise
is required for the source coherence obligation. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.AllocatingCoherence
open Evm Evm.Memory RecursiveSource RecursiveActivation GuardedRecursion GuardedPrefixes

/-- Agreement is obtained from the actual finite syntax and source execution
operators, not from a supplied desired recursive return equation. -/
theorem bodies {C : Contract} (n k : Nat) :
 ResultAgreement.Steps (AllocatingActivation.body (C:=C) n).runR (AllocatingActivation.body k).runR := by
 induction n generalizing k with
 | zero => intro σ;exact ResultAgreement.error_left .exhausted _
 | succ n ih =>
   cases k with
   | zero => intro σ;exact ResultAgreement.error_right _ .exhausted
   | succ k =>
     change ResultAgreement.Steps
       (TRun.seq (TRun.ite nonzero .refl
         (TRun.seq (DomainTransport.scopedNew .bool AllocatingActivation.lengthExpr).runR
           (TRun.seq GuardedRecursion.probe.runR
             (TRun.seq (TRun.call (nextArgs A rfl) .none .refl (AllocatingActivation.body n).runR) TRun.nil)))
         .refl TRun.nil) TRun.nil)
       (TRun.seq (TRun.ite nonzero .refl
         (TRun.seq (DomainTransport.scopedNew .bool AllocatingActivation.lengthExpr).runR
           (TRun.seq GuardedRecursion.probe.runR
             (TRun.seq (TRun.call (nextArgs A rfl) .none .refl (AllocatingActivation.body k).runR) TRun.nil)))
         .refl TRun.nil) TRun.nil)
     exact ResultAgreement.seq
       (ResultAgreement.ite nonzero .refl .refl
         (ResultAgreement.seq (ResultAgreement.same _)
           (ResultAgreement.seq (ResultAgreement.same _)
             (ResultAgreement.seq (ResultAgreement.call (nextArgs A rfl) .none .refl (ih k)) (ResultAgreement.same _))))
         (ResultAgreement.same _)) (ResultAgreement.same _)

/-- The exact frozen source-coherence field is now inhabited for this
allocating family, for arbitrary typed argument expressions and caller frames. -/
theorem source_coherence {C : Contract} {Γ : Ctx} (f : Name) (args : Args C Γ (Parameters A)) :
 InterfaceV1.RecursiveReturnCoherence f args .none AllocatingActivation.step := by
 intro caller n k left right leftRun rightRun
 exact ResultAgreement.call args .none .refl (bodies n k) caller left right leftRun rightRun

namespace Checks
open CountdownWitness






end Checks

end Solidity.Backend.InternalFlow.RuntimeFrame.AllocatingCoherence

/-- info: 'Solidity.Backend.InternalFlow.RuntimeFrame.AllocatingCoherence.source_coherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Backend.InternalFlow.RuntimeFrame.AllocatingCoherence.source_coherence
