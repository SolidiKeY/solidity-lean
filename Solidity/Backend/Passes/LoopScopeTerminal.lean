import Solidity.Backend.Passes.LoopScopeTrace
import Solidity.Backend.Passes.Divergence

/-! Reached internal terminal controls after the allocating block-loop.
Actual prefix representations select maps before saved tails; failure has no
post-terminal machine/map. These observations do not identify ABI bytes. -/
namespace Solidity.Backend.Passes.LoopScopeTerminal
open Evm Evm.Memory Evm.Compiler
open MemoryCallControls (C A initial base machine)
open LoopScopeControls
open LoopScopeTrace (preparedTarget loopTarget preparation_target loop_target)

/-- The physical finite trace is the same execution selected by the compiler
certificate, so its maps retain the full reached representations. -/
theorem prefix_relations : ∃ mb nb,
    MappedOutput (.memory preparation) 1 128 base initial machine prepared.st preparedTarget mb ∧
    MappedOutput checked 1 128 mb prepared.st preparedTarget loopOut.st loopTarget nb := by
  obtain ⟨mid,ht,_,hr⟩ := compilation_success (.memory preparation)
    LoopScopeApplication.preparation_input (by decide +kernel) prepared_source
  have same : mid = preparedTarget := (Evm.Out.ok.inj (ht.symm.trans preparation_target)).1
  subst mid
  obtain ⟨mb,ha⟩ := (mapped_output_iff (.memory preparation) _ _ _ _ _ _ _).mp hr
  have ha' : MappedOutput (.memory preparation) 1 128 base initial machine prepared.st preparedTarget mb := by
    simpa only [show Evm.Prog.pushes prepare = 0 by decide +kernel,Nat.add_zero] using ha
  have hi := LoopScopeApplication.into_scope prepared preparedTarget mb prepared_source preparation_target ha'
  obtain ⟨next,hs,_,hr⟩ := compilation_success checked hi (by decide +kernel) wrapped_source
  have same : next = loopTarget := (Evm.Out.ok.inj (hs.symm.trans loop_target)).1
  subst next
  obtain ⟨nb,hb⟩ := (mapped_output_iff checked _ _ _ _ _ _ _).mp hr
  exact ⟨mb,nb,ha',by simpa only [enclosed.cert.pushes_zero,Nat.add_zero] using hb⟩

/-- Both prefixes are actually successful; no suffix success is required. -/
theorem prefix_tails : ∃ mb nb, ∀ tail,
    run preparation.code {machine with stack := tail} = .ok {preparedTarget with stack := tail} 0 ∧
    run enclosed.code {preparedTarget with stack := tail} = .ok {loopTarget with stack := tail} 0 ∧
    MappedOutput (.memory preparation) 1 128 base initial {machine with stack := tail}
      prepared.st {preparedTarget with stack := tail} mb ∧
    MappedOutput checked 1 128 mb prepared.st {preparedTarget with stack := tail}
      loopOut.st {loopTarget with stack := tail} nb := by
  obtain ⟨mb,nb,ha,hb⟩ := prefix_relations
  refine ⟨mb,nb,?_⟩
  intro tail
  have hpre := compilation_tail_exact (.memory preparation) LoopScopeApplication.preparation_input
    (by decide +kernel) tail
  change run preparation.code {machine with stack := tail} = replaceOutStack tail (run preparation.code machine) at hpre
  rw [preparation_target] at hpre
  have hmid := LoopScopeApplication.into_scope prepared preparedTarget mb prepared_source preparation_target ha
  have hloop := compilation_tail_exact checked hmid (by decide +kernel) tail
  change run enclosed.code {preparedTarget with stack := tail} =
    replaceOutStack tail (run enclosed.code {preparedTarget with stack := []}) at hloop
  have empty : {preparedTarget with stack := []} = preparedTarget := by
    have hs : preparedTarget.stack = [] := by decide +kernel
    generalize preparedTarget = m at hs ⊢
    cases m
    cases hs
    rfl
  rw [empty,loop_target] at hloop
  exact ⟨hpre,hloop,mapped_output_stack (.memory preparation) ha tail tail,
    mapped_output_stack checked hb tail tail⟩




end Solidity.Backend.Passes.LoopScopeTerminal
