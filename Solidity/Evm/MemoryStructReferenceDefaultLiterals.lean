import Solidity.Evm.MemoryStructReferenceDefaultModes
/-! Reference-member literals and allocating rebinding retain replaced default children and old aliases. -/
namespace Solidity.Evm.Memory.StructReferenceDefaultLiterals
open Semantics

local instance : InContract := ⟨StructReferenceDefaultExamples.C⟩
private def legacy := (sol{
  Holder memory first = Holder(Leaf(3, true), new uint[](0), true);
  Holder memory old = first;
  Leaf memory leafAlias = first.leaf;
  first = Holder(Leaf(5, false), new uint[](1), false);
  first.items[0] = 19;
  require(old.leaf.n == 3 && old.marker && old.items.length == 0 && leafAlias.n == 3);
  require(first.leaf.n == 5 && !first.marker && first.items[0] == 19);
} : Prog StructReferenceDefaultExamples.C [] _)
private def viaIR := (sol[StructReferenceDefaultModes.C]{
  Holder memory first = Holder(Leaf(3, true), new uint[](0), true);
  Holder memory old = first;
  Leaf memory leafAlias = first.leaf;
  first = Holder(Leaf(5, false), new uint[](1), false);
  first.items[0] = 19;
  require(old.leaf.n == 3 && old.marker && old.items.length == 0 && leafAlias.n == 3);
  require(first.leaf.n == 5 && !first.marker && first.items[0] == 19);
} : Prog StructReferenceDefaultModes.C [] _)
private def legacyCompiled : Compiler.Compilation 1 (Frag.init []) legacy :=
  (Compiler.compile 1 (Frag.init []) legacy).get (by decide +kernel)
private def irCompiled : Compiler.Compilation 1 (Frag.init []) viaIR :=
  (Compiler.compile 1 (Frag.init []) viaIR).get (by decide +kernel)
attribute [irreducible] legacyCompiled irCompiled


theorem legacy_input : legacyCompiled.Input 1 64 StructReferenceDefaultExamples.bases StructReferenceDefaultExamples.initial StructReferenceDefaultExamples.machine := by
  apply (legacyCompiled.memory_input (by decide +kernel) 1 64 StructReferenceDefaultExamples.bases StructReferenceDefaultExamples.initial StructReferenceDefaultExamples.machine).mpr
  exact ⟨StructReferenceDefaultExamples.initial_repr.1, by decide +kernel,
    .inr ⟨by decide, wmod 128, StructReferenceDefaultExamples.initial_repr.2, by decide +kernel⟩⟩
theorem ir_input : irCompiled.Input 1 64 StructReferenceDefaultModes.bases StructReferenceDefaultModes.initial StructReferenceDefaultModes.machine := by
  apply (irCompiled.memory_input (by decide +kernel) 1 64 StructReferenceDefaultModes.bases StructReferenceDefaultModes.initial StructReferenceDefaultModes.machine).mpr
  exact ⟨StructReferenceDefaultModes.initial_repr.1, by decide +kernel,
    .inr ⟨by decide, wmod 128, StructReferenceDefaultModes.initial_repr.2, by decide +kernel⟩⟩
theorem legacy_agrees : legacyCompiled.Agrees 1 64 StructReferenceDefaultExamples.bases StructReferenceDefaultExamples.initial StructReferenceDefaultExamples.machine :=
  legacyCompiled.correct legacy_input
theorem ir_agrees : irCompiled.Agrees 1 64 StructReferenceDefaultModes.bases StructReferenceDefaultModes.initial StructReferenceDefaultModes.machine := irCompiled.correct ir_input



private def refAt? (H : HTy) (i : Nat) (R : RefTy) : Option (HRef H R) :=
  if h : H[i]? = some R then some ⟨i, h⟩ else none


#print axioms legacy_agrees
#print axioms ir_agrees
end Solidity.Evm.Memory.StructReferenceDefaultLiterals
