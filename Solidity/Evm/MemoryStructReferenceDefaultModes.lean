import Solidity.Evm.MemoryStructReferenceDefaultExamples
/-! The same nested default/alias behavior has inhabited via-IR source and target observations. -/
namespace Solidity.Evm.Memory.StructReferenceDefaultModes
open Semantics
def C : Contract := {StructReferenceDefaultExamples.C with evalOrder := .viaIR}
local instance : InContract := ⟨C⟩
def bases : Nat → Fin W := fun _ => wmod 0
def initial : State C [] := State.init C
def machine : Machine :=
  {Machine.init with stack := [w[77]], mem := fun a =>
    if a = 0 then w[128] else if a = 63 then w[99] else w[0]}

private theorem noRef {R : RefTy} (r : HRef [] R) : False := by cases r.get?

/-- Source and machine input premises share an actual empty heap and free tail. -/
theorem initial_repr : StateRepr 1 1 64 (Frag.init []) initial bases machine ∧
    StructAllocatorRepr initial.heap bases 64 (wmod 128) machine := by
  have hh : HeapRepr initial.heap bases 64 machine :=
    ⟨fun r => (noRef r).elim, fun r => (noRef r).elim, fun r => (noRef r).elim⟩
  have hs : StructHeapRepr initial.heap bases 64 machine :=
    ⟨fun r => (noRef r).elim, fun r => (noRef r).elim, fun r => (noRef r).elim⟩
  have hx : StructArraySeparated initial.heap bases := fun _ r => (noRef r).elim
  have hc := Sim.init C 0 W_pos (fun _ => 0) ⟨0, W_pos⟩ rfl
  refine ⟨⟨?_, hh, ?_, by decide, hs, hx, ?_⟩, ⟨⟨hh, ?_, fun r => (noRef r).elim⟩, hs, hx,
    fun r => (noRef r).elim⟩⟩
  · refine ⟨hc.store, ?_, ?_, hc.net, hc.netSelf, hc.bound, ?_, hc.env, hc.funds, hc.oracle⟩
    · intro p i; nomatch i
    · intro R i hi; nomatch i
    · intro R i hi; nomatch i
  · intro R i; nomatch i
  · intro s f R r hf
    exact (noRef r).elim
  · refine ⟨by decide, by decide, rfl, ?_⟩
    intro a ha
    change 128 ≤ a at ha
    simp only [machine]
    split <;> rename_i he
    · omega
    · split <;> rename_i he
      · omega
      · rfl

private def program := (sol{
  Wrapper memory first;
  Wrapper memory same = first;
  require(first.holder.leaf.n == 0 && !first.holder.leaf.flag && first.holder.items.length == 0);
  require(!first.holder.marker && first.own == 0);
  first.holder.leaf.n = 7;
  Leaf memory saved = first.holder.leaf;
  Holder memory fresh;
  fresh.leaf.n = 9;
  first.holder = fresh;
  require(same.holder.leaf.n == 9 && saved.n == 7);
  Wrapper memory second;
  second.holder.leaf.flag = true;
  require(first.holder.leaf.n == 9 && !first.holder.leaf.flag);
  first = second;
  require(same.holder.leaf.n == 9 && first.holder.leaf.flag && saved.n == 7);
} : Prog C [] _)
private def compiled : Compiler.Compilation 1 (Frag.init []) program :=
  (Compiler.compile 1 (Frag.init []) program).get (by decide +kernel)
attribute [irreducible] compiled


theorem compiled_input : compiled.Input 1 64 bases initial machine := by
  apply (compiled.memory_input (by decide +kernel) 1 64 bases initial machine).mpr
  exact ⟨initial_repr.1, by decide +kernel,
    .inr ⟨by decide, wmod 128, initial_repr.2, by decide +kernel⟩⟩

theorem compiled_agrees : compiled.Agrees 1 64 bases initial machine := compiled.correct compiled_input



private def refAt? (H : HTy) (i : Nat) (R : RefTy) : Option (HRef H R) :=
  if h : H[i]? = some R then some ⟨i, h⟩ else none



#print axioms compiled_agrees
end Solidity.Evm.Memory.StructReferenceDefaultModes
