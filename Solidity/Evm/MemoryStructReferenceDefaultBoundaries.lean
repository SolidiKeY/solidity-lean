import Solidity.Evm.MemoryStructReferenceDefaultLiterals

/-! Finite member/whole-local deletion, model-only empty children, zero-word
refusal, insufficient capacity and an unreached allocation with no usable cursor. -/
namespace Solidity.Evm.Memory.StructReferenceDefaultBoundaries
open Semantics StructReferenceDefaultExamples
local instance : InContract := ⟨C⟩

private def deletion := (sol{
  Wrapper memory w;
  w.holder.leaf.n = 7;
  Holder memory saved = w.holder;
  Leaf memory savedLeaf = w.holder.leaf;
  delete w.holder;
  require(saved.leaf.n == 7 && savedLeaf.n == 7 && w.holder.leaf.n == 0);
  Wrapper memory same = w;
  delete w;
  w.holder.leaf.n = 9;
  require(same.holder.leaf.n == 0 && saved.leaf.n == 7 && savedLeaf.n == 7 && w.holder.leaf.n == 9);
} : Prog C [] _)
private def deleteCompiled : Compiler.Compilation 1 (Frag.init []) deletion :=
  (Compiler.compile 1 (Frag.init []) deletion).get (by decide +kernel)
attribute [irreducible] deleteCompiled

theorem delete_input : deleteCompiled.Input 1 64 bases initial machine := by
  apply (deleteCompiled.memory_input (by decide +kernel) 1 64 bases initial machine).mpr
  exact ⟨initial_repr.1, by decide +kernel,
    .inr ⟨by decide, wmod 128, initial_repr.2, by decide +kernel⟩⟩
theorem delete_agrees : deleteCompiled.Agrees 1 64 bases initial machine := deleteCompiled.correct delete_input

private def emptyName : Name := "Empty{x:uint;x:uint}"
private def modelName : Name := "Model{empty:Empty{x:uint;x:uint};items:uint[]}"
private def emptyChild : Prog C [] [.mem (.struct modelName)] :=
  .cons (.declMem (.struct modelName) (.user "model") none (by decide +kernel) (by decide +kernel)) .nil
private def emptyCompiled : Compiler.Compilation 1 (Frag.init []) emptyChild :=
  (Compiler.compile 1 (Frag.init []) emptyChild).get (by decide +kernel)
attribute [irreducible] emptyCompiled

theorem empty_input : emptyCompiled.Input 1 64 bases initial machine := by
  apply (emptyCompiled.memory_input (by decide +kernel) 1 64 bases initial machine).mpr
  exact ⟨initial_repr.1, by decide +kernel,
    .inr ⟨by decide, wmod 128, initial_repr.2, by decide +kernel⟩⟩
theorem empty_agrees : emptyCompiled.Agrees 1 64 bases initial machine := emptyCompiled.correct empty_input
private def observeEmptyTarget : Out → Option (List Nat)
  | .ok m _ => do
    (m.stack ++ [m.mem 0, m.mem 63] ++ (List.range 5).map (fun i => m.mem (128+i))).mapM
      fun w => match w with | .val v => some v.val | .slot _ => none
  | _ => none
example : observeEmptyTarget (run emptyCompiled.code machine) = some [77,132,99,0,0,128,129,0] := by decide +kernel

private def refAt? (H : HTy) (i : Nat) (R : RefTy) : Option (HRef H R) :=
  if h : H[i]? = some R then some ⟨i,h⟩ else none
private def observeEmptySource {Δ : Ctx} : TRes (Solidity.Out C [] Δ) → Option (List Nat)
  | .ok o => do
    let r ← refAt? o.st.H 2 (.struct modelName)
    let empty := o.st.heap.field (T := .ref (.struct emptyName)) r (f := "empty") rfl
    let items := o.st.heap.field (T := .ref (.array (.prim .uint))) r (f := "items") rfl
    some [empty.id, items.id, o.st.heap.len items .dyn, o.st.H.length]
  | _ => none
example : observeEmptySource (emptyChild.run initial) = some [0,1,0,3] := by decide +kernel



private theorem cursor_state (w : Word) :
    StateRepr 1 1 64 (Frag.init []) initial bases (writeMachine machine 0 w) := by
  have h := initial_repr.1
  have hc := h.core.congrMem (mem := upd machine.mem 0 w)
    (by intro l hl hu; change l < 1 at hu; omega)
  refine ⟨?_, h.heap.localWrite 0 (by decide) _, ?_, h.locals,
    h.structs.localWrite 0 (by decide) _, h.separated,
    RefFieldsRepr.localWrite h.refs h.structs 0 (by decide) _⟩
  · exact ⟨hc.store, hc.vals, hc.aliases, hc.net, hc.netSelf, hc.bound,
      hc.fragile, hc.env, hc.funds, hc.oracle⟩
  · intro R i; nomatch i
private def unreached := (sol{
  require(false);
  Wrapper memory w;
  delete w.holder;
} : Prog C [] _)
private def unreachedCompiled : Compiler.Compilation 1 (Frag.init []) unreached :=
  (Compiler.compile 1 (Frag.init []) unreached).get (by decide +kernel)
attribute [irreducible] unreachedCompiled
example : allocationCostProg unreached initial = 0 := by decide +kernel
theorem unreached_input : unreachedCompiled.Input 1 64 bases initial (writeMachine machine 0 w[0]) := by
  apply (unreachedCompiled.memory_input (by decide +kernel) 1 64 bases initial _).mpr
  exact ⟨cursor_state _, by decide +kernel, .inl (by decide +kernel)⟩
theorem unreached_agrees : unreachedCompiled.Agrees 1 64 bases initial (writeMachine machine 0 w[0]) :=
  unreachedCompiled.correct unreached_input
example : unreached.run initial = .error .revert := sourceReverted_eq _ (by decide +kernel)
example : run unreachedCompiled.code (writeMachine machine 0 w[0]) = .revert := targetReverted_eq _ (by decide +kernel)

#print axioms delete_agrees
#print axioms empty_agrees
#print axioms unreached_agrees
end Solidity.Evm.Memory.StructReferenceDefaultBoundaries
