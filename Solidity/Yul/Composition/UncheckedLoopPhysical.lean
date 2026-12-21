import Solidity.Yul.Composition.RuntimeBlockPhysical

/-! Actual Source unchecked and while constructors over the existing canonical
alias/rethrow leaves. Contextual construction respects intrinsic SCtx indices;
no evaluator, raw-local semantics, arithmetic choice or general coverage claim. -/
namespace Solidity.Yul.Composition.UncheckedLoopPhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

/-- Same two resolved leaves at the context indices required by each constructor. -/
def items {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    (index : Source.Idx Γ (.bytes .memory)) : Source.RItems E R M k Γ (.bytes .memory::Γ) :=
  .stmt (.declInit (.local index) rfl) (.stmt (.rethrow .here) .nil)



theorem rethrow {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    (G : Source.Glob E) (F : Source.Fr) (fuel nps address : Nat) (ph : Option (Source.Ph E))
    (bytes : List UInt8) (index : Source.Idx Γ (.bytes .memory)) (inside : Source.Locals E.layout Γ)
    (state : Source.St E) (reference : inside.get index=.memRef rfl address)
    (found : state.heap.get address=some ⟨.bytes .memory,.bytes bytes⟩) :
    (Source.execS G F (fuel+1) nps ph (.rethrow index : Source.RStmt E R M k Γ Γ) inside).run (.nil,state) =
      (.error (.revert bytes),(.nil,state)) := by
  rw [Source.execS,reference]
  change (do let data ← Source.heapBytes address; Source.EM.halt (.revert data) : Source.EM E [] _).run (.nil,state) = _
  rw [Source.Hoare.run_bind]
  have read : (Source.heapBytes address : Source.EM E [] _).run (.nil,state) = (.ok bytes,(.nil,state)) :=
    HeapCatchPhysical.bytesOf_ref_run F address bytes .nil state found
  rw [read]
  rfl


def unchecked {E : Source.Env} {Γ Δ : Source.RCtx} {R : List Source.STy} {M l}
    (index : Source.Idx Γ (.bytes .memory)) (rest : Source.RItems E R M ⟨l,false⟩ Γ Δ) :=
  Source.RItems.unchecked (items index) rest


def loop {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M l u}
    (flag : Bool) (index : Source.Idx Γ (.bytes .memory)) : Source.RStmt E R M ⟨l,u⟩ Γ Γ :=
  .whileLoop (.bool flag) (.block (items index))








def execute {E : Source.Env} {Γ Δ Ξ : Source.RCtx} {R : List Source.STy} {M l}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (index : Source.Idx Δ (.bytes .memory))
    (inside : Source.Locals E.layout Δ) (rest : Source.RItems E R M ⟨l,false⟩ Δ Ξ) : Source.EM E Γ Unit := do
  let _ ← Source.EM.sub .nil (Source.execItems G F fuel 0 none (unchecked index rest) inside)
  pure ()


def sampleRaw (bytes : List UInt8) : LocalState originEnv ctx.tys :=
  (AttemptPhysical.input.1,RuntimeBlockPhysical.allocatedState firstPhysical.1.1.2.2 bytes)
def sampleInside (bytes : List UInt8) : Source.Locals originEnv.layout ScopeCatchPhysical.Inner :=
  .cons (.memRef rfl firstPhysical.1.1.2.2.heap.next) (.cons (.memRef rfl 0) .nil)
def poison : Source.RItems originEnv [] false ⟨false,false⟩ ScopeCatchPhysical.Inner ScopeCatchPhysical.Inner :=
  .stmt (.rethrow (.there .here)) .nil












end Solidity.Yul.Composition.UncheckedLoopPhysical
