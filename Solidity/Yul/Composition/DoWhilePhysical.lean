import Solidity.Yul.Composition.ForPhysical

/-! Actual typed Source doWhile execution. Selected constructor laws and raw
companion transport, not general assembly/source/compiler adequacy. -/
namespace Solidity.Yul.Composition.DoWhilePhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

def body {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M u}
    (index : Source.Idx Γ (.bytes .memory)) : Source.RStmt E R M ⟨true,u⟩ Γ Γ :=
  .block (UncheckedLoopPhysical.items index)

def loop {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M l u}
    (index : Source.Idx Γ (.bytes .memory)) (condition : Source.RExpr E Γ .bool) :
    Source.RStmt E R M ⟨l,u⟩ Γ Γ := .doWhile (body index) condition









def execute {E : Source.Env} {Γ Δ Ξ : Source.RCtx} {R : List Source.STy} {M k}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (code : Source.RStmt E R M k Δ Ξ)
    (inside : Source.Locals E.layout Δ) : Source.EM E Γ (Source.Out E.layout Δ Ξ) := do
  let (out,_) ← Source.EM.sub .nil (Source.execS G F fuel 0 none code inside)
  pure out










end Solidity.Yul.Composition.DoWhilePhysical
