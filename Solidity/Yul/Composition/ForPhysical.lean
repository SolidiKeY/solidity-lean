import Solidity.Yul.RawLocalScope
import Solidity.Yul.Composition.UncheckedLoopPhysical

/-! Actual intrinsically typed Source for-loop consumers, not the Yul for_
interpreter or general loop/Source/compiler adequacy. Selected boolean-local
changes are ordinary existing Source operations, without arithmetic choices. -/
namespace Solidity.Yul.Composition.ForPhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

def init {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M u}
    (flag : Bool) : Source.RStmt E R M ⟨true,u⟩ Γ (.bool::Γ) := .declInit (.bool flag) rfl

def condition {E : Source.Env} {Γ : Source.RCtx} : Source.ROptBool E (.bool::Γ) := .some (.local .here)

def post {E : Source.Env} {Γ : Source.RCtx} (flag : Source.Idx Γ .bool) : Source.ROptExpr E (.bool::Γ) :=
  .some (.assign (.local .here) (.assign (.local (.there flag)) (.bool false)))

def poison {E : Source.Env} {Γ : Source.RCtx} (bytes : Source.Idx Γ (.bytes .memory)) : Source.ROptExpr E (.bool::Γ) :=
  .some (.indexBytes (.local (.there bytes)) (.const (Source.Q.ofInt 100)) (by decide))

def body {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M u}
    (bytes : Source.Idx Γ (.bytes .memory)) : Source.RStmt E R M ⟨true,u⟩ (.bool::Γ) (.bool::Γ) :=
  .block (UncheckedLoopPhysical.items (.there bytes))















def breakBody {E : Source.Env} {Γ : Source.RCtx} {R : List Source.STy} {M u}
    (index : Source.Idx Γ (.bytes .memory)) : Source.RStmt E R M ⟨true,u⟩ (.bool::Γ) (.bool::Γ) :=
  .block (.stmt .brk (.stmt (.rethrow (.there index)) .nil))



def execute {E : Source.Env} {Γ Δ : Source.RCtx} {R : List Source.STy} {M k}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (code : Source.RStmt E R M k Δ Δ)
    (inside : Source.Locals E.layout Δ) : Source.EM E Γ (Source.Out E.layout Δ Δ) := do
  let (out,_) ← Source.EM.sub .nil (Source.execS G F fuel 0 none code inside)
  pure out






abbrev Clean := .bool :: ScopeCatchPhysical.Inner

def sampleInside (bytes : List UInt8) : Source.Locals originEnv.layout Clean :=
  .cons (.bool true) (UncheckedLoopPhysical.sampleInside bytes)
def dataIndex : Source.Idx Clean (.bytes .memory) := .there .here






end Solidity.Yul.Composition.ForPhysical
