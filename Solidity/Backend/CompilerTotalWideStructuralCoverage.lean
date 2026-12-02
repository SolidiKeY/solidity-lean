import Solidity.Backend.CompilerTotalWideStructural

/-! Concrete independent grammar inhabitants for the constructor coverage ratchet.
The consumer reflects each actual statement constructor, never an attached label. -/
namespace Solidity.Backend.CompilerTotalWide.Structural.Coverage
open Solidity.Goals

def C : Contract := { vars := [("x", .uint), ("a", .array .uint)] }
def Γ : Ctx := [.val .uint, .alias (.array .uint), .mem (.array .uint),
  .mem (.struct "Box{items:uint[]}")]

/-- Each entry carries a concrete source statement and independent union membership. -/
structure Witness where
  target : Ctx
  statement : Stmt C Γ target
  member : StructuralCoverage.Domain 1 (.cons statement .nil)

private def core {Δ : Ctx} {s : Stmt C Γ Δ} {L : AliasEnv} {e : CoreEffects}
    (h : CoreStmtSyntax (AliasEnv.initial Γ) s L e) : Witness :=
  ⟨Δ, s, .intro .core ⟨L, _, .cons h (.nil L)⟩⟩

private def memory {Δ : Ctx} {s : Stmt C Γ Δ} {L : AliasEnv}
    (h : FiniteMemoryStmtSyntax 1 (AliasEnv.initial Γ) s L) : Witness :=
  ⟨Δ, s, .intro .memory ⟨L, .cons h (.nil L)⟩⟩

private def scalar : Idx Γ (.val .uint) := .here
private def aliasArray : Idx Γ (.alias (.array .uint)) := .there .here
private def array : Idx Γ (.mem (.array .uint)) := .there (.there .here)
private def box : Idx Γ (.mem (.struct "Box{items:uint[]}")) := .there (.there (.there .here))

-- The first nineteen constructors have independent core inhabitants.
def assign : Witness := core (.assign (.root false "x" rfl) (.val (.simple (.lit 1 rfl))))
def rebind : Witness := core (.rebind aliasArray (.stable (.loc (.root true "a" rfl))))
def assignLocal : Witness := core (.assignLocal scalar (.simple (.lit 1 rfl)))
def declLocal : Witness := core (.declLocal .uint (.user "v") none (by intro e h; cases h))
def declStorage : Witness := core (.unset (.array .uint) (.user "p"))
def opAssign : Witness := core (.opAssign .add rfl rfl (.local scalar) (.simple (.lit 1 rfl)))
def incDec : Witness := core (.incDec .preInc rfl (.local scalar))
def assignIncDec : Witness := core (.assignIncDec scalar .postInc rfl rfl (.local scalar))
def push : Witness := core (.push rfl (.loc (.root false "a" rfl)) (.empty .uint))
def pop : Witness := core (.pop (.loc (.root false "a" rfl)))
def transfer : Witness := core (.transfer (.simple (.lit 1 rfl)) (.simple (.lit 0 rfl)))
def delete : Witness := core (.delete (by decide) (.root false "x" rfl))
def ite : Witness := core (.ite (.simple (.bool true)) (.nil _) (.nil _))
def block : Witness := core (.block (.nil _))
def require : Witness := core (.require (.simple (.bool true)))
def assert : Witness := core (.assert (.simple (.bool true)))
def revert : Witness := core (.revert _)
def call : Witness := core (.call "f" .nil .none (.nil _))
def loop : Witness := core (.loop .auto (.simple (.bool false)) (.nil _)
  (by simp only [AliasEnv.restrict, Nat.sub_self, List.drop_zero]))

-- Memory-specific source forms retain positive allocation and pointer guards.
def rebindMem : Witness := memory (.rebindMem array (.alias (.local array rfl)))
def declMem : Witness := memory (.declMem (.array .uint) (.user "m") none rfl rfl
  (.array .uint (by decide)))
def assignMem : Witness := memory (.write (.array (.local array rfl)
  (.core (.simple (.lit 0 rfl))) (.core (.simple (.lit 1 rfl)))))
def assignNew : Witness := memory (.newArrayField "items" rfl rfl (by decide)
  (.local box rfl) (.lit 1 rfl))
def deleteMem : Witness := memory (.deleteMem rfl (.array (by decide) (.local array rfl)))
def assignFromMem : Witness :=
  ⟨Γ, .assignFromMem (.root "a" rfl) (.var array rfl), .intro .fixedMemory
    ⟨_, .cons (.array (.root false "a" rfl) (.local array rfl)) (.nil _)⟩⟩

/-- Reflection consumes these definitions and reads their actual source constructors. -/
def witnessNames : List Lean.Name :=
  [``assign, ``rebind, ``assignLocal, ``declLocal, ``declStorage, ``opAssign,
   ``incDec, ``assignIncDec, ``push, ``pop, ``transfer, ``delete, ``ite, ``block,
   ``require, ``assert, ``revert, ``call, ``loop, ``rebindMem, ``declMem,
   ``assignMem, ``assignNew, ``deleteMem, ``assignFromMem]

/-- Every independently constructed inhabitant feeds the public compositional endpoint. -/
theorem Witness.accepted (w : Witness) : ∃ result,
    Evm.Compiler.compile 1 (Evm.Frag.init Γ) (.cons w.statement .nil) = some result :=
  (structural_acceptance_iff 1 _).mp w.member

end Solidity.Backend.CompilerTotalWide.Structural.Coverage
