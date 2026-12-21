import Solidity.Yul.Composition.ModifierPostPhysical

/-! Actual two-modifier consumers. Distinct declaration/argument identities,
real nested placeholders and two saved-frame restorations; no frontend Derived,
general modifier adequacy or raw-to-clean resumption claim. -/
namespace Solidity.Yul.Composition.NestedModifierPhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

def outerDecl : Source.Decl :=
  ⟨.modifier,"ownedOuter",none,false,
    .modifier "ownedOuter" (.some (.cons (.param (.elem .bytes) (some .memory) (some "tail")) .nil)) false none
      (.some (.block (.cons (.stmtItem (.simpleStmt (.exprStmt (.ident "_")))) .nil)))⟩
def outerInvocation {E : Source.Env} {Γ : Source.RCtx} (index : Source.Idx Γ (.bytes .memory)) : Source.RModInv E Γ :=
  ⟨outerDecl,[.bytes .memory],.cons (.local index) rfl .nil⟩
def outerBase {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog:={G.prog with body:=fun d=>if d.name="ownedOuter" then some (ModifierPostPhysical.postBody E) else G.prog.body d}}
def program {E : Source.Env} (G : Source.Glob E) : Source.Glob E := ModifierPostPhysical.program (outerBase G)







abbrev Parameters := ModifierPhysical.Parameters










end Solidity.Yul.Composition.NestedModifierPhysical
