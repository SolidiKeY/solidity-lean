import Solidity.Yul.Composition.RuntimeBlockPhysical

/-! Owned consumers of ACTUAL runMods/placeholder machinery. These resolved
runtime programs do not assert frontend derivation or general modifier adequacy. -/
namespace Solidity.Yul.Composition.ModifierPhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

/-- Actual modifier declaration key and single-placeholder resolved body.
No claim that the frontend has derived this runtime program is made. -/
def aroundDecl : Source.Decl :=
  ⟨.modifier,"ownedAround",none,false,
    .modifier "ownedAround" (.some .nil) false none
      (.some (.block (.cons (.stmtItem (.simpleStmt (.exprStmt (.ident "_")))) .nil)))⟩

def aroundBody (E : Source.Env) : Source.RBody E where
  ps := []
  rs := []
  inModifier := true
  locals := []
  out := []
  items := .stmt (.placeholder rfl) .nil

def invocation (E : Source.Env) (Γ : Source.RCtx) : Source.RModInv E Γ := ⟨aroundDecl,[],.nil⟩


/-- Parameters account for the initial context; returns are empty. -/
def body {E : Source.Env} {Γ : Source.RCtx} (index : Source.Idx Γ (.bytes .memory)) : Source.RBody E where
  ps := Γ.reverse
  rs := []
  inModifier := false
  locals := Γ
  out := .bytes .memory::Γ
  items := RuntimeBlockPhysical.aliasItems index
  mods := [invocation E Γ]

/-- Parameter-count metadata is irrelevant for these actual local/rethrow leaves. -/
theorem body_items {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (fuel address : Nat) (bytes : List UInt8) (index : Source.Idx Γ (.bytes .memory))
    (values : Source.Locals E.layout Γ) (state : Source.St E)
    (reference : values.get index = .memRef rfl address)
    (found : state.heap.get address = some ⟨.bytes .memory,.bytes bytes⟩) :
    (Source.execItems G F (fuel+3) (body (E:=E) index).ps.length none (body (E:=E) index).items values).run (.nil,state) =
      (Except.error (.revert bytes),(.nil,state)) := by
  exact RuntimeBlockPhysical.items_run G F fuel address bytes index values state reference found

theorem no_modifiers {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (fuel address : Nat) (bytes : List UInt8) (index : Source.Idx Γ (.bytes .memory))
    (values : Source.Locals E.layout Γ) (state : Source.St E)
    (reference : values.get index = .memRef rfl address)
    (found : state.heap.get address = some ⟨.bytes .memory,.bytes bytes⟩) :
    (Source.runMods G F (fuel+4) (body (E:=E) index) [] values).run (.nil,state) =
      (Except.error (.revert bytes),(.nil,state)) := by
  rw [Source.runMods,Source.Hoare.run_bind,body_items G F fuel address bytes index values state reference found]


def withAround {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog := {G.prog with body := fun d => if d.name = "ownedAround" then some (aroundBody E) else G.prog.body d}}



abbrev Parameters := ScopeCatchPhysical.Inner

def functionDecl : Source.Decl :=
  ⟨.function,"ownedRethrow",none,false,
    .function (.ident "ownedRethrow")
      (.cons (.param (.elem .bytes) (some .memory) (some "old"))
        (.cons (.param (.elem .bytes) (some .memory) (some "data")) .nil))
      (some .internal) none .nil false none .nil (.some (.block .nil))⟩


def arguments {E : Source.Env} (old current : Nat) : Source.Vals E.layout Parameters :=
  .cons (.memRef rfl old) (.cons (.memRef rfl current) .nil)

def parameterValues {E : Source.Env} (old current : Nat) : Source.Locals E.layout Parameters :=
  .cons (.memRef rfl current) (.cons (.memRef rfl old) .nil)

def functionBase {E : Source.Env} (G : Source.Glob E) (index : Source.Idx Parameters (.bytes .memory)) : Source.Glob E :=
  {G with prog := {G.prog with body := fun d => if d.name = "ownedRethrow" then some (body (E:=E) index) else G.prog.body d}}

def program {E : Source.Env} (G : Source.Glob E) (index : Source.Idx Parameters (.bytes .memory)) := withAround (functionBase G index)






def noBodies {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog := {G.prog with body := fun _ => none}}



def mismatchedBody (E : Source.Env) : Source.RBody E where
  ps := []
  rs := []
  inModifier := true
  locals := [.bool]
  out := [.bool]
  items := .stmt (.placeholder rfl) .nil

def mismatchedProgram {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog := {G.prog with body := fun _ => some (mismatchedBody E)}}



def callerState (bytes : List UInt8) : Source.St originEnv :=
  {RuntimeBlockPhysical.allocatedState AttemptPhysical.input.2 bytes with
    fnLocals:=⟨[Source.STy.bool],Source.Locals.cons (.bool true) .nil⟩}











#print axioms no_modifiers
end Solidity.Yul.Composition.ModifierPhysical
