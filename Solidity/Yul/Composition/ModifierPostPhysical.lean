import Solidity.Yul.Composition.ModifierPhysical
import Solidity.Yul.Composition.UncheckedLoopPhysical

/-! Selected real modifier argument/alias/placeholder/postlude consumers.
No new evaluator or general frontend/modifier/raw-session adequacy. -/
namespace Solidity.Yul.Composition.ModifierPostPhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

def postDecl : Source.Decl :=
  ⟨.modifier,"ownedPost",none,false,
    .modifier "ownedPost" (.some (.cons (.param (.elem .bytes) (some .memory) (some "tail")) .nil)) false none
      (.some (.block (.cons (.stmtItem (.simpleStmt (.exprStmt (.ident "_")))) .nil)))⟩

def postBody (E : Source.Env) : Source.RBody E where
  ps := [.bytes .memory]
  rs := []
  inModifier := true
  locals := [.bytes .memory]
  out := [.bytes .memory,.bytes .memory]
  items := .stmt (.declInit (.local .here) rfl)
    (.stmt (.placeholder rfl) (.stmt (.rethrow .here) .nil))

def invocation {E : Source.Env} {Γ : Source.RCtx} (index : Source.Idx Γ (.bytes .memory)) : Source.RModInv E Γ :=
  ⟨postDecl,[.bytes .memory],.cons (.local index) rfl .nil⟩

def program {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog := {G.prog with body := fun d=>if d.name="ownedPost" then some (postBody E) else G.prog.body d}}


def plain (E : Source.Env) (Γ : Source.RCtx) (returns : Bool) : Source.RBody E where
  ps := Γ.reverse
  rs := []
  inModifier := false
  locals := Γ
  out := Γ
  items := if returns then .stmt (.ret rfl) .nil else .nil





def emptyBody (E : Source.Env) : Source.RBody E :=
  {postBody E with out:=[.bytes .memory],items:=.nil}
def emptyProgram {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog:={G.prog with body:=fun d=>if d.name="ownedPost" then some (emptyBody E) else G.prog.body d}}




def badProgram {E : Source.Env} (G : Source.Glob E) : Source.Glob E :=
  {G with prog:={G.prog with body:=fun _=>some (ModifierPhysical.aroundBody E)}}

def callerState (bytes : List UInt8) : Source.St originEnv :=
  {(UncheckedLoopPhysical.sampleRaw bytes).2 with
    fnLocals:=⟨[Source.STy.bool],Source.Locals.cons (.bool true) .nil⟩
    events:=[.credit account (word 9),.credit account (word 17)]}
def raw (bytes : List UInt8) : LocalState originEnv ctx.tys := (AttemptPhysical.input.1,callerState bytes)
def execute {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (code : Source.RBody E) (mods : List (Source.RModInv E code.locals))
    (inside : Source.Locals E.layout code.locals) : Source.EM E Γ (Source.Locals E.layout code.locals) := do
  let (out,_) ← Source.EM.sub .nil (Source.runMods G F fuel code mods inside)
  pure out



























end Solidity.Yul.Composition.ModifierPostPhysical
