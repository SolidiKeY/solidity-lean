import Solidity.WordLevel.PassA
import Solidity.WordLevel.PassB
import Solidity.Roadmap.Contracts

/-!
No
events, no resource choices: one prefix at every bound (`constant`).  Word
environments are machines related to some typed storage, with no transient
storage and zero memory; EVM ones have such a `physOf`, an empty stack and
zero memory cells.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Roadmap (Lang Pass Prefix Prefixes Event)

abbrev Obs := List (Option Tree)

def SFields.trees : {fs : List (Name × Ty)} → SFields fs → Obs
  | _, .nil => []
  | _, .cons v rest => SVal.tree? v :: SFields.trees rest

def physTrees (G : Geometry) (P : Params) : List (Name × Ty) → Nat → Phys → Obs
  | [], _, _ => []
  | (_, T) :: fs, s, m =>
    (Ty.layout? T).bind (fun L => G.read P L ⟨.storage, (toWord s).val, 0⟩ m) ::
      physTrees G P fs (s + Ty.slots T) m

def constant (o : Option Obs) : Prefixes Nat Event Obs := fun _ => ⟨[], o⟩

theorem constant_consistent (o : Option Obs) : (constant o).Consistent :=
  fun _ _ _ => Prefix.Le.refl _

def typedLang (C : Contract) : Lang Event Obs where
  Prog := TStmt C
  Env := Storage C
  Res := Nat
  resLE := inferInstance
  Allowed _ := True
  Admissible _ := True
  sem p σ := constant (some (SFields.trees (p.run σ)))
  consistent _ _ := constant_consistent _

/-- A machine the EVM layer can represent: no transient storage, zero memory. -/
def Clean (m : Phys) : Prop := m.transient = (fun _ => 0) ∧ m.memory = (fun _ => 0)

def wordLang (G : Geometry) (P : Params) (C : Contract) : Lang Event Obs where
  Prog := WStmt
  Env := Phys
  Res := Nat
  resLE := inferInstance
  Allowed m := (∃ σ, Rel G P C σ m) ∧ Clean m
  Admissible _ := True
  sem p m := constant ((p.run G P ⟨fun _ => 0, m⟩).map fun s => physTrees G P C.vars 0 s.phys)
  consistent _ _ := constant_consistent _

def evmLang (G : Geometry) (P : Params) (C : Contract) : Lang Event Obs where
  Prog := List Evm.Instr
  Env := Evm.Machine
  Res := Nat
  resLE := inferInstance
  Allowed e := (wordLang G P C).Allowed (physOf e) ∧ e.stack = [] ∧ ∀ x, e.mem x = .val ⟨0, Evm.W_pos⟩
  Admissible _ := True
  sem code e := constant (match Evm.run code e with
    | .ok e' 0 => some (physTrees G P C.vars 0 (physOf e'))
    | _ => none)
  consistent _ _ := constant_consistent _

open Classical in
noncomputable def decode (G : Geometry) (P : Params) (C : Contract) (m : Phys) : Storage C :=
  if h : ∃ σ, Rel G P C σ m then h.choose else SFields.dflt C.vars

noncomputable def passA (G : Geometry) (P : Params) (C : Contract) :
    Pass (typedLang C) (wordLang G P C) where
  Dom _ := Frag C
  run p _ := TStmt.compile G P p
  envAbs := decode G P C

def passB (G : Geometry) (P : Params) (C : Contract) : Pass (wordLang G P C) (evmLang G P C) where
  Dom p := WStmt.Words p
  run p _ := WStmt.toEvm p
  envAbs := physOf

end Solidity.WordLevel
