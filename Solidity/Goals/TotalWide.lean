import Solidity.Tools.Goal
import Solidity.Backend.AbiWorld.PublicCompilerTotal
import Solidity.Backend.Passes.WholeProgram.Refusal

/-! Exact accepted-language coverage of the eleven public compiler branches.
The domains are recognizer preimages, not arbitrary correctness certificates.
They retain the base: allocation recognition can require a positive base.
H1658: acceptance is unconditional on numeric resource bounds; static refusal
is characterized exactly, rather than claimed absent for arbitrary frames. -/

namespace Solidity.Goals.AcceptedCoverage

open Solidity.Evm Solidity.Evm.Compiler

inductive Branch where
  | core | memory | referenceArrays | objects | construction | memoryLoops
  | memoryLoopScopes | memoryCalls | memoryCopy | fixedMemory | copyConstruction
deriving DecidableEq

variable {C : Contract} {Γ Δ : Ctx}

/-- Each independent recognizer, including the public call-path push guard.
Earlier branches need not refuse: overlap does not remove a program from a domain. -/
def candidate (family : Branch) (b : Nat) (P : Prog C Γ Δ) :
    Option (Compilation b (Frag.init Γ) P) :=
  match family with
  | .core => match h : inFragP (Frag.init Γ) P with
    | some out => some (.core out h)
    | none => none
  | .memory => (Memory.compileProg b (Frag.init Γ) P).map .memory
  | .referenceArrays =>
    (Memory.ReferenceArrays.compileProg b (Frag.init Γ) P).map .referenceArrays
  | .objects => (Memory.Objects.compileProg b (Frag.init Γ) P).map .objects
  | .construction =>
    (Memory.Construction.compileProg b (Frag.init Γ) P).map .construction
  | .memoryLoops => (Memory.Loops.compileProg b (Frag.init Γ) P).map .memoryLoops
  | .memoryLoopScopes =>
    (Memory.LoopScopes.compileProg b P (Frag.init Γ)).map .memoryLoopScopes
  | .memoryCalls => if h : Evm.Prog.pushes P = 0 then
      (Memory.Calls.compile b (Frag.init Γ) P).map (fun out => .memoryCalls out h)
    else none
  | .memoryCopy => (Memory.StorageCopy.compileProg b (Frag.init Γ) P).map .memoryCopy
  | .fixedMemory => (Memory.Fixed.compileProg b (Frag.init Γ) P).map .fixedMemory
  | .copyConstruction =>
    (Memory.CopyConstruction.compileProg b (Frag.init Γ) P).map .copyConstruction

/-- Exact domain of a branch's executable recognizer. -/
def Recognized (family : Branch) (b : Nat) (P : Prog C Γ Δ) : Prop :=
  (candidate family b P).isSome = true

abbrev core (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .core b P
abbrev memory (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .memory b P
abbrev referenceArrays (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .referenceArrays b P
abbrev objects (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .objects b P
abbrev construction (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .construction b P
abbrev memoryLoops (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .memoryLoops b P
abbrev memoryLoopScopes (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .memoryLoopScopes b P
abbrev memoryCalls (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .memoryCalls b P
abbrev memoryCopy (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .memoryCopy b P
abbrev fixedMemory (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .fixedMemory b P
abbrev copyConstruction (b : Nat) (P : Prog C Γ Δ) : Prop := Recognized .copyConstruction b P

/-- Union of all eleven domains at the same base and fresh fragment. -/
def Domain (b : Nat) (P : Prog C Γ Δ) : Prop :=
  ∃ family, Recognized family b P

/-- Numeric conditions for the selected result. These do not assert dynamic
state representability, termination, source admission, or byte-level execution. -/
def Fits {P : Prog C Γ Δ} {b : Nat} (r : Compilation b (Frag.init Γ) P) (L frame : Nat) : Prop :=
  match r with
  | .core .. => L + Evm.Prog.pushes P ≤ Lmax
  | .referenceArrays .. | .fixedMemory .. =>
    L ≤ Lmax ∧ b + Γ.length ≤ frame ∧ b ≤ frame
  | _ => L ≤ Lmax ∧ b + Γ.length ≤ frame ∧ b + r.requiredFrame ≤ frame

/-- Branch acceptance and public acceptance are separate: an earlier branch
may win. Both results retain their own exact static-refusal characterization. -/
def BranchTotal (family : Branch) : Prop :=
  ∀ (C : Contract) (Γ Δ : Ctx) (b : Nat) (P : Prog C Γ Δ),
    Recognized family b P →
      ∃ branchResult result,
        candidate family b P = some branchResult ∧
        Compiler.compile b (Frag.init Γ) P = some result ∧
        (∀ L frame, Backend.Passes.WholeProgram.staticRefused branchResult L frame = false ↔
          Fits branchResult L frame) ∧
        (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
          Fits result L frame)

end Solidity.Goals.AcceptedCoverage

namespace Solidity.Goals
open Solidity.Goal Solidity.Evm

/-- The union is exactly the accepted language, with no excluded earlier-branch
overlaps, and every selected result has the exact numeric refusal boundary. -/
@[goal Solidity.Backend.compiler_total_wide "ac-accepted-coverage"]
def compilerTotalWide : Prop :=
  (∀ family, AcceptedCoverage.BranchTotal family) ∧
  ∀ (C : Contract) (Γ Δ : Ctx) (b : Nat) (P : Prog C Γ Δ),
    AcceptedCoverage.Domain b P ↔
      ∃ result, Compiler.compile b (Frag.init Γ) P = some result ∧
        ∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
          AcceptedCoverage.Fits result L frame

end Solidity.Goals
