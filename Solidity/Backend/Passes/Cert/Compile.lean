import Solidity.Backend.Passes.Cert.Langs

/-!
# The checked compiler entry as a certified pass

`compilePass : Pass (intrinsic C Γ Δ) (machine C Γ)` runs the checked entry
`Compiler.compile`; its domain is the entry's acceptance and the absence of
`assert`. `compileCert` is derived from the existing `correct_exact` (every
branch of the entry: `compile_paid` on the core path and each memory
certificate, i.e. the cases of `Evm.compile_correct`), under the accepted
result's own `Compilation.Input`, unchanged.

`assert` is excluded, not hidden: the source observes a failing `assert` as
`revert(Panic(0x01))` while the entry emits a data-free revert (the same gap
`AbiWorld/P1RevertBridge` records). Under `Input`, `AgreesExact` leaves no
other outcome: a `revertWith` or exhausted source run cannot meet it.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm Solidity.Evm.Compiler
open Solidity.Roadmap (Event Outcome Prefix Lang Pass Cert)
open Solidity.Backend.InternalFlow.RuntimeFrame

variable {C : Contract} {Γ Δ : Ctx}

/-- Where the pass is defined: the entry accepts and the program has no
`assert`. -/
def Source.Compiles (p : Source C Γ Δ) : Prop :=
  (Compiler.compile p.b p.frag p.prog).isSome = true ∧ p.prog.asserts = false

/-- The accepted result of a program the entry compiles. -/
def Source.result (p : Source C Γ Δ) (h : p.Compiles) : Compilation p.b p.frag p.prog :=
  (Compiler.compile p.b p.frag p.prog).get h.1

theorem Source.compile_result (p : Source C Γ Δ) (h : p.Compiles) :
    Compiler.compile p.b p.frag p.prog = some (p.result h) := by
  simp only [Source.result, Option.some_get]

/-- The checked entry as a pass: the accepted result's code, emitted for the
worlds the entry admits. Environments are shared. -/
def compilePass : Pass (intrinsic C Γ Δ) (machine C Γ) where
  Dom := Source.Compiles
  run p h := ⟨(p.result h).code, p.Admits⟩
  envAbs := id

/-- `correct_exact` read through the two frame observations: on an admitted
world of an `assert`-free program, source and code show the same prefix. -/
theorem compile_observe {P : Solidity.Prog C Γ Δ} {b L frame : Nat} {F : Frag Γ}
    (r : Compilation b F P) {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (hi : r.Input L frame base σ m) (noAssert : P.asserts = false) :
    P1LangV2.sourcePrefix (P.run σ) = P1Lang.targetPrefix (Evm.run r.code m) := by
  rcases r.correct_exact hi with ⟨o, m', hs, ht, _⟩ | ⟨hs | ⟨ha, _⟩, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]; rfl
  · rw [hs, ht]; rfl
  · rw [noAssert] at ha; cases ha
  · rw [hs, ht]; rfl

/-- **The checked entry's certificate**, from `correct_exact`. -/
def compileCert : Cert (compilePass (C := C) (Γ := Γ) (Δ := Δ)) where
  envSound _ _ := trivial
  envOnto e _ := ⟨e, trivial, rfl⟩
  need _ _ _ _ := ()
  need_ok p h e _ _ _ admits _ := by
    refine ⟨trivial, trivial, admits, ?_⟩
    change (P1LangV2.sourcePrefix _).Le (P1Lang.targetPrefix _)
    rw [compile_observe (p.result h) (admits _ (p.compile_result h)) h.2]
    exact Prefix.Le.refl _
  back p h e _ _ _ admits := by
    refine ⟨(), trivial, trivial, ?_⟩
    change (P1Lang.targetPrefix (Evm.run (p.result h).code e.machine)).Le
      (P1LangV2.sourcePrefix (p.prog.run e.state))
    rw [← compile_observe (p.result h) (admits _ (p.compile_result h)) h.2]
    exact Prefix.Le.refl _

end Solidity.Backend.Passes.Cert
