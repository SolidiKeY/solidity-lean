import Solidity.Backend.Passes.TripleSequence

/-! Further independent internal composition: the actual joined intrinsic
program's coarse failure, using its existing no-panic-without-assert theorem.
No public failure bytes or session semantics are supplied. -/
namespace Solidity.Backend.Passes
open Solidity.Evm Solidity.Evm.Compiler
variable {C : Contract} {b L frame : Nat} {Γ Δ Ξ Ω : Ctx}
  {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ} {R : Prog C Ξ Ω}

theorem joined_halt_iff (σ : State C Γ) (halt : THalt) :
    (P.join Q).run σ = .error halt ↔
      P.run σ = .error halt ∨ ∃ o, P.run σ = .ok o ∧ Q.run o.st = .error halt := by
  rw [DeferredSource.join_run]
  constructor
  · intro h
    cases hs : P.run σ with
    | error err =>
      have he : err = halt := Except.error.inj (by simpa only [TRun.seq, hs] using h)
      cases he
      exact .inl rfl
    | ok o =>
      refine .inr ⟨o, rfl, ?_⟩
      cases hq : Q.run o.st with
      | error err =>
        have he : err = halt := Except.error.inj (by simpa only [TRun.seq, hs, hq, Except.map] using h)
        cases he
        rfl
      | ok u => simp only [TRun.seq, hs, hq, Except.map, reduceCtorEq] at h
  · rintro (hs | ⟨o, hs, hq⟩)
    · simp only [TRun.seq, hs]
    · simp only [TRun.seq, hs, hq, Except.map]




end Solidity.Backend.Passes
