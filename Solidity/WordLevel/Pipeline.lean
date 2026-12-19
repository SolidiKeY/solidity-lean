import Solidity.WordLevel.WriteCorrect
import Solidity.WordLevel.PassBCorrect

/-!
# Word-level pilot: the two passes composed

Pass A's output is in Pass B's domain (`TStmt.compile_words`), and the
composed simulation: from an EVM machine whose storage represents the typed
storage through the view (`Rel` of `physOf`), with zero memory cells, the
code of a typed statement runs to completion, with its stack as it was, to a
machine whose storage represents the typed run's.

What is left of `Goals.wordLevelPipeline` is the `Roadmap.Cert` packaging:
`decode` (the choice of a related typed storage) is the typed run's
environment, which needs `Rel` to be functional in the storage, and every
typed storage needs a clean machine representing it (`envOnto`).
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink

variable {C : Contract} {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
/-- **Pass A lands in Pass B's domain.** -/
theorem TStmt.compile_words (hf : Frag C) : ∀ (s : TStmt C), (s.compile V.geometry P).Words
  | .skip => trivial
  | .seq a b => ⟨TStmt.compile_words hf a, TStmt.compile_words hf b⟩
  | .write q e => by
    have hl := TPath.loc_eq hg P hf.2 q
    refine ⟨?_, ⟨rfl, ?_, ?_, ?_, trivial⟩⟩
    · cases e with
      | lit v => exact PrimTy.word_lt _ v
      | read q' =>
        rw [TExpr.compile, TPath.loc_eq hg P hf.2 q']
        exact ⟨rfl, rfl, rfl, (toWord _).isLt⟩
    all_goals rw [hl]
    exact (toWord _).isLt

include hg in
/-- **The composed simulation**: typed statements to EVM code through the
word language. -/
theorem TStmt.compile_evm (hf : Frag C) (s : TStmt C) (σ : Storage C) (e : Evm.Machine)
    (hr : Rel V.geometry P C σ (physOf e)) (hm : ∀ x, e.mem x = .val ⟨0, Evm.W_pos⟩) :
    ∃ e', Evm.run (WStmt.toEvm (s.compile V.geometry P)) e = .ok e' 0 ∧ e'.stack = e.stack ∧
      Rel V.geometry P C (s.run σ) (physOf e') := by
  obtain ⟨ws, hws, hrel⟩ := TStmt.compile_run hg P hf s σ (physOf e) (fun _ => 0) hr
  have hsim : SimB ⟨fun _ => 0, physOf e⟩ e := ⟨rfl, fun x => by rw [hm x]; rfl, fun _ => Nat.pow_pos (by decide)⟩
  obtain ⟨ws', e', hrun, hcode, hs', hst⟩ :=
    WStmt.toEvm_run hg P _ (TStmt.compile_words hg P hf s) _ e hsim
  rw [hws] at hrun; cases hrun
  refine ⟨e', ?_, hst, hs'.phys ▸ hrel⟩
  have := hcode []
  simpa only [List.append_nil, Evm.exec_nil] using this

end Solidity.WordLevel
