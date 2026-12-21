import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Syntax.Elab.Stmt

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- Outside the two slice rewrites, closing the statement arm leaves its run
unchanged. Only those rewrites can read the field replaced by the closure. -/
theorem elabStmtPClosedWith_fallback (rc : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (base : ∀ x e, s ≠ .declMemory (.named "#sliceBase") x (some e))
    (decode : slicedDecode? s = none) :
    Agree sc (elabStmtPClosedWith C rc s) (elabStmtPWith C rc s) := by
  unfold elabStmtPClosedWith
  apply elabStmtPWith_agree_at
  intro site invocation
  cases invocation with
  | sliceBase h => exact (base _ _ h).elim
  | sliceDecl _ h _ => exact (base _ _ h).elim
  | slicePre h _ => rw [decode] at h; cases h
  | sliceResume h _ => rw [decode] at h; cases h
  | decode _ _ _ _ => exact agree_refl _ _
  | push _ _ _ _ => exact agree_refl _ _
  | loops _ _ => exact agree_refl _ _
  | hoistStmt _ => exact agree_refl _ _
  | stmt1 _ => exact agree_refl _ _

/-- Agreement of the fallback computations passes through both closure wrappers. -/
theorem elabStmtPClosedWith_fallback_agree (rc rd : ElabRec C) (sc : ElabScope) (s : RawStmt)
    (base : ∀ x e, s ≠ .declMemory (.named "#sliceBase") x (some e))
    (decode : slicedDecode? s = none)
    (fallback : Agree sc (elabStmtPWith C rc s) (elabStmtPWith C rd s)) :
    Agree sc (elabStmtPClosedWith C rc s) (elabStmtPClosedWith C rd s) := by
  intro st memo
  rw [elabStmtPClosedWith_fallback C rc sc s base decode st memo,
      elabStmtPClosedWith_fallback C rd sc s base decode st memo]
  exact fallback st memo

end Solidity.ElabAgree
