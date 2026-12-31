import Solidity.Syntax.Elab.Surface.Elab
import Solidity.Syntax.Splice

/-!
# The surface elaborator without a loop or a jump

There `elabXProgS` returns production's program (`elabProgS`), embedded, or
production's error, so both run alike.  Nothing here speaks of a block with a
loop or a jump.
-/

namespace Solidity

variable (C : Contract) [FreshNames]

/-- **A block without a loop or a jump elaborates to production's program**,
embedded, or fails with production's error. -/
theorem elabXProgS_plain (ss : List RawStmt)
    (plain : ∀ ss', freshenBlocks (C.vars.map (·.1)) [] ss = .ok ss' →
      ss'.any RawStmt.needsSurface = false) :
    elabXProgS C ss = (elabProgS C ss).map (Blk.surface C []) := by
  unfold elabXProgS elabProgS
  cases h : freshenBlocks (C.vars.map (·.1)) [] ss with
  | error e => rfl
  | ok ss' =>
    show ElabM.runFrom' (elabXStmts C none false false [] [] ss') _ _ = Except.map _
      (ElabM.runFrom' (elabStmtsP C ss') _ _ >>= SProg.chain [] [])
    rw [elabXStmts.eq_def]
    simp only [plain ss' h, Bool.not_false, if_true]
    cases he : elabStmtsP C ss' { funs := C.funs }
        ([], callBinderSeed C (RawStmt.maxIdxs ss + 1)) {} with
    | error e =>
      simp [ElabM.runFrom', ElabM.runFrom, elabPlain, ReaderT.run, StateT.run, StateT.run', bind,
        pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind, Functor.map,
        Except.map, Except.pure, he]
    | ok r =>
      cases hc : SProg.chain (C := C) [] [] r.1.1 <;>
      simp [ElabM.runFrom', ElabM.runFrom, elabPlain, ReaderT.run, StateT.run, StateT.run', bind,
        pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind, Functor.map,
        Except.map, Except.pure, ElabM.lift, StateT.lift, he, hc]

/-- Such a block runs on the surface as production's program does as a block,
from every state. -/
theorem elabXProgS_plain_run (ss : List RawStmt)
    (plain : ∀ ss', freshenBlocks (C.vars.map (·.1)) [] ss = .ok ss' →
      ss'.any RawStmt.needsSurface = false)
    {b : Blk C []} (h : elabProgS C ss = .ok b) :
    ∃ X, elabXProgS C ss = .ok X ∧ ∀ σ, X.prog.runTop σ = (Stmt.block b.2).run σ :=
  ⟨b.surface C [], by rw [elabXProgS_plain C ss plain, h]; rfl, b.2.surface_runTop⟩

/-- info: 'Solidity.elabXProgS_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms elabXProgS_plain

/-- info: 'Solidity.elabXProgS_plain_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elabXProgS_plain_run

end Solidity
