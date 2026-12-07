import Solidity.Source.Hoare

/-!
Controls for existing Source primitives needed by the proposed operation overlay.
These are not overlay execution laws or full-Request counterexamples. In particular,
they do not establish original Source association or production staging correspondence.
-/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference

open Solidity.Source

/-- For Solidity `x = v`, the storage write primitive needs no old-value read.
When the persistent `Storage.read` returns `none`, inserting such a read fails with the complete original
state, whereas the type-correct nonstatic write succeeds with its exact journaled state.
The premise concerns `Storage.read`, not raw `Storage.cell`: absent integer cells
read zero, so this is not a numeric missing-cell counterexample. The hypotheses
describe this primitive control, not a restriction on Request inputs. -/
theorem missingCell_write_without_read {E : Env} {Γ : RCtx}
    (F : Fr) (p : SPath) (v : Val E.layout (E.cellTy p)) (x : EMState E Γ)
    (hp : E.transientRoot p = false) (hs : F.static = false)
    (hm : (x.2.ex.world.accounts F.this).storage.read p = none) :
    (readCell F p).run x = (.error (.stuck "storage cell without a value"), x) ∧
    (writeAt F p v).run x =
      (.ok (), (x.1, { x.2 with ex := (x.2.ex.apply
        (.account F.this fun a => { a with storage := a.storage.set p (some v) })) })) := by
  constructor
  · unfold readCell
    rw [Hoare.run_bind]
    change ((match (if E.transientRoot p then (x.2.ex.transient.cells F.this).read p
        else (x.2.ex.world.accounts F.this).storage.read p) with
      | some v => pure v
      | none => EM.halt (.stuck "storage cell without a value")) : EM E Γ _).run x = _
    simp [hp, hm]
    rfl
  · simp [writeAt, setCell, hp, applyOp, hs, EM.modSt]
    rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference
