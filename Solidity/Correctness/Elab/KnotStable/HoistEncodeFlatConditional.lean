import Solidity.Correctness.Elab.HoistEncodeCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! State-exact boundary facts for the standard flat encoder. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]

/-- The production nested-encoding dispatch test, in the input context. -/
def encodeHasNested (args : List RawExpr) (Γ : ECtx) : Bool :=
  args.any fun a => ((match synth C Γ.toNCtx a with
    | .ok (.mpath (.ref R) _) | .ok (.path (.ref R) _) =>
      AbiTy.of (.ref R) (placeShape C Γ a) ""
    | _ => none) : Option AbiTy).any (!·.flat)

/-- When nested dispatch declines at its initial test, no callback runs and
both the context/counter and memo are exactly the input state. -/
theorem encodeNested_flat_run
    (kind : RawExpr → ElabM AbiKind)
    (mem : RawExpr → ElabM (SProg C × String))
    (stmts : List RawStmt → ElabM (SProg C))
    (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hflat : encodeHasNested C args st.1 = false) :
    abiEncodeNested? C kind mem stmts args marks sel sc st memo =
      .ok ((none, st), memo) := by
  simp only [abiEncodeNested?, ctx, get, getThe, liftM, MonadLift.monadLift,
    MonadLiftT.monadLift, MonadStateOf.get, ReaderT.bind, StateT.bind, bind,
    ReaderT.pure, StateT.pure, pure, StateT.get, Except.bind, Except.pure,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    change encodeHasNested C args st.1 = true at h
    rw [hflat] at h
    cases h
  · rfl

end Solidity.ElabAgree
