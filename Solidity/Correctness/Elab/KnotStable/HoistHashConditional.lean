import Solidity.Correctness.Elab.HashCongruence
import Solidity.Syntax.Elab.KnotV2

/-! Conditional cut agreement for the hash pipeline. These helpers do not
assert whole-entry stability or choose a concrete rank. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The byte stage needs a capture unless its input already names a memory
path in the actual elaboration context. This is the branch test in
`abiMemBytesWith`, before any allocation or recursive statement. -/
def hashBytesNeedsCapture (a : RawExpr) (st : ECtx × Nat) : Prop :=
  match a with
  | .name _ => match synth C (ECtx.toNCtx st.1) a with
    | .ok (.mpath ..) => False
    | _ => True
  | _ => True

/-- A byte capture's sole recursive callback, with its actual generated name.
The hypothesis is required only on the capture branch. The equality retains
errors, programs, context, fresh counter and memo, starting at arbitrary state.
The declaration callback runs after `freshCapture "mv"`, at counter `st.2 + 1`.
The measure itself depends only on the input and reader scope, as in `cut`. -/
theorem hashBytes_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a : RawExpr)
    (h_capture_decrease : hashBytesNeedsCapture C a st →
      WellFoundedRelation.rel
        (μ (.stmt (.declMemory (.named "bytes")
          (toString (Var.fresh "mv" st.2)) (some a))) sc) level) :
    abiMemBytesWith C (fun s => ElabV2.cut μ level k (.stmt s)) a sc st memo =
      abiMemBytesWith C (fun s => k (.stmt s)) a sc st memo := by
  have capture (h : hashBytesNeedsCapture C a st) :
      Agree sc
        (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))
          [.declMemory (.named "bytes") (toString (Var.fresh "mv" st.2)) (some a)])
        (elabStmtsPWith C (fun s => k (.stmt s))
          [.declMemory (.named "bytes") (toString (Var.fresh "mv" st.2)) (some a)]) := by
    apply elabStmtsPWith_agree
    intro s hs st' memo'
    simp only [List.mem_singleton] at hs
    subst s
    simp only [ElabV2.cut, if_pos (h_capture_decrease h)]
    rfl
  have capture_run (h : hashBytesNeedsCapture C a st) :
      (do
        let x := toString (← freshCapture "mv")
        pure (← elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))
          [.declMemory (.named "bytes") x (some a)], x)) sc st memo =
      (do
        let x := toString (← freshCapture "mv")
        pure (← elabStmtsPWith C (fun s => k (.stmt s))
          [.declMemory (.named "bytes") x (some a)], x)) sc st memo := by
    change (do
      let ((P, st'), m') ← elabStmtsPWith C
        (fun s => ElabV2.cut μ level k (.stmt s))
        [.declMemory (.named "bytes") (toString (Var.fresh "mv" st.2)) (some a)]
        sc (st.1, st.2 + 1) memo
      pure (((P, toString (Var.fresh "mv" st.2)), st'), m')) = _
    rw [capture h (st.1, st.2 + 1) memo]
    rfl
  cases a <;> try exact capture_run (by trivial)
  rename_i x
  simp only [abiMemBytesWith, pure_bind]
  dsimp only [nctx, get, getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
    MonadStateOf.get, ReaderT.bind, StateT.bind, bind, ReaderT.pure, StateT.pure,
    pure, StateT.get, Except.bind, Except.pure]
  cases hs : synth C (ECtx.toNCtx st.1) (.name x) with
  | error err =>
    exact capture_run (by simp only [hashBytesNeedsCapture, hs])
  | ok v =>
    cases v <;> first
      | exact capture_run (by simp only [hashBytesNeedsCapture, hs])
      | rfl

end Solidity.ElabAgree
