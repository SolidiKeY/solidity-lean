import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.Total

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


/-- The production hash helper with the knot's actual callback record. -/
abbrev hashWithKnot (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistHashWith C (callBodyRec C k).hoist (callBodyRec C k).abiMemBytes
    (callBodyRec C k).elabStmtsP f args

/-- Four-argument ecrecover: only the transformed ABI request, the reached
byte capture and the reached result declaration must decrease. Each later
premise is guarded by the actual previous successful run, at its returned
state and memo. No independent argument requests are made. -/
theorem hashEcrecover_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b c d : RawExpr)
    (h_encode_decrease : WellFoundedRelation.rel
      (μ (.hoist (.call "abi.encode" [a,b,c,d])) sc) level)
    (h_bytes_decrease : ∀ out stH memoH,
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo = .ok ((out, stH), memoH) →
      hashBytesNeedsCapture C out.2 stH →
      WellFoundedRelation.rel (μ (.stmt (.declMemory (.named "bytes")
        (toString (Var.fresh "mv" stH.2)) (some out.2))) sc) level)
    (h_result_decrease : ∀ out stH memoH,
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo = .ok ((out, stH), memoH) →
      ∀ bytes stB memoB,
      abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH =
        .ok ((bytes, stB), memoB) →
      WellFoundedRelation.rel (μ (.stmt (.decl (.named "address")
        (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember .ecrecover))))) sc) level) :
    hashWithKnot C (ElabV2.cut μ level k) "ecrecover" [a,b,c,d] sc st memo =
      hashWithKnot C k "ecrecover" [a,b,c,d] sc st memo := by
  change hoistHashWith C (hoistWithCallbacks C _ _ _) (abiMemBytesWith C _)
    (elabStmtsPWith C _) "ecrecover" [a,b,c,d] sc st memo =
      hoistHashWith C (hoistWithCallbacks C _ _ _) (abiMemBytesWith C _)
        (elabStmtsPWith C _) "ecrecover" [a,b,c,d] sc st memo
  simp only [hoistHashWith, BEq.rfl, ↓reduceIte, hoistWithCallbacks,
    ElabHoist.namedStructural_call]
  let pipeline (j : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
      Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo) := (do
    let ((out, stH), memoH) ← j
      (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo
    let ((bytes, stB), memoB) ← abiMemBytesWith C
      (fun s => j (.stmt s)) out.2 sc stH memoH
    let ((R, stR), memoR) ← elabStmtsPWith C
      (fun s => j (.stmt s))
      [.decl (.named "address") (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember .ecrecover)))]
      sc (stB.1, stB.2 + 1) memoB
    pure (((out.1 ++ bytes.1 ++ R, .name (toString (Var.fresh "se" stB.2))), stR), memoR))
  change pipeline (ElabV2.cut μ level k) = pipeline k
  dsimp only [pipeline]
  rw [show ElabV2.cut μ level k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo =
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo from
    by simp only [ElabV2.cut, if_pos h_encode_decrease]; rfl]
  cases hh : k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨out, stH⟩, memoH⟩
    simp only [bind, Except.bind]
    rw [hashBytes_cut_run C μ level k sc stH memoH out.2
      (h_bytes_decrease out stH memoH hh)]
    cases hb : abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨bytes, stB⟩, memoB⟩
      simp only [bind, Except.bind]
      have hs := elabStmtsPWith_agree C
        (fun s => ElabV2.cut μ level k (.stmt s)) (fun s => k (.stmt s)) sc
        [.decl (.named "address") (toString (Var.fresh "se" stB.2))
          (some (.field (.name bytes.2) (hashMember .ecrecover)))]
        (fun s hm st' memo' => by
          simp only [List.mem_singleton] at hm
          subst s
          simp only [ElabV2.cut, if_pos (h_result_decrease out stH memoH hh
            bytes stB memoB hb)]
          rfl)
      rw [hs (stB.1, stB.2 + 1) memoB]

end Solidity.ElabAgree
