import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Arms

/-! Run agreement for the encoder helpers, below the statement knot. -/
namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

/-- Nested encoding keeps the complete run over agreeing lower callbacks. -/
theorem abiEncodeNested_agree
    (K L : RawExpr → ElabM AbiKind)
    (B D : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C)) (sc : ElabScope)
    (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr)
    (hk : ∀ a, Agree sc (K a) (L a))
    (hb : ∀ a, Agree sc (B a) (D a))
    (hs : ∀ ss, Agree sc (S ss) (T ss)) :
    Agree sc (abiEncodeNested? C K B S args marks sel)
      (abiEncodeNested? C L D T args marks sel) := by
  unfold abiEncodeNested?
  agree_run
  all_goals first | exact hk _ | exact hb _ | exact hs _

/-- Flat and nested encoding preserve statements, allocation, state and memo. -/
theorem abiEncodeWith_agree (rc rd : ElabRec C) (sc : ElabScope)
    (std strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr)
    (hb : ∀ a, Agree sc (rc.abiMemBytes a) (rd.abiMemBytes a))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    Agree sc (abiEncodeWith C rc std strs args marks sel)
      (abiEncodeWith C rd std strs args marks sel) := by
  unfold abiEncodeWith
  agree_run
  all_goals first
    | exact abiEncodeNested_agree C _ _ _ _ _ _ sc args marks sel
        (fun _ => agree_refl _ _) hb hs
    | exact hb _
    | exact hs _

attribute [local irreducible] hoistERC7201With hoistHashWith abiDecodeWith

/-- Every call arm outside the three separately owned helper branches.
The guard permits shadowed builtin names. Each premise compares a lower
callback at its actual arguments, scope, state and memo, never an arm result. -/
theorem hoistWith_call_agree (rc rd : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr)
    (safe : sc.funs.all (·.1 != f) = true →
      f ≠ "erc7201" ∧ isHashName f = false ∧ f ≠ "abi.decode" ∧ f ≠ abiDecodeName)
    (hh : ∀ a, Agree sc (rc.hoist a) (rd.hoist a))
    (ha : ∀ as, Agree sc (rc.hoistArgs as) (rd.hoistArgs as))
    (hb : ∀ a, Agree sc (rc.abiMemBytes a) (rd.abiMemBytes a))
    (he : ∀ std strs as ms sel,
      Agree sc (rc.abiEncode std strs as ms sel) (rd.abiEncode std strs as ms sel))
    (hc : ∀ g as, Agree sc (rc.hoistCallArgs g as) (rd.hoistCallArgs g as))
    (hf : ∀ h ty as, Agree sc (rc.fnMemoryDispatch h ty as) (rd.fnMemoryDispatch h ty as))
    (hv : ∀ g as res n new,
      Agree sc (rc.elabCall g as res n new) (rd.elabCall g as res n new))
    (hm : ∀ g as R bind,
      Agree sc (rc.elabMemCall g as R bind) (rd.elabMemCall g as R bind))
    (hr : ∀ g as R bind,
      Agree sc (rc.elabStorageCall g as R bind) (rd.elabStorageCall g as R bind))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    Agree sc (hoistWith C rc (.call f args)) (hoistWith C rd (.call f args)) := by
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := by rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  split <;> (try (rename_i heq; rcases heq with ⟨rfl, rfl⟩))
  all_goals run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [] (← IO.mkRef 0) g)
  all_goals first
    | exact hh _
    | exact ha _
    | exact hb _
    | exact he _ _ _ _ _
    | exact hc _ _
    | exact hf _ _ _
    | exact hv _ _ _ _ _
    | exact hm _ _ _ _
    | exact hr _ _ _ _
    | exact hs _
    | (exfalso
       rename_i hguard
       have h := hguard
       simp only [Bool.and_eq_true] at h
       rcases safe h.1 with ⟨hne, hhash, hdecode, hname⟩
       simpa only [Bool.or_eq_true, beq_iff_eq, hhash, hne, hdecode, hname,
         Bool.false_eq_true, false_or] using h.2)

end Solidity.ElabAgree
